import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123777__k9

def packDigits (digits : List Nat) : Nat :=
  digits.foldr (fun digit rest => digit ||| (rest <<< 60)) 0

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])
def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)
def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []
def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start
def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)
def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words
def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))
def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank
def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)
def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds
def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws
def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length
def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp
theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩
theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)
theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w
def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b
theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
def Masked (mask word : Nat) : Prop := word &&& mask = word
theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw
theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b
theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr
theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]
theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega
def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]
theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h
theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]
theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]
def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset
def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child
theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail
theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail
theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'
theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1
theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))
theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)
abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m
theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]
theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]
theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..
theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]
theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]
def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))
theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto
theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]
theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩
theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _
theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right
theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩
theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat
def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val
theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]
theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]
theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i
theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3
theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩
namespace PackedRect
theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]
def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)
theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl
def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12
theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp
theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]
def full : ℕ := (1152921504606846975 + 2 ^ 60 * (1152921504606846975 + 2 ^ 60 * 16777215))
theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]
theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q
theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q
theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q
theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]
theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl
theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim
def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)
def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)
theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]
theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp
theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp
def rowM : ℕ := (281543712968705 + 2 ^ 60 * (281543712968705 + 2 ^ 60 * 4097))
theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩
def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM
def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095
def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)
def hull (p : ℕ) : ℕ := hullC (Nat.land p full)
theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩
theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩
theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩
theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩
def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))
def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))
def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0
def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)
def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')
def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)
theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1
theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1
theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1
theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab
theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2
theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3
theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl
theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)
end PackedRect
def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1
def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree
def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal
def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w
theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws
theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val
def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)
theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)
theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩
theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩
theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)
def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl
def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]
def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]
def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds
theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]
def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))
def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i
def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1
def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws
theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail
theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use
theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]
def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use
theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl
def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0
def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])
def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair
def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))
def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1
def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)
theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl
def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws
def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))
def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]
def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))
def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))
def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state
theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]
theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]
theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]
theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h
theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢
theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)
theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other
def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w
theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail
theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan
def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)
theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]
theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩
theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem promiseWord {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]
theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := promiseWord raw goal A hRaw hGoal C hfan hrep
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem promiseLowerStock {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : Lower mask stock goal min) : Lower mask raw goal min := by
  have hs : ∀ w ∈ raw, AvailableWord mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (buildsWeaken hs built) (availableWeaken (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)
abbrev BoundsList := List (Nat × List Nat × Nat × Nat)
abbrev ForestFn := Nat → Nat × Nat
abbrev LinksFn := Nat → Nat → Option (Nat × Nat)
def rootAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (links : LinksFn) (token : Nat) : Bool :=
  let state := rootState stock fuel token
  dagLocal mask goal none (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) #[] links 0 token state
def nodeAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (links : LinksFn) : Nat → Bool :=
  dagCheckNode mask goal none (dagKnownCloses goal bounds) count
    (dagTrace mask stock fuel forest) #[] links (0,0) (fun _ => [])
def inputsOK (mask goal : Nat) (stock : List Nat) (bounds : BoundsList) : Bool :=
  (mask &&& fullMask 25 == mask) && (goal &&& mask == goal) &&
    (goal != 0 && goal != mask) && stock.all (fun w => w &&& mask == w) &&
    decide stock.Nodup && bounds.all (fun b => mask &&& b.1 == b.1)
theorem checkedBound {mask goal fuel count : Nat} {stock : List Nat} {bounds : BoundsList}
    {forest : ForestFn} {links : LinksFn} (known : Known bounds)
    (ok : inputsOK mask goal stock bounds = true)
    (roots : treeBlock 0 (2^stock.length) (rootAt mask goal stock fuel count bounds forest links) = true)
    (nodes : treeBlock 0 count (nodeAt mask goal stock fuel count bounds forest links) = true) :
    Lower mask stock goal (fuel+1) := by
  simp only [inputsOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hm,hg⟩,proper⟩,hs⟩,nd⟩,sub⟩ := ok
  apply lowerDag (width := 25) (chart := none) (moves := #[]) (witnesses := [])
    (sample := (0,0)) (tags := fun _ => []) (forest := forest) (links := links)
    hm hg proper (by simp) (by intro i v hv; simp at hv) (stockMaskedOfCheck hs) nd
    (by rfl) known (fun b hb => beq_iff_eq.mp (List.all_eq_true.mp sub b hb)) _ nodes
  exact roots

def m405504stock : List Nat := [12288, 135168, 270336, 393216]
def m405504fact : Nat × List Nat × Nat × Nat := (405504, m405504stock, 3, 266240)
def m405504bounds : BoundsList := []
def m405504forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m405504links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m405504root := rootAt 405504 266240 m405504stock 2 4 m405504bounds m405504forest m405504links
def m405504node := nodeAt 405504 266240 m405504stock 2 4 m405504bounds m405504forest m405504links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405504roots_0 : treeBlock 0 16 m405504root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405504roots : treeBlock 0 16 m405504root = true := m405504roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405504nodes_0 : treeBlock 0 4 m405504node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405504nodes : treeBlock 0 4 m405504node = true := m405504nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405504lower : Lower 405504 m405504stock 266240 3 :=
  checkedBound (bounds := m405504bounds) (count := 4) (fuel := 2) (forest := m405504forest) (links := m405504links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m405504roots m405504nodes
def m12988416stock : List Nat := [12288, 393216, 4329472, 8658944, 12582912]
def m12988416fact : Nat × List Nat × Nat × Nat := (12988416, m12988416stock, 4, 12849152)
def m12988416bounds : BoundsList := [m405504fact]
def m12988416forest : ForestFn := fun i => decodeNode 1 5 0x2ce i
def m12988416links : LinksFn := dagLookupLinks 0x882 0x6c7 4 2 4 1 1 3
def m12988416root := rootAt 12988416 12849152 m12988416stock 3 2 m12988416bounds m12988416forest m12988416links
def m12988416node := nodeAt 12988416 12849152 m12988416stock 3 2 m12988416bounds m12988416forest m12988416links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988416roots_0 : treeBlock 0 32 m12988416root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988416roots : treeBlock 0 32 m12988416root = true := m12988416roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988416nodes_0 : treeBlock 0 2 m12988416node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988416nodes : treeBlock 0 2 m12988416node = true := m12988416nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988416lower : Lower 12988416 m12988416stock 12849152 4 :=
  checkedBound (bounds := m12988416bounds) (count := 2) (fuel := 3) (forest := m12988416forest) (links := m12988416links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m405504lower) (by decide +kernel) m12988416roots m12988416nodes
def m30306304stock : List Nat := [28672, 917504, 4329472, 8658944, 17317888, 29360128]
def m30306304fact : Nat × List Nat × Nat × Nat := (30306304, m30306304stock, 5, 12849152)
def m30306304bounds : BoundsList := [m12988416fact]
def m30306304forest : ForestFn := fun i => decodeNode 3 13 (packDigits [0x440bc05c02d0078, 0x639010a1]) i
def m30306304links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x830bc82e10b400f, 0x50714106c7102]) 6 3 10 3 1 4
def m30306304root := rootAt 30306304 12849152 m30306304stock 4 7 m30306304bounds m30306304forest m30306304links
def m30306304node := nodeAt 30306304 12849152 m30306304stock 4 7 m30306304bounds m30306304forest m30306304links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30306304roots_0 : treeBlock 0 64 m30306304root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30306304roots : treeBlock 0 64 m30306304root = true := m30306304roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30306304nodes_0 : treeBlock 0 7 m30306304node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30306304nodes : treeBlock 0 7 m30306304node = true := m30306304nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30306304lower : Lower 30306304 m30306304stock 12849152 5 :=
  checkedBound (bounds := m30306304bounds) (count := 7) (fuel := 4) (forest := m30306304forest) (links := m30306304links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12988416lower) (by decide +kernel) m30306304roots m30306304nodes
def m10496000stock : List Nat := [10240, 2099200, 8396800, 10485760]
def m10496000fact : Nat × List Nat × Nat × Nat := (10496000, m10496000stock, 3, 8390656)
def m10496000bounds : BoundsList := []
def m10496000forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m10496000links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m10496000root := rootAt 10496000 8390656 m10496000stock 2 4 m10496000bounds m10496000forest m10496000links
def m10496000node := nodeAt 10496000 8390656 m10496000stock 2 4 m10496000bounds m10496000forest m10496000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496000roots_0 : treeBlock 0 16 m10496000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496000roots : treeBlock 0 16 m10496000root = true := m10496000roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496000nodes_0 : treeBlock 0 4 m10496000node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496000nodes : treeBlock 0 4 m10496000node = true := m10496000nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496000lower : Lower 10496000 m10496000stock 8390656 3 :=
  checkedBound (bounds := m10496000bounds) (count := 4) (fuel := 2) (forest := m10496000forest) (links := m10496000links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m10496000roots m10496000nodes
def m10823680stock : List Nat := [10240, 327680, 2164736, 8658944, 10485760]
def m10823680fact : Nat × List Nat × Nat × Nat := (10823680, m10823680stock, 4, 8718336)
def m10823680bounds : BoundsList := [m10496000fact]
def m10823680forest : ForestFn := fun i => decodeNode 1 6 0xcaa i
def m10823680links : LinksFn := dagLookupLinks 0x882 0x1c95 4 2 5 1 1 3
def m10823680root := rootAt 10823680 8718336 m10823680stock 3 2 m10823680bounds m10823680forest m10823680links
def m10823680node := nodeAt 10823680 8718336 m10823680stock 3 2 m10823680bounds m10823680forest m10823680links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10823680roots_0 : treeBlock 0 32 m10823680root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10823680roots : treeBlock 0 32 m10823680root = true := m10823680roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10823680nodes_0 : treeBlock 0 2 m10823680node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10823680nodes : treeBlock 0 2 m10823680node = true := m10823680nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10823680lower : Lower 10823680 m10823680stock 8718336 4 :=
  checkedBound (bounds := m10823680bounds) (count := 2) (fuel := 3) (forest := m10823680forest) (links := m10823680links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496000lower) (by decide +kernel) m10823680roots m10823680nodes
def m28141568stock : List Nat := [26624, 851968, 2164736, 8658944, 17317888, 27262976]
def m28141568fact : Nat × List Nat × Nat × Nat := (28141568, m28141568stock, 5, 8718336)
def m28141568bounds : BoundsList := [m10823680fact]
def m28141568forest : ForestFn := fun i => decodeNode 3 14 (packDigits [0x405e017005a0078, 0x31a4651414]) i
def m28141568links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x305e40b8416800f, 0x5038aca1b1a2028]) 6 3 11 3 1 4
def m28141568root := rootAt 28141568 8718336 m28141568stock 4 7 m28141568bounds m28141568forest m28141568links
def m28141568node := nodeAt 28141568 8718336 m28141568stock 4 7 m28141568bounds m28141568forest m28141568links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568roots_0 : treeBlock 0 64 m28141568root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568roots : treeBlock 0 64 m28141568root = true := m28141568roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568nodes_0 : treeBlock 0 7 m28141568node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568nodes : treeBlock 0 7 m28141568node = true := m28141568nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568lower : Lower 28141568 m28141568stock 8718336 5 :=
  checkedBound (bounds := m28141568bounds) (count := 7) (fuel := 4) (forest := m28141568forest) (links := m28141568links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10823680lower) (by decide +kernel) m28141568roots m28141568nodes
def m32471040stock : List Nat := [30720, 983040, 2164736, 4329472, 8658944, 17317888, 31457280]
def m32471040fact : Nat × List Nat × Nat × Nat := (32471040, m32471040stock, 6, 12916736)
def m32471040bounds : BoundsList := [m30306304fact, m28141568fact]
def m32471040forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32471040links : LinksFn := fun _ _ => none
def m32471040root := rootAt 32471040 12916736 m32471040stock 5 0 m32471040bounds m32471040forest m32471040links
def m32471040node := nodeAt 32471040 12916736 m32471040stock 5 0 m32471040bounds m32471040forest m32471040links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040roots_0 : treeBlock 0 64 m32471040root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040roots_64 : treeBlock 64 64 m32471040root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040roots : treeBlock 0 128 m32471040root = true := (@treeBlock_merge 0 64 64 m32471040root m32471040roots_0 m32471040roots_64)
theorem m32471040nodes : treeBlock 0 0 m32471040node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040lower : Lower 32471040 m32471040stock 12916736 6 :=
  checkedBound (bounds := m32471040bounds) (count := 0) (fuel := 5) (forest := m32471040forest) (links := m32471040links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m28141568lower) m30306304lower) (by decide +kernel) m32471040roots m32471040nodes
def m9446400stock : List Nat := [9216, 1049600, 8396800, 9437184]
def m9446400fact : Nat × List Nat × Nat × Nat := (9446400, m9446400stock, 3, 8389632)
def m9446400bounds : BoundsList := []
def m9446400forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m9446400links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m9446400root := rootAt 9446400 8389632 m9446400stock 2 4 m9446400bounds m9446400forest m9446400links
def m9446400node := nodeAt 9446400 8389632 m9446400stock 2 4 m9446400bounds m9446400forest m9446400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446400roots_0 : treeBlock 0 16 m9446400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446400roots : treeBlock 0 16 m9446400root = true := m9446400roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446400nodes_0 : treeBlock 0 4 m9446400node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446400nodes : treeBlock 0 4 m9446400node = true := m9446400nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446400lower : Lower 9446400 m9446400stock 8389632 3 :=
  checkedBound (bounds := m9446400bounds) (count := 4) (fuel := 2) (forest := m9446400forest) (links := m9446400links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m9446400roots m9446400nodes
def m9741312stock : List Nat := [9216, 294912, 1082368, 8658944, 9437184]
def m9741312fact : Nat × List Nat × Nat × Nat := (9741312, m9741312stock, 4, 8684544)
def m9741312bounds : BoundsList := [m9446400fact]
def m9741312forest : ForestFn := fun i => decodeNode 1 6 0xcaa i
def m9741312links : LinksFn := dagLookupLinks 0x882 0x1c95 4 2 5 1 1 3
def m9741312root := rootAt 9741312 8684544 m9741312stock 3 2 m9741312bounds m9741312forest m9741312links
def m9741312node := nodeAt 9741312 8684544 m9741312stock 3 2 m9741312bounds m9741312forest m9741312links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9741312roots_0 : treeBlock 0 32 m9741312root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9741312roots : treeBlock 0 32 m9741312root = true := m9741312roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9741312nodes_0 : treeBlock 0 2 m9741312node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9741312nodes : treeBlock 0 2 m9741312node = true := m9741312nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9741312lower : Lower 9741312 m9741312stock 8684544 4 :=
  checkedBound (bounds := m9741312bounds) (count := 2) (fuel := 3) (forest := m9741312forest) (links := m9741312links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9446400lower) (by decide +kernel) m9741312roots m9741312nodes
def m27059200stock : List Nat := [25600, 819200, 1082368, 8658944, 17317888, 26214400]
def m27059200fact : Nat × List Nat × Nat × Nat := (27059200, m27059200stock, 5, 8684544)
def m27059200bounds : BoundsList := [m9741312fact]
def m27059200forest : ForestFn := fun i => decodeNode 3 14 (packDigits [0x405e017005a0078, 0x31a4651414]) i
def m27059200links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x305e40b8416800f, 0x5038aca1b1a2028]) 6 3 11 3 1 4
def m27059200root := rootAt 27059200 8684544 m27059200stock 4 7 m27059200bounds m27059200forest m27059200links
def m27059200node := nodeAt 27059200 8684544 m27059200stock 4 7 m27059200bounds m27059200forest m27059200links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27059200roots_0 : treeBlock 0 64 m27059200root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27059200roots : treeBlock 0 64 m27059200root = true := m27059200roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27059200nodes_0 : treeBlock 0 7 m27059200node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27059200nodes : treeBlock 0 7 m27059200node = true := m27059200nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27059200lower : Lower 27059200 m27059200stock 8684544 5 :=
  checkedBound (bounds := m27059200bounds) (count := 7) (fuel := 4) (forest := m27059200forest) (links := m27059200links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9741312lower) (by decide +kernel) m27059200roots m27059200nodes
def m31388672stock : List Nat := [29696, 950272, 1082368, 4329472, 8658944, 17317888, 30408704]
def m31388672fact : Nat × List Nat × Nat × Nat := (31388672, m31388672stock, 6, 12882944)
def m31388672bounds : BoundsList := [m30306304fact, m27059200fact]
def m31388672forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m31388672links : LinksFn := fun _ _ => none
def m31388672root := rootAt 31388672 12882944 m31388672stock 5 0 m31388672bounds m31388672forest m31388672links
def m31388672node := nodeAt 31388672 12882944 m31388672stock 5 0 m31388672bounds m31388672forest m31388672links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31388672roots_0 : treeBlock 0 64 m31388672root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31388672roots_64 : treeBlock 64 64 m31388672root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31388672roots : treeBlock 0 128 m31388672root = true := (@treeBlock_merge 0 64 64 m31388672root m31388672roots_0 m31388672roots_64)
theorem m31388672nodes : treeBlock 0 0 m31388672node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31388672lower : Lower 31388672 m31388672stock 12882944 6 :=
  checkedBound (bounds := m31388672bounds) (count := 0) (fuel := 5) (forest := m31388672forest) (links := m31388672links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m27059200lower) m30306304lower) (by decide +kernel) m31388672roots m31388672nodes
def m11545600stock : List Nat := [11264, 1049600, 2099200, 8396800, 11534336]
def m11545600fact : Nat × List Nat × Nat × Nat := (11545600, m11545600stock, 4, 8391680)
def m11545600bounds : BoundsList := [m10496000fact, m9446400fact]
def m11545600forest : ForestFn := fun i => decodeNode 1 6 0x32c12 i
def m11545600links : LinksFn := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 3
def m11545600root := rootAt 11545600 8391680 m11545600stock 3 3 m11545600bounds m11545600forest m11545600links
def m11545600node := nodeAt 11545600 8391680 m11545600stock 3 3 m11545600bounds m11545600forest m11545600links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600roots_0 : treeBlock 0 32 m11545600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600roots : treeBlock 0 32 m11545600root = true := m11545600roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600nodes_0 : treeBlock 0 3 m11545600node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600nodes : treeBlock 0 3 m11545600node = true := m11545600nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600lower : Lower 11545600 m11545600stock 8391680 4 :=
  checkedBound (bounds := m11545600bounds) (count := 3) (fuel := 3) (forest := m11545600forest) (links := m11545600links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9446400lower) m10496000lower) (by decide +kernel) m11545600roots m11545600nodes
def m11906048stock : List Nat := [11264, 360448, 1082368, 2164736, 8658944, 11534336]
def m11906048fact : Nat × List Nat × Nat × Nat := (11906048, m11906048stock, 5, 8752128)
def m11906048bounds : BoundsList := [m11545600fact, m10823680fact, m9741312fact]
def m11906048forest : ForestFn := fun i => decodeNode 1 11 0x18ec0e862 i
def m11906048links : LinksFn := dagLookupLinks 0xcc61 0x2c7481c031 4 2 10 2 1 3
def m11906048root := rootAt 11906048 8752128 m11906048stock 4 3 m11906048bounds m11906048forest m11906048links
def m11906048node := nodeAt 11906048 8752128 m11906048stock 4 3 m11906048bounds m11906048forest m11906048links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048roots_0 : treeBlock 0 64 m11906048root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048roots : treeBlock 0 64 m11906048root = true := m11906048roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048nodes_0 : treeBlock 0 3 m11906048node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048nodes : treeBlock 0 3 m11906048node = true := m11906048nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048lower : Lower 11906048 m11906048stock 8752128 5 :=
  checkedBound (bounds := m11906048bounds) (count := 3) (fuel := 4) (forest := m11906048forest) (links := m11906048links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9741312lower) m10823680lower) m11545600lower) (by decide +kernel) m11906048roots m11906048nodes
def m29223936stock : List Nat := [27648, 884736, 1082368, 2164736, 8658944, 17317888, 28311552]
def m29223936fact : Nat × List Nat × Nat × Nat := (29223936, m29223936stock, 6, 8752128)
def m29223936bounds : BoundsList := [m28141568fact, m27059200fact, m11906048fact]
def m29223936forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m29223936links : LinksFn := fun _ _ => none
def m29223936root := rootAt 29223936 8752128 m29223936stock 5 0 m29223936bounds m29223936forest m29223936links
def m29223936node := nodeAt 29223936 8752128 m29223936stock 5 0 m29223936bounds m29223936forest m29223936links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936roots_0 : treeBlock 0 64 m29223936root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936roots_64 : treeBlock 64 64 m29223936root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936roots : treeBlock 0 128 m29223936root = true := (@treeBlock_merge 0 64 64 m29223936root m29223936roots_0 m29223936roots_64)
theorem m29223936nodes : treeBlock 0 0 m29223936node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936lower : Lower 29223936 m29223936stock 8752128 6 :=
  checkedBound (bounds := m29223936bounds) (count := 0) (fuel := 5) (forest := m29223936forest) (links := m29223936links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11906048lower) m27059200lower) m28141568lower) (by decide +kernel) m29223936roots m29223936nodes
def m33553408stock : List Nat := [31744, 1015808, 1082368, 2164736, 4329472, 8658944, 17317888, 32505856]
def m33553408fact : Nat × List Nat × Nat × Nat := (33553408, m33553408stock, 7, 12950528)
def m33553408bounds : BoundsList := [m32471040fact, m31388672fact, m29223936fact]
def m33553408forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33553408links : LinksFn := fun _ _ => none
def m33553408root := rootAt 33553408 12950528 m33553408stock 6 0 m33553408bounds m33553408forest m33553408links
def m33553408node := nodeAt 33553408 12950528 m33553408stock 6 0 m33553408bounds m33553408forest m33553408links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408roots_0 : treeBlock 0 64 m33553408root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408roots_64 : treeBlock 64 64 m33553408root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408roots_128 : treeBlock 128 64 m33553408root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408roots_192 : treeBlock 192 64 m33553408root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408roots : treeBlock 0 256 m33553408root = true := (@treeBlock_merge 0 128 128 m33553408root (@treeBlock_merge 0 64 64 m33553408root m33553408roots_0 m33553408roots_64) (@treeBlock_merge 128 64 64 m33553408root m33553408roots_128 m33553408roots_192))
theorem m33553408nodes : treeBlock 0 0 m33553408node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408lower : Lower 33553408 m33553408stock 12950528 7 :=
  checkedBound (bounds := m33553408bounds) (count := 0) (fuel := 6) (forest := m33553408forest) (links := m33553408links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m29223936lower) m31388672lower) m32471040lower) (by decide +kernel) m33553408roots m33553408nodes
def m393600stock : List Nat := [384, 131200, 262400, 393216]
def m393600fact : Nat × List Nat × Nat × Nat := (393600, m393600stock, 3, 262272)
def m393600bounds : BoundsList := []
def m393600forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m393600links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m393600root := rootAt 393600 262272 m393600stock 2 4 m393600bounds m393600forest m393600links
def m393600node := nodeAt 393600 262272 m393600stock 2 4 m393600bounds m393600forest m393600links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393600roots_0 : treeBlock 0 16 m393600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393600roots : treeBlock 0 16 m393600root = true := m393600roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393600nodes_0 : treeBlock 0 4 m393600node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393600nodes : treeBlock 0 4 m393600node = true := m393600nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393600lower : Lower 393600 m393600stock 262272 3 :=
  checkedBound (bounds := m393600bounds) (count := 4) (fuel := 2) (forest := m393600forest) (links := m393600links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m393600roots m393600nodes
def m12976512stock : List Nat := [384, 393216, 4325504, 8651008, 12582912]
def m12976512fact : Nat × List Nat × Nat × Nat := (12976512, m12976512stock, 4, 12845184)
def m12976512bounds : BoundsList := [m393600fact]
def m12976512forest : ForestFn := fun i => decodeNode 1 5 0x2ce i
def m12976512links : LinksFn := dagLookupLinks 0x882 0x6c7 4 2 4 1 1 3
def m12976512root := rootAt 12976512 12845184 m12976512stock 3 2 m12976512bounds m12976512forest m12976512links
def m12976512node := nodeAt 12976512 12845184 m12976512stock 3 2 m12976512bounds m12976512forest m12976512links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976512roots_0 : treeBlock 0 32 m12976512root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976512roots : treeBlock 0 32 m12976512root = true := m12976512roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976512nodes_0 : treeBlock 0 2 m12976512node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976512nodes : treeBlock 0 2 m12976512node = true := m12976512nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976512lower : Lower 12976512 m12976512stock 12845184 4 :=
  checkedBound (bounds := m12976512bounds) (count := 2) (fuel := 3) (forest := m12976512forest) (links := m12976512links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m393600lower) (by decide +kernel) m12976512roots m12976512nodes
def m30278528stock : List Nat := [896, 917504, 4325504, 8651008, 17302016, 29360128]
def m30278528fact : Nat × List Nat × Nat × Nat := (30278528, m30278528stock, 5, 12845184)
def m30278528bounds : BoundsList := [m12976512fact]
def m30278528forest : ForestFn := fun i => decodeNode 3 13 (packDigits [0x440bc05c02d0078, 0x639010a1]) i
def m30278528links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x830bc82e10b400f, 0x50714106c7102]) 6 3 10 3 1 4
def m30278528root := rootAt 30278528 12845184 m30278528stock 4 7 m30278528bounds m30278528forest m30278528links
def m30278528node := nodeAt 30278528 12845184 m30278528stock 4 7 m30278528bounds m30278528forest m30278528links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30278528roots_0 : treeBlock 0 64 m30278528root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30278528roots : treeBlock 0 64 m30278528root = true := m30278528roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30278528nodes_0 : treeBlock 0 7 m30278528node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30278528nodes : treeBlock 0 7 m30278528node = true := m30278528nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30278528lower : Lower 30278528 m30278528stock 12845184 5 :=
  checkedBound (bounds := m30278528bounds) (count := 7) (fuel := 4) (forest := m30278528forest) (links := m30278528links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12976512lower) (by decide +kernel) m30278528roots m30278528nodes
def m10486080stock : List Nat := [320, 2097216, 8388864, 10485760]
def m10486080fact : Nat × List Nat × Nat × Nat := (10486080, m10486080stock, 3, 8388672)
def m10486080bounds : BoundsList := []
def m10486080forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m10486080links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m10486080root := rootAt 10486080 8388672 m10486080stock 2 4 m10486080bounds m10486080forest m10486080links
def m10486080node := nodeAt 10486080 8388672 m10486080stock 2 4 m10486080bounds m10486080forest m10486080links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10486080roots_0 : treeBlock 0 16 m10486080root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10486080roots : treeBlock 0 16 m10486080root = true := m10486080roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10486080nodes_0 : treeBlock 0 4 m10486080node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10486080nodes : treeBlock 0 4 m10486080node = true := m10486080nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10486080lower : Lower 10486080 m10486080stock 8388672 3 :=
  checkedBound (bounds := m10486080bounds) (count := 4) (fuel := 2) (forest := m10486080forest) (links := m10486080links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m10486080roots m10486080nodes
def m10813760stock : List Nat := [320, 327680, 2162752, 8651008, 10485760]
def m10813760fact : Nat × List Nat × Nat × Nat := (10813760, m10813760stock, 4, 8716352)
def m10813760bounds : BoundsList := [m10486080fact]
def m10813760forest : ForestFn := fun i => decodeNode 1 6 0xcaa i
def m10813760links : LinksFn := dagLookupLinks 0x882 0x1c95 4 2 5 1 1 3
def m10813760root := rootAt 10813760 8716352 m10813760stock 3 2 m10813760bounds m10813760forest m10813760links
def m10813760node := nodeAt 10813760 8716352 m10813760stock 3 2 m10813760bounds m10813760forest m10813760links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10813760roots_0 : treeBlock 0 32 m10813760root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10813760roots : treeBlock 0 32 m10813760root = true := m10813760roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10813760nodes_0 : treeBlock 0 2 m10813760node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10813760nodes : treeBlock 0 2 m10813760node = true := m10813760nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10813760lower : Lower 10813760 m10813760stock 8716352 4 :=
  checkedBound (bounds := m10813760bounds) (count := 2) (fuel := 3) (forest := m10813760forest) (links := m10813760links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10486080lower) (by decide +kernel) m10813760roots m10813760nodes
def m28115776stock : List Nat := [832, 851968, 2162752, 8651008, 17302016, 27262976]
def m28115776fact : Nat × List Nat × Nat × Nat := (28115776, m28115776stock, 5, 8716352)
def m28115776bounds : BoundsList := [m10813760fact]
def m28115776forest : ForestFn := fun i => decodeNode 3 14 (packDigits [0x405e017005a0078, 0x31a4651414]) i
def m28115776links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x305e40b8416800f, 0x5038aca1b1a2028]) 6 3 11 3 1 4
def m28115776root := rootAt 28115776 8716352 m28115776stock 4 7 m28115776bounds m28115776forest m28115776links
def m28115776node := nodeAt 28115776 8716352 m28115776stock 4 7 m28115776bounds m28115776forest m28115776links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28115776roots_0 : treeBlock 0 64 m28115776root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28115776roots : treeBlock 0 64 m28115776root = true := m28115776roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28115776nodes_0 : treeBlock 0 7 m28115776node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28115776nodes : treeBlock 0 7 m28115776node = true := m28115776nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28115776lower : Lower 28115776 m28115776stock 8716352 5 :=
  checkedBound (bounds := m28115776bounds) (count := 7) (fuel := 4) (forest := m28115776forest) (links := m28115776links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10813760lower) (by decide +kernel) m28115776roots m28115776nodes
def m32441280stock : List Nat := [960, 983040, 2162752, 4325504, 8651008, 17302016, 31457280]
def m32441280fact : Nat × List Nat × Nat × Nat := (32441280, m32441280stock, 6, 12910784)
def m32441280bounds : BoundsList := [m30278528fact, m28115776fact]
def m32441280forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32441280links : LinksFn := fun _ _ => none
def m32441280root := rootAt 32441280 12910784 m32441280stock 5 0 m32441280bounds m32441280forest m32441280links
def m32441280node := nodeAt 32441280 12910784 m32441280stock 5 0 m32441280bounds m32441280forest m32441280links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32441280roots_0 : treeBlock 0 64 m32441280root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32441280roots_64 : treeBlock 64 64 m32441280root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32441280roots : treeBlock 0 128 m32441280root = true := (@treeBlock_merge 0 64 64 m32441280root m32441280roots_0 m32441280roots_64)
theorem m32441280nodes : treeBlock 0 0 m32441280node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32441280lower : Lower 32441280 m32441280stock 12910784 6 :=
  checkedBound (bounds := m32441280bounds) (count := 0) (fuel := 5) (forest := m32441280forest) (links := m32441280links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m28115776lower) m30278528lower) (by decide +kernel) m32441280roots m32441280nodes
def m9437472stock : List Nat := [288, 1048608, 8388864, 9437184]
def m9437472fact : Nat × List Nat × Nat × Nat := (9437472, m9437472stock, 3, 8388640)
def m9437472bounds : BoundsList := []
def m9437472forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m9437472links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m9437472root := rootAt 9437472 8388640 m9437472stock 2 4 m9437472bounds m9437472forest m9437472links
def m9437472node := nodeAt 9437472 8388640 m9437472stock 2 4 m9437472bounds m9437472forest m9437472links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9437472roots_0 : treeBlock 0 16 m9437472root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9437472roots : treeBlock 0 16 m9437472root = true := m9437472roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9437472nodes_0 : treeBlock 0 4 m9437472node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9437472nodes : treeBlock 0 4 m9437472node = true := m9437472nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9437472lower : Lower 9437472 m9437472stock 8388640 3 :=
  checkedBound (bounds := m9437472bounds) (count := 4) (fuel := 2) (forest := m9437472forest) (links := m9437472links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m9437472roots m9437472nodes
def m9732384stock : List Nat := [288, 294912, 1081376, 8651008, 9437184]
def m9732384fact : Nat × List Nat × Nat × Nat := (9732384, m9732384stock, 4, 8683552)
def m9732384bounds : BoundsList := [m9437472fact]
def m9732384forest : ForestFn := fun i => decodeNode 1 6 0xcaa i
def m9732384links : LinksFn := dagLookupLinks 0x882 0x1c95 4 2 5 1 1 3
def m9732384root := rootAt 9732384 8683552 m9732384stock 3 2 m9732384bounds m9732384forest m9732384links
def m9732384node := nodeAt 9732384 8683552 m9732384stock 3 2 m9732384bounds m9732384forest m9732384links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9732384roots_0 : treeBlock 0 32 m9732384root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9732384roots : treeBlock 0 32 m9732384root = true := m9732384roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9732384nodes_0 : treeBlock 0 2 m9732384node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9732384nodes : treeBlock 0 2 m9732384node = true := m9732384nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9732384lower : Lower 9732384 m9732384stock 8683552 4 :=
  checkedBound (bounds := m9732384bounds) (count := 2) (fuel := 3) (forest := m9732384forest) (links := m9732384links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9437472lower) (by decide +kernel) m9732384roots m9732384nodes
def m27034400stock : List Nat := [800, 819200, 1081376, 8651008, 17302016, 26214400]
def m27034400fact : Nat × List Nat × Nat × Nat := (27034400, m27034400stock, 5, 8683552)
def m27034400bounds : BoundsList := [m9732384fact]
def m27034400forest : ForestFn := fun i => decodeNode 3 14 (packDigits [0x405e017005a0078, 0x31a4651414]) i
def m27034400links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x305e40b8416800f, 0x5038aca1b1a2028]) 6 3 11 3 1 4
def m27034400root := rootAt 27034400 8683552 m27034400stock 4 7 m27034400bounds m27034400forest m27034400links
def m27034400node := nodeAt 27034400 8683552 m27034400stock 4 7 m27034400bounds m27034400forest m27034400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27034400roots_0 : treeBlock 0 64 m27034400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27034400roots : treeBlock 0 64 m27034400root = true := m27034400roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27034400nodes_0 : treeBlock 0 7 m27034400node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27034400nodes : treeBlock 0 7 m27034400node = true := m27034400nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27034400lower : Lower 27034400 m27034400stock 8683552 5 :=
  checkedBound (bounds := m27034400bounds) (count := 7) (fuel := 4) (forest := m27034400forest) (links := m27034400links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9732384lower) (by decide +kernel) m27034400roots m27034400nodes
def m31359904stock : List Nat := [928, 950272, 1081376, 4325504, 8651008, 17302016, 30408704]
def m31359904fact : Nat × List Nat × Nat × Nat := (31359904, m31359904stock, 6, 12877984)
def m31359904bounds : BoundsList := [m30278528fact, m27034400fact]
def m31359904forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m31359904links : LinksFn := fun _ _ => none
def m31359904root := rootAt 31359904 12877984 m31359904stock 5 0 m31359904bounds m31359904forest m31359904links
def m31359904node := nodeAt 31359904 12877984 m31359904stock 5 0 m31359904bounds m31359904forest m31359904links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31359904roots_0 : treeBlock 0 64 m31359904root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31359904roots_64 : treeBlock 64 64 m31359904root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31359904roots : treeBlock 0 128 m31359904root = true := (@treeBlock_merge 0 64 64 m31359904root m31359904roots_0 m31359904roots_64)
theorem m31359904nodes : treeBlock 0 0 m31359904node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31359904lower : Lower 31359904 m31359904stock 12877984 6 :=
  checkedBound (bounds := m31359904bounds) (count := 0) (fuel := 5) (forest := m31359904forest) (links := m31359904links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m27034400lower) m30278528lower) (by decide +kernel) m31359904roots m31359904nodes
def m11534688stock : List Nat := [352, 1048608, 2097216, 8388864, 11534336]
def m11534688fact : Nat × List Nat × Nat × Nat := (11534688, m11534688stock, 4, 8388704)
def m11534688bounds : BoundsList := [m10486080fact, m9437472fact]
def m11534688forest : ForestFn := fun i => decodeNode 1 6 0x32c12 i
def m11534688links : LinksFn := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 3
def m11534688root := rootAt 11534688 8388704 m11534688stock 3 3 m11534688bounds m11534688forest m11534688links
def m11534688node := nodeAt 11534688 8388704 m11534688stock 3 3 m11534688bounds m11534688forest m11534688links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534688roots_0 : treeBlock 0 32 m11534688root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534688roots : treeBlock 0 32 m11534688root = true := m11534688roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534688nodes_0 : treeBlock 0 3 m11534688node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534688nodes : treeBlock 0 3 m11534688node = true := m11534688nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11534688lower : Lower 11534688 m11534688stock 8388704 4 :=
  checkedBound (bounds := m11534688bounds) (count := 3) (fuel := 3) (forest := m11534688forest) (links := m11534688links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9437472lower) m10486080lower) (by decide +kernel) m11534688roots m11534688nodes
def m11895136stock : List Nat := [352, 360448, 1081376, 2162752, 8651008, 11534336]
def m11895136fact : Nat × List Nat × Nat × Nat := (11895136, m11895136stock, 5, 8749152)
def m11895136bounds : BoundsList := [m11534688fact, m10813760fact, m9732384fact]
def m11895136forest : ForestFn := fun i => decodeNode 1 11 0x18ec0e862 i
def m11895136links : LinksFn := dagLookupLinks 0xcc61 0x2c7481c031 4 2 10 2 1 3
def m11895136root := rootAt 11895136 8749152 m11895136stock 4 3 m11895136bounds m11895136forest m11895136links
def m11895136node := nodeAt 11895136 8749152 m11895136stock 4 3 m11895136bounds m11895136forest m11895136links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11895136roots_0 : treeBlock 0 64 m11895136root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11895136roots : treeBlock 0 64 m11895136root = true := m11895136roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11895136nodes_0 : treeBlock 0 3 m11895136node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11895136nodes : treeBlock 0 3 m11895136node = true := m11895136nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11895136lower : Lower 11895136 m11895136stock 8749152 5 :=
  checkedBound (bounds := m11895136bounds) (count := 3) (fuel := 4) (forest := m11895136forest) (links := m11895136links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9732384lower) m10813760lower) m11534688lower) (by decide +kernel) m11895136roots m11895136nodes
def m29197152stock : List Nat := [864, 884736, 1081376, 2162752, 8651008, 17302016, 28311552]
def m29197152fact : Nat × List Nat × Nat × Nat := (29197152, m29197152stock, 6, 8749152)
def m29197152bounds : BoundsList := [m28115776fact, m27034400fact, m11895136fact]
def m29197152forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m29197152links : LinksFn := fun _ _ => none
def m29197152root := rootAt 29197152 8749152 m29197152stock 5 0 m29197152bounds m29197152forest m29197152links
def m29197152node := nodeAt 29197152 8749152 m29197152stock 5 0 m29197152bounds m29197152forest m29197152links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29197152roots_0 : treeBlock 0 64 m29197152root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29197152roots_64 : treeBlock 64 64 m29197152root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29197152roots : treeBlock 0 128 m29197152root = true := (@treeBlock_merge 0 64 64 m29197152root m29197152roots_0 m29197152roots_64)
theorem m29197152nodes : treeBlock 0 0 m29197152node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29197152lower : Lower 29197152 m29197152stock 8749152 6 :=
  checkedBound (bounds := m29197152bounds) (count := 0) (fuel := 5) (forest := m29197152forest) (links := m29197152links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11895136lower) m27034400lower) m28115776lower) (by decide +kernel) m29197152roots m29197152nodes
def m33522656stock : List Nat := [992, 1015808, 1081376, 2162752, 4325504, 8651008, 17302016, 32505856]
def m33522656fact : Nat × List Nat × Nat × Nat := (33522656, m33522656stock, 7, 12943584)
def m33522656bounds : BoundsList := [m32441280fact, m31359904fact, m29197152fact]
def m33522656forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33522656links : LinksFn := fun _ _ => none
def m33522656root := rootAt 33522656 12943584 m33522656stock 6 0 m33522656bounds m33522656forest m33522656links
def m33522656node := nodeAt 33522656 12943584 m33522656stock 6 0 m33522656bounds m33522656forest m33522656links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522656roots_0 : treeBlock 0 64 m33522656root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522656roots_64 : treeBlock 64 64 m33522656root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522656roots_128 : treeBlock 128 64 m33522656root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522656roots_192 : treeBlock 192 64 m33522656root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522656roots : treeBlock 0 256 m33522656root = true := (@treeBlock_merge 0 128 128 m33522656root (@treeBlock_merge 0 64 64 m33522656root m33522656roots_0 m33522656roots_64) (@treeBlock_merge 128 64 64 m33522656root m33522656roots_128 m33522656roots_192))
theorem m33522656nodes : treeBlock 0 0 m33522656node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522656lower : Lower 33522656 m33522656stock 12943584 7 :=
  checkedBound (bounds := m33522656bounds) (count := 0) (fuel := 6) (forest := m33522656forest) (links := m33522656links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m29197152lower) m31359904lower) m32441280lower) (by decide +kernel) m33522656roots m33522656nodes
def m6488064stock : List Nat := [196608, 2162688, 4325376, 6291456]
def m6488064fact : Nat × List Nat × Nat × Nat := (6488064, m6488064stock, 3, 4259840)
def m6488064bounds : BoundsList := []
def m6488064forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m6488064links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m6488064root := rootAt 6488064 4259840 m6488064stock 2 4 m6488064bounds m6488064forest m6488064links
def m6488064node := nodeAt 6488064 4259840 m6488064stock 2 4 m6488064bounds m6488064forest m6488064links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6488064roots_0 : treeBlock 0 16 m6488064root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6488064roots : treeBlock 0 16 m6488064root = true := m6488064roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6488064nodes_0 : treeBlock 0 4 m6488064node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6488064nodes : treeBlock 0 4 m6488064node = true := m6488064nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6488064lower : Lower 6488064 m6488064stock 4259840 3 :=
  checkedBound (bounds := m6488064bounds) (count := 4) (fuel := 2) (forest := m6488064forest) (links := m6488064links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m6488064roots m6488064nodes
def m15138816stock : List Nat := [458752, 2162688, 4325376, 8650752, 14680064]
def m15138816fact : Nat × List Nat × Nat × Nat := (15138816, m15138816stock, 4, 12910592)
def m15138816bounds : BoundsList := [m6488064fact]
def m15138816forest : ForestFn := fun i => decodeNode 1 6 0xb0e i
def m15138816links : LinksFn := dagLookupLinks 0x882 0x1b07 4 2 5 1 1 3
def m15138816root := rootAt 15138816 12910592 m15138816stock 3 2 m15138816bounds m15138816forest m15138816links
def m15138816node := nodeAt 15138816 12910592 m15138816stock 3 2 m15138816bounds m15138816forest m15138816links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138816roots_0 : treeBlock 0 32 m15138816root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138816roots : treeBlock 0 32 m15138816root = true := m15138816roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138816nodes_0 : treeBlock 0 2 m15138816node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138816nodes : treeBlock 0 2 m15138816node = true := m15138816nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138816lower : Lower 15138816 m15138816stock 12910592 4 :=
  checkedBound (bounds := m15138816bounds) (count := 2) (fuel := 3) (forest := m15138816forest) (links := m15138816links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m6488064lower) (by decide +kernel) m15138816roots m15138816nodes
def m14694400stock : List Nat := [14336, 2099200, 4198400, 8396800, 14680064]
def m14694400fact : Nat × List Nat × Nat × Nat := (14694400, m14694400stock, 4, 12589056)
def m14694400bounds : BoundsList := [m10496000fact]
def m14694400forest : ForestFn := fun i => decodeNode 1 6 0xd16 i
def m14694400links : LinksFn := dagLookupLinks 0x882 0x1d0b 4 2 5 1 1 3
def m14694400root := rootAt 14694400 12589056 m14694400stock 3 2 m14694400bounds m14694400forest m14694400links
def m14694400node := nodeAt 14694400 12589056 m14694400stock 3 2 m14694400bounds m14694400forest m14694400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694400roots_0 : treeBlock 0 32 m14694400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694400roots : treeBlock 0 32 m14694400root = true := m14694400roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694400nodes_0 : treeBlock 0 2 m14694400node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694400nodes : treeBlock 0 2 m14694400node = true := m14694400nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694400lower : Lower 14694400 m14694400stock 12589056 4 :=
  checkedBound (bounds := m14694400bounds) (count := 2) (fuel := 3) (forest := m14694400forest) (links := m14694400links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496000lower) (by decide +kernel) m14694400roots m14694400nodes
def m15153152stock : List Nat := [14336, 458752, 2164736, 4329472, 8658944, 14680064]
def m15153152fact : Nat × List Nat × Nat × Nat := (15153152, m15153152stock, 5, 12916736)
def m15153152bounds : BoundsList := [m15138816fact, m14694400fact]
def m15153152forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15153152links : LinksFn := fun _ _ => none
def m15153152root := rootAt 15153152 12916736 m15153152stock 4 0 m15153152bounds m15153152forest m15153152links
def m15153152node := nodeAt 15153152 12916736 m15153152stock 4 0 m15153152bounds m15153152forest m15153152links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152roots_0 : treeBlock 0 64 m15153152root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152roots : treeBlock 0 64 m15153152root = true := m15153152roots_0
theorem m15153152nodes : treeBlock 0 0 m15153152node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152lower : Lower 15153152 m15153152stock 12916736 5 :=
  checkedBound (bounds := m15153152bounds) (count := 0) (fuel := 4) (forest := m15153152forest) (links := m15153152links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14694400lower) m15138816lower) (by decide +kernel) m15153152roots m15153152nodes
def m14680512stock : List Nat := [448, 2097216, 4194432, 8388864, 14680064]
def m14680512fact : Nat × List Nat × Nat × Nat := (14680512, m14680512stock, 4, 12583104)
def m14680512bounds : BoundsList := [m10486080fact]
def m14680512forest : ForestFn := fun i => decodeNode 1 6 0xd16 i
def m14680512links : LinksFn := dagLookupLinks 0x882 0x1d0b 4 2 5 1 1 3
def m14680512root := rootAt 14680512 12583104 m14680512stock 3 2 m14680512bounds m14680512forest m14680512links
def m14680512node := nodeAt 14680512 12583104 m14680512stock 3 2 m14680512bounds m14680512forest m14680512links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14680512roots_0 : treeBlock 0 32 m14680512root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14680512roots : treeBlock 0 32 m14680512root = true := m14680512roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14680512nodes_0 : treeBlock 0 2 m14680512node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14680512nodes : treeBlock 0 2 m14680512node = true := m14680512nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14680512lower : Lower 14680512 m14680512stock 12583104 4 :=
  checkedBound (bounds := m14680512bounds) (count := 2) (fuel := 3) (forest := m14680512forest) (links := m14680512links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10486080lower) (by decide +kernel) m14680512roots m14680512nodes
def m15139264stock : List Nat := [448, 458752, 2162752, 4325504, 8651008, 14680064]
def m15139264fact : Nat × List Nat × Nat × Nat := (15139264, m15139264stock, 5, 12910784)
def m15139264bounds : BoundsList := [m15138816fact, m14680512fact]
def m15139264forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15139264links : LinksFn := fun _ _ => none
def m15139264root := rootAt 15139264 12910784 m15139264stock 4 0 m15139264bounds m15139264forest m15139264links
def m15139264node := nodeAt 15139264 12910784 m15139264stock 4 0 m15139264bounds m15139264forest m15139264links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139264roots_0 : treeBlock 0 64 m15139264root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139264roots : treeBlock 0 64 m15139264root = true := m15139264roots_0
theorem m15139264nodes : treeBlock 0 0 m15139264node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139264lower : Lower 15139264 m15139264stock 12910784 5 :=
  checkedBound (bounds := m15139264bounds) (count := 0) (fuel := 4) (forest := m15139264forest) (links := m15139264links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14680512lower) m15138816lower) (by decide +kernel) m15139264roots m15139264nodes
def m10496320stock : List Nat := [320, 10240, 2099264, 8397056, 10485760]
def m10496320fact : Nat × List Nat × Nat × Nat := (10496320, m10496320stock, 4, 8390720)
def m10496320bounds : BoundsList := [m10496000fact, m10486080fact]
def m10496320forest : ForestFn := fun i => decodeNode 1 6 0x38c28 i
def m10496320links : LinksFn := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 3
def m10496320root := rootAt 10496320 8390720 m10496320stock 3 3 m10496320bounds m10496320forest m10496320links
def m10496320node := nodeAt 10496320 8390720 m10496320stock 3 3 m10496320bounds m10496320forest m10496320links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496320roots_0 : treeBlock 0 32 m10496320root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496320roots : treeBlock 0 32 m10496320root = true := m10496320roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496320nodes_0 : treeBlock 0 3 m10496320node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496320nodes : treeBlock 0 3 m10496320node = true := m10496320nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10496320lower : Lower 10496320 m10496320stock 8390720 4 :=
  checkedBound (bounds := m10496320bounds) (count := 3) (fuel := 3) (forest := m10496320forest) (links := m10496320links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10486080lower) m10496000lower) (by decide +kernel) m10496320roots m10496320nodes
def m14694848stock : List Nat := [448, 14336, 2099264, 4198528, 8397056, 14680064]
def m14694848fact : Nat × List Nat × Nat × Nat := (14694848, m14694848stock, 5, 12589248)
def m14694848bounds : BoundsList := [m14694400fact, m14680512fact, m10496320fact]
def m14694848forest : ForestFn := fun i => decodeNode 1 11 0x18f41a868 i
def m14694848links : LinksFn := dagLookupLinks 0xcc61 0x2c78834034 4 2 10 2 1 3
def m14694848root := rootAt 14694848 12589248 m14694848stock 4 3 m14694848bounds m14694848forest m14694848links
def m14694848node := nodeAt 14694848 12589248 m14694848stock 4 3 m14694848bounds m14694848forest m14694848links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848roots_0 : treeBlock 0 64 m14694848root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848roots : treeBlock 0 64 m14694848root = true := m14694848roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848nodes_0 : treeBlock 0 3 m14694848node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848nodes : treeBlock 0 3 m14694848node = true := m14694848nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848lower : Lower 14694848 m14694848stock 12589248 5 :=
  checkedBound (bounds := m14694848bounds) (count := 3) (fuel := 4) (forest := m14694848forest) (links := m14694848links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m10496320lower) m14680512lower) m14694400lower) (by decide +kernel) m14694848roots m14694848nodes
def m15153600stock : List Nat := [448, 14336, 458752, 2164800, 4329600, 8659200, 14680064]
def m15153600fact : Nat × List Nat × Nat × Nat := (15153600, m15153600stock, 6, 12916928)
def m15153600bounds : BoundsList := [m15153152fact, m15139264fact, m14694848fact]
def m15153600forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15153600links : LinksFn := fun _ _ => none
def m15153600root := rootAt 15153600 12916928 m15153600stock 5 0 m15153600bounds m15153600forest m15153600links
def m15153600node := nodeAt 15153600 12916928 m15153600stock 5 0 m15153600bounds m15153600forest m15153600links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600roots_0 : treeBlock 0 64 m15153600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600roots_64 : treeBlock 64 64 m15153600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600roots : treeBlock 0 128 m15153600root = true := (@treeBlock_merge 0 64 64 m15153600root m15153600roots_0 m15153600roots_64)
theorem m15153600nodes : treeBlock 0 0 m15153600node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600lower : Lower 15153600 m15153600stock 12916928 6 :=
  checkedBound (bounds := m15153600bounds) (count := 0) (fuel := 5) (forest := m15153600forest) (links := m15153600links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14694848lower) m15139264lower) m15153152lower) (by decide +kernel) m15153600roots m15153600nodes
def m31488960stock : List Nat := [960, 30720, 2099264, 4198528, 8397056, 16794112, 31457280]
def m31488960fact : Nat × List Nat × Nat × Nat := (31488960, m31488960stock, 5, 12589248)
def m31488960bounds : BoundsList := [m14694848fact]
def m31488960forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m31488960links : LinksFn := fun _ _ => none
def m31488960root := rootAt 31488960 12589248 m31488960stock 4 0 m31488960bounds m31488960forest m31488960links
def m31488960node := nodeAt 31488960 12589248 m31488960stock 4 0 m31488960bounds m31488960forest m31488960links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31488960roots_0 : treeBlock 0 64 m31488960root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31488960roots_64 : treeBlock 64 64 m31488960root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31488960roots : treeBlock 0 128 m31488960root = true := (@treeBlock_merge 0 64 64 m31488960root m31488960roots_0 m31488960roots_64)
theorem m31488960nodes : treeBlock 0 0 m31488960node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31488960lower : Lower 31488960 m31488960stock 12589248 5 :=
  checkedBound (bounds := m31488960bounds) (count := 0) (fuel := 4) (forest := m31488960forest) (links := m31488960links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14694848lower) (by decide +kernel) m31488960roots m31488960nodes
def m473088stock : List Nat := [14336, 67584, 135168, 270336, 458752]
def m473088fact : Nat × List Nat × Nat × Nat := (473088, m473088stock, 4, 333824)
def m473088bounds : BoundsList := [m405504fact]
def m473088forest : ForestFn := fun i => decodeNode 1 6 0xe1a i
def m473088links : LinksFn := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def m473088root := rootAt 473088 333824 m473088stock 3 2 m473088bounds m473088forest m473088links
def m473088node := nodeAt 473088 333824 m473088stock 3 2 m473088bounds m473088forest m473088links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473088roots_0 : treeBlock 0 32 m473088root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473088roots : treeBlock 0 32 m473088root = true := m473088roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473088nodes_0 : treeBlock 0 2 m473088node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473088nodes : treeBlock 0 2 m473088node = true := m473088nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473088lower : Lower 473088 m473088stock 333824 4 :=
  checkedBound (bounds := m473088bounds) (count := 2) (fuel := 3) (forest := m473088forest) (links := m473088links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m405504lower) (by decide +kernel) m473088roots m473088nodes
def m459200stock : List Nat := [448, 65600, 131200, 262400, 458752]
def m459200fact : Nat × List Nat × Nat × Nat := (459200, m459200stock, 4, 327872)
def m459200bounds : BoundsList := [m393600fact]
def m459200forest : ForestFn := fun i => decodeNode 1 6 0xe1a i
def m459200links : LinksFn := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def m459200root := rootAt 459200 327872 m459200stock 3 2 m459200bounds m459200forest m459200links
def m459200node := nodeAt 459200 327872 m459200stock 3 2 m459200bounds m459200forest m459200links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m459200roots_0 : treeBlock 0 32 m459200root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m459200roots : treeBlock 0 32 m459200root = true := m459200roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m459200nodes_0 : treeBlock 0 2 m459200node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m459200nodes : treeBlock 0 2 m459200node = true := m459200nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m459200lower : Lower 459200 m459200stock 327872 4 :=
  checkedBound (bounds := m459200bounds) (count := 2) (fuel := 3) (forest := m459200forest) (links := m459200links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m393600lower) (by decide +kernel) m459200roots m459200nodes
def m405888stock : List Nat := [384, 12288, 135296, 270592, 393216]
def m405888fact : Nat × List Nat × Nat × Nat := (405888, m405888stock, 4, 266368)
def m405888bounds : BoundsList := [m405504fact, m393600fact]
def m405888forest : ForestFn := fun i => decodeNode 1 6 0x38c28 i
def m405888links : LinksFn := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 3
def m405888root := rootAt 405888 266368 m405888stock 3 3 m405888bounds m405888forest m405888links
def m405888node := nodeAt 405888 266368 m405888stock 3 3 m405888bounds m405888forest m405888links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405888roots_0 : treeBlock 0 32 m405888root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405888roots : treeBlock 0 32 m405888root = true := m405888roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405888nodes_0 : treeBlock 0 3 m405888node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405888nodes : treeBlock 0 3 m405888node = true := m405888nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405888lower : Lower 405888 m405888stock 266368 4 :=
  checkedBound (bounds := m405888bounds) (count := 3) (fuel := 3) (forest := m405888forest) (links := m405888links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m393600lower) m405504lower) (by decide +kernel) m405888roots m405888nodes
def m473536stock : List Nat := [448, 14336, 67648, 135296, 270592, 458752]
def m473536fact : Nat × List Nat × Nat × Nat := (473536, m473536stock, 5, 334016)
def m473536bounds : BoundsList := [m473088fact, m459200fact, m405888fact]
def m473536forest : ForestFn := fun i => decodeNode 1 11 0x18f41a870 i
def m473536links : LinksFn := dagLookupLinks 0xcc61 0x2c78834038 4 2 10 2 1 3
def m473536root := rootAt 473536 334016 m473536stock 4 3 m473536bounds m473536forest m473536links
def m473536node := nodeAt 473536 334016 m473536stock 4 3 m473536bounds m473536forest m473536links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473536roots_0 : treeBlock 0 64 m473536root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473536roots : treeBlock 0 64 m473536root = true := m473536roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473536nodes_0 : treeBlock 0 3 m473536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473536nodes : treeBlock 0 3 m473536node = true := m473536nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473536lower : Lower 473536 m473536stock 334016 5 :=
  checkedBound (bounds := m473536bounds) (count := 3) (fuel := 4) (forest := m473536forest) (links := m473536links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m405888lower) m459200lower) m473088lower) (by decide +kernel) m473536roots m473536nodes
def m1014720stock : List Nat := [960, 30720, 67648, 135296, 270592, 541184, 983040]
def m1014720fact : Nat × List Nat × Nat × Nat := (1014720, m1014720stock, 5, 334016)
def m1014720bounds : BoundsList := [m473536fact]
def m1014720forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m1014720links : LinksFn := fun _ _ => none
def m1014720root := rootAt 1014720 334016 m1014720stock 4 0 m1014720bounds m1014720forest m1014720links
def m1014720node := nodeAt 1014720 334016 m1014720stock 4 0 m1014720bounds m1014720forest m1014720links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1014720roots_0 : treeBlock 0 64 m1014720root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1014720roots_64 : treeBlock 64 64 m1014720root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1014720roots : treeBlock 0 128 m1014720root = true := (@treeBlock_merge 0 64 64 m1014720root m1014720roots_0 m1014720roots_64)
theorem m1014720nodes : treeBlock 0 0 m1014720node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1014720lower : Lower 1014720 m1014720stock 334016 5 :=
  checkedBound (bounds := m1014720bounds) (count := 0) (fuel := 4) (forest := m1014720forest) (links := m1014720links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m473536lower) (by decide +kernel) m1014720roots m1014720nodes
def m30307200stock : List Nat := [896, 28672, 917504, 4329600, 8659200, 17318400, 29360128]
def m30307200fact : Nat × List Nat × Nat × Nat := (30307200, m30307200stock, 5, 12849280)
def m30307200bounds : BoundsList := [m30306304fact]
def m30307200forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m30307200links : LinksFn := fun _ _ => none
def m30307200root := rootAt 30307200 12849280 m30307200stock 4 0 m30307200bounds m30307200forest m30307200links
def m30307200node := nodeAt 30307200 12849280 m30307200stock 4 0 m30307200bounds m30307200forest m30307200links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30307200roots_0 : treeBlock 0 64 m30307200root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30307200roots_64 : treeBlock 64 64 m30307200root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30307200roots : treeBlock 0 128 m30307200root = true := (@treeBlock_merge 0 64 64 m30307200root m30307200roots_0 m30307200roots_64)
theorem m30307200nodes : treeBlock 0 0 m30307200node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30307200lower : Lower 30307200 m30307200stock 12849280 5 :=
  checkedBound (bounds := m30307200bounds) (count := 0) (fuel := 4) (forest := m30307200forest) (links := m30307200links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m30306304lower) (by decide +kernel) m30307200roots m30307200nodes
def m28142400stock : List Nat := [832, 26624, 851968, 2164800, 8659200, 17318400, 27262976]
def m28142400fact : Nat × List Nat × Nat × Nat := (28142400, m28142400stock, 5, 8718400)
def m28142400bounds : BoundsList := [m28141568fact]
def m28142400forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m28142400links : LinksFn := fun _ _ => none
def m28142400root := rootAt 28142400 8718400 m28142400stock 4 0 m28142400bounds m28142400forest m28142400links
def m28142400node := nodeAt 28142400 8718400 m28142400stock 4 0 m28142400bounds m28142400forest m28142400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28142400roots_0 : treeBlock 0 64 m28142400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28142400roots_64 : treeBlock 64 64 m28142400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28142400roots : treeBlock 0 128 m28142400root = true := (@treeBlock_merge 0 64 64 m28142400root m28142400roots_0 m28142400roots_64)
theorem m28142400nodes : treeBlock 0 0 m28142400node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28142400lower : Lower 28142400 m28142400stock 8718400 5 :=
  checkedBound (bounds := m28142400bounds) (count := 0) (fuel := 4) (forest := m28142400forest) (links := m28142400links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m28141568lower) (by decide +kernel) m28142400roots m28142400nodes
def m6494208stock : List Nat := [6144, 196608, 2164736, 4329472, 6291456]
def m6494208fact : Nat × List Nat × Nat × Nat := (6494208, m6494208stock, 4, 4265984)
def m6494208bounds : BoundsList := [m6488064fact]
def m6494208forest : ForestFn := fun i => decodeNode 1 6 0xd2c i
def m6494208links : LinksFn := dagLookupLinks 0x882 0x1d16 4 2 5 1 1 3
def m6494208root := rootAt 6494208 4265984 m6494208stock 3 2 m6494208bounds m6494208forest m6494208links
def m6494208node := nodeAt 6494208 4265984 m6494208stock 3 2 m6494208bounds m6494208forest m6494208links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6494208roots_0 : treeBlock 0 32 m6494208root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6494208roots : treeBlock 0 32 m6494208root = true := m6494208roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6494208nodes_0 : treeBlock 0 2 m6494208node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6494208nodes : treeBlock 0 2 m6494208node = true := m6494208nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m6494208lower : Lower 6494208 m6494208stock 4265984 4 :=
  checkedBound (bounds := m6494208bounds) (count := 2) (fuel := 3) (forest := m6494208forest) (links := m6494208links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m6488064lower) (by decide +kernel) m6494208roots m6494208nodes
def m23812096stock : List Nat := [22528, 720896, 2164736, 4329472, 17317888, 23068672]
def m23812096fact : Nat × List Nat × Nat × Nat := (23812096, m23812096stock, 5, 4265984)
def m23812096bounds : BoundsList := [m6494208fact]
def m23812096forest : ForestFn := fun i => decodeNode 3 14 (packDigits [0x405e017005a0078, 0x31a4651594]) i
def m23812096links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x305e40b8416800f, 0x5638aca1b1a2328]) 6 3 11 3 1 4
def m23812096root := rootAt 23812096 4265984 m23812096stock 4 7 m23812096bounds m23812096forest m23812096links
def m23812096node := nodeAt 23812096 4265984 m23812096stock 4 7 m23812096bounds m23812096forest m23812096links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096roots_0 : treeBlock 0 64 m23812096root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096roots : treeBlock 0 64 m23812096root = true := m23812096roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096nodes_0 : treeBlock 0 7 m23812096node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096nodes : treeBlock 0 7 m23812096node = true := m23812096nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096lower : Lower 23812096 m23812096stock 4265984 5 :=
  checkedBound (bounds := m23812096bounds) (count := 7) (fuel := 4) (forest := m23812096forest) (links := m23812096links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m6494208lower) (by decide +kernel) m23812096roots m23812096nodes
def m23812800stock : List Nat := [704, 22528, 720896, 2164800, 4329600, 17318400, 23068672]
def m23812800fact : Nat × List Nat × Nat × Nat := (23812800, m23812800stock, 5, 4266176)
def m23812800bounds : BoundsList := [m23812096fact]
def m23812800forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m23812800links : LinksFn := fun _ _ => none
def m23812800root := rootAt 23812800 4266176 m23812800stock 4 0 m23812800bounds m23812800forest m23812800links
def m23812800node := nodeAt 23812800 4266176 m23812800stock 4 0 m23812800bounds m23812800forest m23812800links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812800roots_0 : treeBlock 0 64 m23812800root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812800roots_64 : treeBlock 64 64 m23812800root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812800roots : treeBlock 0 128 m23812800root = true := (@treeBlock_merge 0 64 64 m23812800root m23812800roots_0 m23812800roots_64)
theorem m23812800nodes : treeBlock 0 0 m23812800node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812800lower : Lower 23812800 m23812800stock 4266176 5 :=
  checkedBound (bounds := m23812800bounds) (count := 0) (fuel := 4) (forest := m23812800forest) (links := m23812800links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23812096lower) (by decide +kernel) m23812800roots m23812800nodes
def m32472000stock : List Nat := [960, 30720, 983040, 2164800, 4329600, 8659200, 17318400, 31457280]
def m32472000fact : Nat × List Nat × Nat × Nat := (32472000, m32472000stock, 7, 12916928)
def m32472000bounds : BoundsList := [m32471040fact, m32441280fact, m15153600fact, m31488960fact, m1014720fact, m30307200fact, m28142400fact, m23812800fact]
def m32472000forest : ForestFn := fun i => decodeNode 1 9 0x178 i
def m32472000links : LinksFn := dagLookupLinks 0x9 0xbc 2 1 8 1 1 2
def m32472000root := rootAt 32472000 12916928 m32472000stock 6 1 m32472000bounds m32472000forest m32472000links
def m32472000node := nodeAt 32472000 12916928 m32472000stock 6 1 m32472000bounds m32472000forest m32472000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots_0 : treeBlock 0 64 m32472000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots_64 : treeBlock 64 64 m32472000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots_128 : treeBlock 128 64 m32472000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots_192 : treeBlock 192 64 m32472000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots : treeBlock 0 256 m32472000root = true := (@treeBlock_merge 0 128 128 m32472000root (@treeBlock_merge 0 64 64 m32472000root m32472000roots_0 m32472000roots_64) (@treeBlock_merge 128 64 64 m32472000root m32472000roots_128 m32472000roots_192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000nodes_0 : treeBlock 0 1 m32472000node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000nodes : treeBlock 0 1 m32472000node = true := m32472000nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000lower : Lower 32472000 m32472000stock 12916928 7 :=
  checkedBound (bounds := m32472000bounds) (count := 1) (fuel := 6) (forest := m32472000forest) (links := m32472000links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23812800lower) m28142400lower) m30307200lower) m1014720lower) m31488960lower) m15153600lower) m32441280lower) m32471040lower) (by decide +kernel) m32472000roots m32472000nodes
def m5406720stock : List Nat := [163840, 1081344, 4325376, 5242880]
def m5406720fact : Nat × List Nat × Nat × Nat := (5406720, m5406720stock, 3, 4227072)
def m5406720bounds : BoundsList := []
def m5406720forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m5406720links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m5406720root := rootAt 5406720 4227072 m5406720stock 2 4 m5406720bounds m5406720forest m5406720links
def m5406720node := nodeAt 5406720 4227072 m5406720stock 2 4 m5406720bounds m5406720forest m5406720links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5406720roots_0 : treeBlock 0 16 m5406720root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5406720roots : treeBlock 0 16 m5406720root = true := m5406720roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5406720nodes_0 : treeBlock 0 4 m5406720node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5406720nodes : treeBlock 0 4 m5406720node = true := m5406720nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5406720lower : Lower 5406720 m5406720stock 4227072 3 :=
  checkedBound (bounds := m5406720bounds) (count := 4) (fuel := 2) (forest := m5406720forest) (links := m5406720links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m5406720roots m5406720nodes
def m14057472stock : List Nat := [425984, 1081344, 4325376, 8650752, 13631488]
def m14057472fact : Nat × List Nat × Nat × Nat := (14057472, m14057472stock, 4, 12877824)
def m14057472bounds : BoundsList := [m5406720fact]
def m14057472forest : ForestFn := fun i => decodeNode 1 6 0xb0e i
def m14057472links : LinksFn := dagLookupLinks 0x882 0x1b07 4 2 5 1 1 3
def m14057472root := rootAt 14057472 12877824 m14057472stock 3 2 m14057472bounds m14057472forest m14057472links
def m14057472node := nodeAt 14057472 12877824 m14057472stock 3 2 m14057472bounds m14057472forest m14057472links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057472roots_0 : treeBlock 0 32 m14057472root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057472roots : treeBlock 0 32 m14057472root = true := m14057472roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057472nodes_0 : treeBlock 0 2 m14057472node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057472nodes : treeBlock 0 2 m14057472node = true := m14057472nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057472lower : Lower 14057472 m14057472stock 12877824 4 :=
  checkedBound (bounds := m14057472bounds) (count := 2) (fuel := 3) (forest := m14057472forest) (links := m14057472links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m5406720lower) (by decide +kernel) m14057472roots m14057472nodes
def m13644800stock : List Nat := [13312, 1049600, 4198400, 8396800, 13631488]
def m13644800fact : Nat × List Nat × Nat × Nat := (13644800, m13644800stock, 4, 12588032)
def m13644800bounds : BoundsList := [m9446400fact]
def m13644800forest : ForestFn := fun i => decodeNode 1 6 0xd16 i
def m13644800links : LinksFn := dagLookupLinks 0x882 0x1d0b 4 2 5 1 1 3
def m13644800root := rootAt 13644800 12588032 m13644800stock 3 2 m13644800bounds m13644800forest m13644800links
def m13644800node := nodeAt 13644800 12588032 m13644800stock 3 2 m13644800bounds m13644800forest m13644800links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644800roots_0 : treeBlock 0 32 m13644800root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644800roots : treeBlock 0 32 m13644800root = true := m13644800roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644800nodes_0 : treeBlock 0 2 m13644800node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644800nodes : treeBlock 0 2 m13644800node = true := m13644800nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644800lower : Lower 13644800 m13644800stock 12588032 4 :=
  checkedBound (bounds := m13644800bounds) (count := 2) (fuel := 3) (forest := m13644800forest) (links := m13644800links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9446400lower) (by decide +kernel) m13644800roots m13644800nodes
def m14070784stock : List Nat := [13312, 425984, 1082368, 4329472, 8658944, 13631488]
def m14070784fact : Nat × List Nat × Nat × Nat := (14070784, m14070784stock, 5, 12882944)
def m14070784bounds : BoundsList := [m14057472fact, m13644800fact]
def m14070784forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14070784links : LinksFn := fun _ _ => none
def m14070784root := rootAt 14070784 12882944 m14070784stock 4 0 m14070784bounds m14070784forest m14070784links
def m14070784node := nodeAt 14070784 12882944 m14070784stock 4 0 m14070784bounds m14070784forest m14070784links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070784roots_0 : treeBlock 0 64 m14070784root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070784roots : treeBlock 0 64 m14070784root = true := m14070784roots_0
theorem m14070784nodes : treeBlock 0 0 m14070784node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070784lower : Lower 14070784 m14070784stock 12882944 5 :=
  checkedBound (bounds := m14070784bounds) (count := 0) (fuel := 4) (forest := m14070784forest) (links := m14070784links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m13644800lower) m14057472lower) (by decide +kernel) m14070784roots m14070784nodes
def m13631904stock : List Nat := [416, 1048608, 4194432, 8388864, 13631488]
def m13631904fact : Nat × List Nat × Nat × Nat := (13631904, m13631904stock, 4, 12583072)
def m13631904bounds : BoundsList := [m9437472fact]
def m13631904forest : ForestFn := fun i => decodeNode 1 6 0xd16 i
def m13631904links : LinksFn := dagLookupLinks 0x882 0x1d0b 4 2 5 1 1 3
def m13631904root := rootAt 13631904 12583072 m13631904stock 3 2 m13631904bounds m13631904forest m13631904links
def m13631904node := nodeAt 13631904 12583072 m13631904stock 3 2 m13631904bounds m13631904forest m13631904links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13631904roots_0 : treeBlock 0 32 m13631904root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13631904roots : treeBlock 0 32 m13631904root = true := m13631904roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13631904nodes_0 : treeBlock 0 2 m13631904node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13631904nodes : treeBlock 0 2 m13631904node = true := m13631904nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13631904lower : Lower 13631904 m13631904stock 12583072 4 :=
  checkedBound (bounds := m13631904bounds) (count := 2) (fuel := 3) (forest := m13631904forest) (links := m13631904links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9437472lower) (by decide +kernel) m13631904roots m13631904nodes
def m14057888stock : List Nat := [416, 425984, 1081376, 4325504, 8651008, 13631488]
def m14057888fact : Nat × List Nat × Nat × Nat := (14057888, m14057888stock, 5, 12877984)
def m14057888bounds : BoundsList := [m14057472fact, m13631904fact]
def m14057888forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14057888links : LinksFn := fun _ _ => none
def m14057888root := rootAt 14057888 12877984 m14057888stock 4 0 m14057888bounds m14057888forest m14057888links
def m14057888node := nodeAt 14057888 12877984 m14057888stock 4 0 m14057888bounds m14057888forest m14057888links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057888roots_0 : treeBlock 0 64 m14057888root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057888roots : treeBlock 0 64 m14057888root = true := m14057888roots_0
theorem m14057888nodes : treeBlock 0 0 m14057888node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057888lower : Lower 14057888 m14057888stock 12877984 5 :=
  checkedBound (bounds := m14057888bounds) (count := 0) (fuel := 4) (forest := m14057888forest) (links := m14057888links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m13631904lower) m14057472lower) (by decide +kernel) m14057888roots m14057888nodes
def m9446688stock : List Nat := [288, 9216, 1049632, 8397056, 9437184]
def m9446688fact : Nat × List Nat × Nat × Nat := (9446688, m9446688stock, 4, 8389664)
def m9446688bounds : BoundsList := [m9446400fact, m9437472fact]
def m9446688forest : ForestFn := fun i => decodeNode 1 6 0x38c28 i
def m9446688links : LinksFn := dagLookupLinks 0xccc3 0x5c3814 4 2 5 2 1 3
def m9446688root := rootAt 9446688 8389664 m9446688stock 3 3 m9446688bounds m9446688forest m9446688links
def m9446688node := nodeAt 9446688 8389664 m9446688stock 3 3 m9446688bounds m9446688forest m9446688links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446688roots_0 : treeBlock 0 32 m9446688root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446688roots : treeBlock 0 32 m9446688root = true := m9446688roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446688nodes_0 : treeBlock 0 3 m9446688node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446688nodes : treeBlock 0 3 m9446688node = true := m9446688nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9446688lower : Lower 9446688 m9446688stock 8389664 4 :=
  checkedBound (bounds := m9446688bounds) (count := 3) (fuel := 3) (forest := m9446688forest) (links := m9446688links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9437472lower) m9446400lower) (by decide +kernel) m9446688roots m9446688nodes
def m13645216stock : List Nat := [416, 13312, 1049632, 4198528, 8397056, 13631488]
def m13645216fact : Nat × List Nat × Nat × Nat := (13645216, m13645216stock, 5, 12588192)
def m13645216bounds : BoundsList := [m13644800fact, m13631904fact, m9446688fact]
def m13645216forest : ForestFn := fun i => decodeNode 1 11 0x18f41a868 i
def m13645216links : LinksFn := dagLookupLinks 0xcc61 0x2c78834034 4 2 10 2 1 3
def m13645216root := rootAt 13645216 12588192 m13645216stock 4 3 m13645216bounds m13645216forest m13645216links
def m13645216node := nodeAt 13645216 12588192 m13645216stock 4 3 m13645216bounds m13645216forest m13645216links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216roots_0 : treeBlock 0 64 m13645216root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216roots : treeBlock 0 64 m13645216root = true := m13645216roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216nodes_0 : treeBlock 0 3 m13645216node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216nodes : treeBlock 0 3 m13645216node = true := m13645216nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216lower : Lower 13645216 m13645216stock 12588192 5 :=
  checkedBound (bounds := m13645216bounds) (count := 3) (fuel := 4) (forest := m13645216forest) (links := m13645216links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9446688lower) m13631904lower) m13644800lower) (by decide +kernel) m13645216roots m13645216nodes
def m14071200stock : List Nat := [416, 13312, 425984, 1082400, 4329600, 8659200, 13631488]
def m14071200fact : Nat × List Nat × Nat × Nat := (14071200, m14071200stock, 6, 12883104)
def m14071200bounds : BoundsList := [m14070784fact, m14057888fact, m13645216fact]
def m14071200forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14071200links : LinksFn := fun _ _ => none
def m14071200root := rootAt 14071200 12883104 m14071200stock 5 0 m14071200bounds m14071200forest m14071200links
def m14071200node := nodeAt 14071200 12883104 m14071200stock 5 0 m14071200bounds m14071200forest m14071200links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071200roots_0 : treeBlock 0 64 m14071200root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071200roots_64 : treeBlock 64 64 m14071200root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071200roots : treeBlock 0 128 m14071200root = true := (@treeBlock_merge 0 64 64 m14071200root m14071200roots_0 m14071200roots_64)
theorem m14071200nodes : treeBlock 0 0 m14071200node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071200lower : Lower 14071200 m14071200stock 12883104 6 :=
  checkedBound (bounds := m14071200bounds) (count := 0) (fuel := 5) (forest := m14071200forest) (links := m14071200links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m13645216lower) m14057888lower) m14070784lower) (by decide +kernel) m14071200roots m14071200nodes
def m30439328stock : List Nat := [928, 29696, 1049632, 4198528, 8397056, 16794112, 30408704]
def m30439328fact : Nat × List Nat × Nat × Nat := (30439328, m30439328stock, 5, 12588192)
def m30439328bounds : BoundsList := [m13645216fact]
def m30439328forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m30439328links : LinksFn := fun _ _ => none
def m30439328root := rootAt 30439328 12588192 m30439328stock 4 0 m30439328bounds m30439328forest m30439328links
def m30439328node := nodeAt 30439328 12588192 m30439328stock 4 0 m30439328bounds m30439328forest m30439328links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30439328roots_0 : treeBlock 0 64 m30439328root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30439328roots_64 : treeBlock 64 64 m30439328root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30439328roots : treeBlock 0 128 m30439328root = true := (@treeBlock_merge 0 64 64 m30439328root m30439328roots_0 m30439328roots_64)
theorem m30439328nodes : treeBlock 0 0 m30439328node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30439328lower : Lower 30439328 m30439328stock 12588192 5 :=
  checkedBound (bounds := m30439328bounds) (count := 0) (fuel := 4) (forest := m30439328forest) (links := m30439328links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m13645216lower) (by decide +kernel) m30439328roots m30439328nodes
def m439296stock : List Nat := [13312, 33792, 135168, 270336, 425984]
def m439296fact : Nat × List Nat × Nat × Nat := (439296, m439296stock, 4, 300032)
def m439296bounds : BoundsList := [m405504fact]
def m439296forest : ForestFn := fun i => decodeNode 1 6 0xe1a i
def m439296links : LinksFn := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def m439296root := rootAt 439296 300032 m439296stock 3 2 m439296bounds m439296forest m439296links
def m439296node := nodeAt 439296 300032 m439296stock 3 2 m439296bounds m439296forest m439296links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439296roots_0 : treeBlock 0 32 m439296root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439296roots : treeBlock 0 32 m439296root = true := m439296roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439296nodes_0 : treeBlock 0 2 m439296node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439296nodes : treeBlock 0 2 m439296node = true := m439296nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439296lower : Lower 439296 m439296stock 300032 4 :=
  checkedBound (bounds := m439296bounds) (count := 2) (fuel := 3) (forest := m439296forest) (links := m439296links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m405504lower) (by decide +kernel) m439296roots m439296nodes
def m426400stock : List Nat := [416, 32800, 131200, 262400, 425984]
def m426400fact : Nat × List Nat × Nat × Nat := (426400, m426400stock, 4, 295072)
def m426400bounds : BoundsList := [m393600fact]
def m426400forest : ForestFn := fun i => decodeNode 1 6 0xe1a i
def m426400links : LinksFn := dagLookupLinks 0x882 0x1e0d 4 2 5 1 1 3
def m426400root := rootAt 426400 295072 m426400stock 3 2 m426400bounds m426400forest m426400links
def m426400node := nodeAt 426400 295072 m426400stock 3 2 m426400bounds m426400forest m426400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m426400roots_0 : treeBlock 0 32 m426400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m426400roots : treeBlock 0 32 m426400root = true := m426400roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m426400nodes_0 : treeBlock 0 2 m426400node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m426400nodes : treeBlock 0 2 m426400node = true := m426400nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m426400lower : Lower 426400 m426400stock 295072 4 :=
  checkedBound (bounds := m426400bounds) (count := 2) (fuel := 3) (forest := m426400forest) (links := m426400links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m393600lower) (by decide +kernel) m426400roots m426400nodes
def m439712stock : List Nat := [416, 13312, 33824, 135296, 270592, 425984]
def m439712fact : Nat × List Nat × Nat × Nat := (439712, m439712stock, 5, 300192)
def m439712bounds : BoundsList := [m439296fact, m426400fact, m405888fact]
def m439712forest : ForestFn := fun i => decodeNode 1 11 0x18f41a870 i
def m439712links : LinksFn := dagLookupLinks 0xcc61 0x2c78834038 4 2 10 2 1 3
def m439712root := rootAt 439712 300192 m439712stock 4 3 m439712bounds m439712forest m439712links
def m439712node := nodeAt 439712 300192 m439712stock 4 3 m439712bounds m439712forest m439712links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439712roots_0 : treeBlock 0 64 m439712root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439712roots : treeBlock 0 64 m439712root = true := m439712roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439712nodes_0 : treeBlock 0 3 m439712node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439712nodes : treeBlock 0 3 m439712node = true := m439712nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439712lower : Lower 439712 m439712stock 300192 5 :=
  checkedBound (bounds := m439712bounds) (count := 3) (fuel := 4) (forest := m439712forest) (links := m439712links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m405888lower) m426400lower) m439296lower) (by decide +kernel) m439712roots m439712nodes
def m980896stock : List Nat := [928, 29696, 33824, 135296, 270592, 541184, 950272]
def m980896fact : Nat × List Nat × Nat × Nat := (980896, m980896stock, 5, 300192)
def m980896bounds : BoundsList := [m439712fact]
def m980896forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m980896links : LinksFn := fun _ _ => none
def m980896root := rootAt 980896 300192 m980896stock 4 0 m980896bounds m980896forest m980896links
def m980896node := nodeAt 980896 300192 m980896stock 4 0 m980896bounds m980896forest m980896links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m980896roots_0 : treeBlock 0 64 m980896root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m980896roots_64 : treeBlock 64 64 m980896root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m980896roots : treeBlock 0 128 m980896root = true := (@treeBlock_merge 0 64 64 m980896root m980896roots_0 m980896roots_64)
theorem m980896nodes : treeBlock 0 0 m980896node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m980896lower : Lower 980896 m980896stock 300192 5 :=
  checkedBound (bounds := m980896bounds) (count := 0) (fuel := 4) (forest := m980896forest) (links := m980896links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m439712lower) (by decide +kernel) m980896roots m980896nodes
def m27060000stock : List Nat := [800, 25600, 819200, 1082400, 8659200, 17318400, 26214400]
def m27060000fact : Nat × List Nat × Nat × Nat := (27060000, m27060000stock, 5, 8684576)
def m27060000bounds : BoundsList := [m27059200fact]
def m27060000forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m27060000links : LinksFn := fun _ _ => none
def m27060000root := rootAt 27060000 8684576 m27060000stock 4 0 m27060000bounds m27060000forest m27060000links
def m27060000node := nodeAt 27060000 8684576 m27060000stock 4 0 m27060000bounds m27060000forest m27060000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27060000roots_0 : treeBlock 0 64 m27060000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27060000roots_64 : treeBlock 64 64 m27060000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27060000roots : treeBlock 0 128 m27060000root = true := (@treeBlock_merge 0 64 64 m27060000root m27060000roots_0 m27060000roots_64)
theorem m27060000nodes : treeBlock 0 0 m27060000node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27060000lower : Lower 27060000 m27060000stock 8684576 5 :=
  checkedBound (bounds := m27060000bounds) (count := 0) (fuel := 4) (forest := m27060000forest) (links := m27060000links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m27059200lower) (by decide +kernel) m27060000roots m27060000nodes
def m5411840stock : List Nat := [5120, 163840, 1082368, 4329472, 5242880]
def m5411840fact : Nat × List Nat × Nat × Nat := (5411840, m5411840stock, 4, 4232192)
def m5411840bounds : BoundsList := [m5406720fact]
def m5411840forest : ForestFn := fun i => decodeNode 1 6 0xd2c i
def m5411840links : LinksFn := dagLookupLinks 0x882 0x1d16 4 2 5 1 1 3
def m5411840root := rootAt 5411840 4232192 m5411840stock 3 2 m5411840bounds m5411840forest m5411840links
def m5411840node := nodeAt 5411840 4232192 m5411840stock 3 2 m5411840bounds m5411840forest m5411840links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5411840roots_0 : treeBlock 0 32 m5411840root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5411840roots : treeBlock 0 32 m5411840root = true := m5411840roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5411840nodes_0 : treeBlock 0 2 m5411840node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5411840nodes : treeBlock 0 2 m5411840node = true := m5411840nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m5411840lower : Lower 5411840 m5411840stock 4232192 4 :=
  checkedBound (bounds := m5411840bounds) (count := 2) (fuel := 3) (forest := m5411840forest) (links := m5411840links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m5406720lower) (by decide +kernel) m5411840roots m5411840nodes
def m22729728stock : List Nat := [21504, 688128, 1082368, 4329472, 17317888, 22020096]
def m22729728fact : Nat × List Nat × Nat × Nat := (22729728, m22729728stock, 5, 4232192)
def m22729728bounds : BoundsList := [m5411840fact]
def m22729728forest : ForestFn := fun i => decodeNode 3 14 (packDigits [0x405e017005a0078, 0x31a4651594]) i
def m22729728links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x305e40b8416800f, 0x5638aca1b1a2328]) 6 3 11 3 1 4
def m22729728root := rootAt 22729728 4232192 m22729728stock 4 7 m22729728bounds m22729728forest m22729728links
def m22729728node := nodeAt 22729728 4232192 m22729728stock 4 7 m22729728bounds m22729728forest m22729728links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22729728roots_0 : treeBlock 0 64 m22729728root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22729728roots : treeBlock 0 64 m22729728root = true := m22729728roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22729728nodes_0 : treeBlock 0 7 m22729728node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22729728nodes : treeBlock 0 7 m22729728node = true := m22729728nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22729728lower : Lower 22729728 m22729728stock 4232192 5 :=
  checkedBound (bounds := m22729728bounds) (count := 7) (fuel := 4) (forest := m22729728forest) (links := m22729728links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m5411840lower) (by decide +kernel) m22729728roots m22729728nodes
def m22730400stock : List Nat := [672, 21504, 688128, 1082400, 4329600, 17318400, 22020096]
def m22730400fact : Nat × List Nat × Nat × Nat := (22730400, m22730400stock, 5, 4232352)
def m22730400bounds : BoundsList := [m22729728fact]
def m22730400forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m22730400links : LinksFn := fun _ _ => none
def m22730400root := rootAt 22730400 4232352 m22730400stock 4 0 m22730400bounds m22730400forest m22730400links
def m22730400node := nodeAt 22730400 4232352 m22730400stock 4 0 m22730400bounds m22730400forest m22730400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22730400roots_0 : treeBlock 0 64 m22730400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22730400roots_64 : treeBlock 64 64 m22730400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22730400roots : treeBlock 0 128 m22730400root = true := (@treeBlock_merge 0 64 64 m22730400root m22730400roots_0 m22730400roots_64)
theorem m22730400nodes : treeBlock 0 0 m22730400node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22730400lower : Lower 22730400 m22730400stock 4232352 5 :=
  checkedBound (bounds := m22730400bounds) (count := 0) (fuel := 4) (forest := m22730400forest) (links := m22730400links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m22729728lower) (by decide +kernel) m22730400roots m22730400nodes
def m31389600stock : List Nat := [928, 29696, 950272, 1082400, 4329600, 8659200, 17318400, 30408704]
def m31389600fact : Nat × List Nat × Nat × Nat := (31389600, m31389600stock, 7, 12883104)
def m31389600bounds : BoundsList := [m31388672fact, m31359904fact, m14071200fact, m30439328fact, m980896fact, m30307200fact, m27060000fact, m22730400fact]
def m31389600forest : ForestFn := fun i => decodeNode 1 9 0x178 i
def m31389600links : LinksFn := dagLookupLinks 0x9 0xbc 2 1 8 1 1 2
def m31389600root := rootAt 31389600 12883104 m31389600stock 6 1 m31389600bounds m31389600forest m31389600links
def m31389600node := nodeAt 31389600 12883104 m31389600stock 6 1 m31389600bounds m31389600forest m31389600links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600roots_0 : treeBlock 0 64 m31389600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600roots_64 : treeBlock 64 64 m31389600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600roots_128 : treeBlock 128 64 m31389600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600roots_192 : treeBlock 192 64 m31389600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600roots : treeBlock 0 256 m31389600root = true := (@treeBlock_merge 0 128 128 m31389600root (@treeBlock_merge 0 64 64 m31389600root m31389600roots_0 m31389600roots_64) (@treeBlock_merge 128 64 64 m31389600root m31389600roots_128 m31389600roots_192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600nodes_0 : treeBlock 0 1 m31389600node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600nodes : treeBlock 0 1 m31389600node = true := m31389600nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600lower : Lower 31389600 m31389600stock 12883104 7 :=
  checkedBound (bounds := m31389600bounds) (count := 1) (fuel := 6) (forest := m31389600forest) (links := m31389600links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m22730400lower) m27060000lower) m30307200lower) m980896lower) m30439328lower) m14071200lower) m31359904lower) m31388672lower) (by decide +kernel) m31389600roots m31389600nodes
def m7569408stock : List Nat := [229376, 1081344, 2162688, 4325376, 7340032]
def m7569408fact : Nat × List Nat × Nat × Nat := (7569408, m7569408stock, 4, 4292608)
def m7569408bounds : BoundsList := [m6488064fact, m5406720fact]
def m7569408forest : ForestFn := fun i => decodeNode 1 6 0x32c12 i
def m7569408links : LinksFn := dagLookupLinks 0xccc3 0x593809 4 2 5 2 1 3
def m7569408root := rootAt 7569408 4292608 m7569408stock 3 3 m7569408bounds m7569408forest m7569408links
def m7569408node := nodeAt 7569408 4292608 m7569408stock 3 3 m7569408bounds m7569408forest m7569408links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569408roots_0 : treeBlock 0 32 m7569408root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569408roots : treeBlock 0 32 m7569408root = true := m7569408roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569408nodes_0 : treeBlock 0 3 m7569408node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569408nodes : treeBlock 0 3 m7569408node = true := m7569408nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569408lower : Lower 7569408 m7569408stock 4292608 4 :=
  checkedBound (bounds := m7569408bounds) (count := 3) (fuel := 3) (forest := m7569408forest) (links := m7569408links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m5406720lower) m6488064lower) (by decide +kernel) m7569408roots m7569408nodes
def m16220160stock : List Nat := [491520, 1081344, 2162688, 4325376, 8650752, 15728640]
def m16220160fact : Nat × List Nat × Nat × Nat := (16220160, m16220160stock, 5, 12943360)
def m16220160bounds : BoundsList := [m15138816fact, m14057472fact, m7569408fact]
def m16220160forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16220160links : LinksFn := fun _ _ => none
def m16220160root := rootAt 16220160 12943360 m16220160stock 4 0 m16220160bounds m16220160forest m16220160links
def m16220160node := nodeAt 16220160 12943360 m16220160stock 4 0 m16220160bounds m16220160forest m16220160links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220160roots_0 : treeBlock 0 64 m16220160root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220160roots : treeBlock 0 64 m16220160root = true := m16220160roots_0
theorem m16220160nodes : treeBlock 0 0 m16220160node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220160lower : Lower 16220160 m16220160stock 12943360 5 :=
  checkedBound (bounds := m16220160bounds) (count := 0) (fuel := 4) (forest := m16220160forest) (links := m16220160links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m7569408lower) m14057472lower) m15138816lower) (by decide +kernel) m16220160roots m16220160nodes
def m15744000stock : List Nat := [15360, 1049600, 2099200, 4198400, 8396800, 15728640]
def m15744000fact : Nat × List Nat × Nat × Nat := (15744000, m15744000stock, 5, 12590080)
def m15744000bounds : BoundsList := [m14694400fact, m13644800fact, m11545600fact]
def m15744000forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15744000links : LinksFn := fun _ _ => none
def m15744000root := rootAt 15744000 12590080 m15744000stock 4 0 m15744000bounds m15744000forest m15744000links
def m15744000node := nodeAt 15744000 12590080 m15744000stock 4 0 m15744000bounds m15744000forest m15744000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744000roots_0 : treeBlock 0 64 m15744000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744000roots : treeBlock 0 64 m15744000root = true := m15744000roots_0
theorem m15744000nodes : treeBlock 0 0 m15744000node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744000lower : Lower 15744000 m15744000stock 12590080 5 :=
  checkedBound (bounds := m15744000bounds) (count := 0) (fuel := 4) (forest := m15744000forest) (links := m15744000links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11545600lower) m13644800lower) m14694400lower) (by decide +kernel) m15744000roots m15744000nodes
def m16235520stock : List Nat := [15360, 491520, 1082368, 2164736, 4329472, 8658944, 15728640]
def m16235520fact : Nat × List Nat × Nat × Nat := (16235520, m16235520stock, 6, 12950528)
def m16235520bounds : BoundsList := [m16220160fact, m15744000fact]
def m16235520forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16235520links : LinksFn := fun _ _ => none
def m16235520root := rootAt 16235520 12950528 m16235520stock 5 0 m16235520bounds m16235520forest m16235520links
def m16235520node := nodeAt 16235520 12950528 m16235520stock 5 0 m16235520bounds m16235520forest m16235520links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots_0 : treeBlock 0 64 m16235520root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots_64 : treeBlock 64 64 m16235520root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots : treeBlock 0 128 m16235520root = true := (@treeBlock_merge 0 64 64 m16235520root m16235520roots_0 m16235520roots_64)
theorem m16235520nodes : treeBlock 0 0 m16235520node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520lower : Lower 16235520 m16235520stock 12950528 6 :=
  checkedBound (bounds := m16235520bounds) (count := 0) (fuel := 5) (forest := m16235520forest) (links := m16235520links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744000lower) m16220160lower) (by decide +kernel) m16235520roots m16235520nodes
def m15729120stock : List Nat := [480, 1048608, 2097216, 4194432, 8388864, 15728640]
def m15729120fact : Nat × List Nat × Nat × Nat := (15729120, m15729120stock, 5, 12583136)
def m15729120bounds : BoundsList := [m14680512fact, m13631904fact, m11534688fact]
def m15729120forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15729120links : LinksFn := fun _ _ => none
def m15729120root := rootAt 15729120 12583136 m15729120stock 4 0 m15729120bounds m15729120forest m15729120links
def m15729120node := nodeAt 15729120 12583136 m15729120stock 4 0 m15729120bounds m15729120forest m15729120links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15729120roots_0 : treeBlock 0 64 m15729120root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15729120roots : treeBlock 0 64 m15729120root = true := m15729120roots_0
theorem m15729120nodes : treeBlock 0 0 m15729120node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15729120lower : Lower 15729120 m15729120stock 12583136 5 :=
  checkedBound (bounds := m15729120bounds) (count := 0) (fuel := 4) (forest := m15729120forest) (links := m15729120links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11534688lower) m13631904lower) m14680512lower) (by decide +kernel) m15729120roots m15729120nodes
def m16220640stock : List Nat := [480, 491520, 1081376, 2162752, 4325504, 8651008, 15728640]
def m16220640fact : Nat × List Nat × Nat × Nat := (16220640, m16220640stock, 6, 12943584)
def m16220640bounds : BoundsList := [m16220160fact, m15729120fact]
def m16220640forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16220640links : LinksFn := fun _ _ => none
def m16220640root := rootAt 16220640 12943584 m16220640stock 5 0 m16220640bounds m16220640forest m16220640links
def m16220640node := nodeAt 16220640 12943584 m16220640stock 5 0 m16220640bounds m16220640forest m16220640links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220640roots_0 : treeBlock 0 64 m16220640root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220640roots_64 : treeBlock 64 64 m16220640root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220640roots : treeBlock 0 128 m16220640root = true := (@treeBlock_merge 0 64 64 m16220640root m16220640roots_0 m16220640roots_64)
theorem m16220640nodes : treeBlock 0 0 m16220640node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220640lower : Lower 16220640 m16220640stock 12943584 6 :=
  checkedBound (bounds := m16220640bounds) (count := 0) (fuel := 5) (forest := m16220640forest) (links := m16220640links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15729120lower) m16220160lower) (by decide +kernel) m16220640roots m16220640nodes
def m15744480stock : List Nat := [480, 15360, 1049632, 2099264, 4198528, 8397056, 15728640]
def m15744480fact : Nat × List Nat × Nat × Nat := (15744480, m15744480stock, 5, 12590304)
def m15744480bounds : BoundsList := [m15744000fact]
def m15744480forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15744480links : LinksFn := fun _ _ => none
def m15744480root := rootAt 15744480 12590304 m15744480stock 4 0 m15744480bounds m15744480forest m15744480links
def m15744480node := nodeAt 15744480 12590304 m15744480stock 4 0 m15744480bounds m15744480forest m15744480links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480roots_0 : treeBlock 0 64 m15744480root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480roots_64 : treeBlock 64 64 m15744480root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480roots : treeBlock 0 128 m15744480root = true := (@treeBlock_merge 0 64 64 m15744480root m15744480roots_0 m15744480roots_64)
theorem m15744480nodes : treeBlock 0 0 m15744480node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480lower : Lower 15744480 m15744480stock 12590304 5 :=
  checkedBound (bounds := m15744480bounds) (count := 0) (fuel := 4) (forest := m15744480forest) (links := m15744480links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744000lower) (by decide +kernel) m15744480roots m15744480nodes
def m507360stock : List Nat := [480, 15360, 33824, 67648, 135296, 270592, 491520]
def m507360fact : Nat × List Nat × Nat × Nat := (507360, m507360stock, 5, 367840)
def m507360bounds : BoundsList := [m473536fact]
def m507360forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m507360links : LinksFn := fun _ _ => none
def m507360root := rootAt 507360 367840 m507360stock 4 0 m507360bounds m507360forest m507360links
def m507360node := nodeAt 507360 367840 m507360stock 4 0 m507360bounds m507360forest m507360links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507360roots_0 : treeBlock 0 64 m507360root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507360roots_64 : treeBlock 64 64 m507360root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507360roots : treeBlock 0 128 m507360root = true := (@treeBlock_merge 0 64 64 m507360root m507360roots_0 m507360roots_64)
theorem m507360nodes : treeBlock 0 0 m507360node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507360lower : Lower 507360 m507360stock 367840 5 :=
  checkedBound (bounds := m507360bounds) (count := 0) (fuel := 4) (forest := m507360forest) (links := m507360links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m473536lower) (by decide +kernel) m507360roots m507360nodes
def m11906400stock : List Nat := [352, 11264, 360448, 1082400, 2164800, 8659200, 11534336]
def m11906400fact : Nat × List Nat × Nat × Nat := (11906400, m11906400stock, 5, 8752224)
def m11906400bounds : BoundsList := [m11906048fact]
def m11906400forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m11906400links : LinksFn := fun _ _ => none
def m11906400root := rootAt 11906400 8752224 m11906400stock 4 0 m11906400bounds m11906400forest m11906400links
def m11906400node := nodeAt 11906400 8752224 m11906400stock 4 0 m11906400bounds m11906400forest m11906400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906400roots_0 : treeBlock 0 64 m11906400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906400roots_64 : treeBlock 64 64 m11906400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906400roots : treeBlock 0 128 m11906400root = true := (@treeBlock_merge 0 64 64 m11906400root m11906400roots_0 m11906400roots_64)
theorem m11906400nodes : treeBlock 0 0 m11906400node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906400lower : Lower 11906400 m11906400stock 8752224 5 :=
  checkedBound (bounds := m11906400bounds) (count := 0) (fuel := 4) (forest := m11906400forest) (links := m11906400links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11906048lower) (by decide +kernel) m11906400roots m11906400nodes
def m7576576stock : List Nat := [7168, 229376, 1082368, 2164736, 4329472, 7340032]
def m7576576fact : Nat × List Nat × Nat × Nat := (7576576, m7576576stock, 5, 4299776)
def m7576576bounds : BoundsList := [m7569408fact, m6494208fact, m5411840fact]
def m7576576forest : ForestFn := fun i => decodeNode 1 11 0x18ec0e864 i
def m7576576links : LinksFn := dagLookupLinks 0xcc61 0x2c7481c032 4 2 10 2 1 3
def m7576576root := rootAt 7576576 4299776 m7576576stock 4 3 m7576576bounds m7576576forest m7576576links
def m7576576node := nodeAt 7576576 4299776 m7576576stock 4 3 m7576576bounds m7576576forest m7576576links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576576roots_0 : treeBlock 0 64 m7576576root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576576roots : treeBlock 0 64 m7576576root = true := m7576576roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576576nodes_0 : treeBlock 0 3 m7576576node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576576nodes : treeBlock 0 3 m7576576node = true := m7576576nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576576lower : Lower 7576576 m7576576stock 4299776 5 :=
  checkedBound (bounds := m7576576bounds) (count := 3) (fuel := 4) (forest := m7576576forest) (links := m7576576links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m5411840lower) m6494208lower) m7569408lower) (by decide +kernel) m7576576roots m7576576nodes
def m7576800stock : List Nat := [224, 7168, 229376, 1082400, 2164800, 4329600, 7340032]
def m7576800fact : Nat × List Nat × Nat × Nat := (7576800, m7576800stock, 5, 4300000)
def m7576800bounds : BoundsList := [m7576576fact]
def m7576800forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m7576800links : LinksFn := fun _ _ => none
def m7576800root := rootAt 7576800 4300000 m7576800stock 4 0 m7576800bounds m7576800forest m7576800links
def m7576800node := nodeAt 7576800 4300000 m7576800stock 4 0 m7576800bounds m7576800forest m7576800links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576800roots_0 : treeBlock 0 64 m7576800root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576800roots_64 : treeBlock 64 64 m7576800root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576800roots : treeBlock 0 128 m7576800root = true := (@treeBlock_merge 0 64 64 m7576800root m7576800roots_0 m7576800roots_64)
theorem m7576800nodes : treeBlock 0 0 m7576800node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576800lower : Lower 7576800 m7576800stock 4300000 5 :=
  checkedBound (bounds := m7576800bounds) (count := 0) (fuel := 4) (forest := m7576800forest) (links := m7576800links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m7576576lower) (by decide +kernel) m7576800roots m7576800nodes
def m16236000stock : List Nat := [480, 15360, 491520, 1082400, 2164800, 4329600, 8659200, 15728640]
def m16236000fact : Nat × List Nat × Nat × Nat := (16236000, m16236000stock, 7, 12950752)
def m16236000bounds : BoundsList := [m16235520fact, m16220640fact, m15153600fact, m14071200fact, m15744480fact, m507360fact, m11906400fact, m7576800fact]
def m16236000forest : ForestFn := fun i => decodeNode 1 9 0x1c8 i
def m16236000links : LinksFn := dagLookupLinks 0x9 0xe4 2 1 8 1 1 2
def m16236000root := rootAt 16236000 12950752 m16236000stock 6 1 m16236000bounds m16236000forest m16236000links
def m16236000node := nodeAt 16236000 12950752 m16236000stock 6 1 m16236000bounds m16236000forest m16236000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots_0 : treeBlock 0 64 m16236000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots_64 : treeBlock 64 64 m16236000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots_128 : treeBlock 128 64 m16236000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots_192 : treeBlock 192 64 m16236000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots : treeBlock 0 256 m16236000root = true := (@treeBlock_merge 0 128 128 m16236000root (@treeBlock_merge 0 64 64 m16236000root m16236000roots_0 m16236000roots_64) (@treeBlock_merge 128 64 64 m16236000root m16236000roots_128 m16236000roots_192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000nodes_0 : treeBlock 0 1 m16236000node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000nodes : treeBlock 0 1 m16236000node = true := m16236000nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000lower : Lower 16236000 m16236000stock 12950752 7 :=
  checkedBound (bounds := m16236000bounds) (count := 1) (fuel := 6) (forest := m16236000forest) (links := m16236000links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m7576800lower) m11906400lower) m507360lower) m15744480lower) m14071200lower) m15153600lower) m16220640lower) m16235520lower) (by decide +kernel) m16236000roots m16236000nodes
def m33554400stock : List Nat := [992, 31744, 1015808, 1082400, 2164800, 4329600, 8659200, 17318400, 32505856]
def m33554400fact : Nat × List Nat × Nat × Nat := (33554400, m33554400stock, 8, 12950752)
def m33554400bounds : BoundsList := [m33553408fact, m33522656fact, m32472000fact, m31389600fact, m16236000fact]
def m33554400forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33554400links : LinksFn := fun _ _ => none
def m33554400root := rootAt 33554400 12950752 m33554400stock 7 0 m33554400bounds m33554400forest m33554400links
def m33554400node := nodeAt 33554400 12950752 m33554400stock 7 0 m33554400bounds m33554400forest m33554400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_0 : treeBlock 0 64 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_64 : treeBlock 64 64 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_128 : treeBlock 128 64 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_192 : treeBlock 192 64 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_256 : treeBlock 256 64 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_320 : treeBlock 320 64 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_384 : treeBlock 384 64 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_448 : treeBlock 448 64 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots : treeBlock 0 512 m33554400root = true := (@treeBlock_merge 0 256 256 m33554400root (@treeBlock_merge 0 128 128 m33554400root (@treeBlock_merge 0 64 64 m33554400root m33554400roots_0 m33554400roots_64) (@treeBlock_merge 128 64 64 m33554400root m33554400roots_128 m33554400roots_192)) (@treeBlock_merge 256 128 128 m33554400root (@treeBlock_merge 256 64 64 m33554400root m33554400roots_256 m33554400roots_320) (@treeBlock_merge 384 64 64 m33554400root m33554400roots_384 m33554400roots_448)))
theorem m33554400nodes : treeBlock 0 0 m33554400node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400lower : Lower 33554400 m33554400stock 12950752 8 :=
  checkedBound (bounds := m33554400bounds) (count := 0) (fuel := 7) (forest := m33554400forest) (links := m33554400links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16236000lower) m31389600lower) m32472000lower) m33522656lower) m33553408lower) (by decide +kernel) m33554400roots m33554400nodes
def m393228stock : List Nat := [12, 131076, 262152, 393216]
def m393228fact : Nat × List Nat × Nat × Nat := (393228, m393228stock, 3, 262148)
def m393228bounds : BoundsList := []
def m393228forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m393228links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m393228root := rootAt 393228 262148 m393228stock 2 4 m393228bounds m393228forest m393228links
def m393228node := nodeAt 393228 262148 m393228stock 2 4 m393228bounds m393228forest m393228links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393228roots_0 : treeBlock 0 16 m393228root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393228roots : treeBlock 0 16 m393228root = true := m393228roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393228nodes_0 : treeBlock 0 4 m393228node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393228nodes : treeBlock 0 4 m393228node = true := m393228nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m393228lower : Lower 393228 m393228stock 262148 3 :=
  checkedBound (bounds := m393228bounds) (count := 4) (fuel := 2) (forest := m393228forest) (links := m393228links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m393228roots m393228nodes
def m12976140stock : List Nat := [12, 393216, 4325380, 8650760, 12582912]
def m12976140fact : Nat × List Nat × Nat × Nat := (12976140, m12976140stock, 4, 12845060)
def m12976140bounds : BoundsList := [m393228fact]
def m12976140forest : ForestFn := fun i => decodeNode 1 5 0x2ce i
def m12976140links : LinksFn := dagLookupLinks 0x882 0x6c7 4 2 4 1 1 3
def m12976140root := rootAt 12976140 12845060 m12976140stock 3 2 m12976140bounds m12976140forest m12976140links
def m12976140node := nodeAt 12976140 12845060 m12976140stock 3 2 m12976140bounds m12976140forest m12976140links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976140roots_0 : treeBlock 0 32 m12976140root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976140roots : treeBlock 0 32 m12976140root = true := m12976140roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976140nodes_0 : treeBlock 0 2 m12976140node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976140nodes : treeBlock 0 2 m12976140node = true := m12976140nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976140lower : Lower 12976140 m12976140stock 12845060 4 :=
  checkedBound (bounds := m12976140bounds) (count := 2) (fuel := 3) (forest := m12976140forest) (links := m12976140links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m393228lower) (by decide +kernel) m12976140roots m12976140nodes
def m30277660stock : List Nat := [28, 917504, 4325380, 8650760, 17301520, 29360128]
def m30277660fact : Nat × List Nat × Nat × Nat := (30277660, m30277660stock, 5, 12845060)
def m30277660bounds : BoundsList := [m12976140fact]
def m30277660forest : ForestFn := fun i => decodeNode 3 13 (packDigits [0x440bc05c02d0078, 0x639010a1]) i
def m30277660links : LinksFn := dagLookupLinks 0xe78c62820804 (packDigits [0x830bc82e10b400f, 0x50714106c7102]) 6 3 10 3 1 4
def m30277660root := rootAt 30277660 12845060 m30277660stock 4 7 m30277660bounds m30277660forest m30277660links
def m30277660node := nodeAt 30277660 12845060 m30277660stock 4 7 m30277660bounds m30277660forest m30277660links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30277660roots_0 : treeBlock 0 64 m30277660root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30277660roots : treeBlock 0 64 m30277660root = true := m30277660roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30277660nodes_0 : treeBlock 0 7 m30277660node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30277660nodes : treeBlock 0 7 m30277660node = true := m30277660nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30277660lower : Lower 30277660 m30277660stock 12845060 5 :=
  checkedBound (bounds := m30277660bounds) (count := 7) (fuel := 4) (forest := m30277660forest) (links := m30277660links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12976140lower) (by decide +kernel) m30277660roots m30277660nodes
def m196614stock : List Nat := [6, 65538, 131076, 196608]
def m196614fact : Nat × List Nat × Nat × Nat := (196614, m196614stock, 3, 65540)
def m196614bounds : BoundsList := []
def m196614forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m196614links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m196614root := rootAt 196614 65540 m196614stock 2 4 m196614bounds m196614forest m196614links
def m196614node := nodeAt 196614 65540 m196614stock 2 4 m196614bounds m196614forest m196614links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m196614roots_0 : treeBlock 0 16 m196614root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m196614roots : treeBlock 0 16 m196614root = true := m196614roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m196614nodes_0 : treeBlock 0 4 m196614node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m196614nodes : treeBlock 0 4 m196614node = true := m196614nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m196614lower : Lower 196614 m196614stock 65540 3 :=
  checkedBound (bounds := m196614bounds) (count := 4) (fuel := 2) (forest := m196614forest) (links := m196614links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m196614roots m196614nodes
def m458766stock : List Nat := [14, 65538, 131076, 262152, 458752]
def m458766fact : Nat × List Nat × Nat × Nat := (458766, m458766stock, 4, 327684)
def m458766bounds : BoundsList := [m393228fact, m196614fact]
def m458766forest : ForestFn := fun i => decodeNode 1 6 0x2aa0a i
def m458766links : LinksFn := dagLookupLinks 0xccc3 0x553405 4 2 5 2 1 3
def m458766root := rootAt 458766 327684 m458766stock 3 3 m458766bounds m458766forest m458766links
def m458766node := nodeAt 458766 327684 m458766stock 3 3 m458766bounds m458766forest m458766links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m458766roots_0 : treeBlock 0 32 m458766root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m458766roots : treeBlock 0 32 m458766root = true := m458766roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m458766nodes_0 : treeBlock 0 3 m458766node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m458766nodes : treeBlock 0 3 m458766node = true := m458766nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m458766lower : Lower 458766 m458766stock 327684 4 :=
  checkedBound (bounds := m458766bounds) (count := 3) (fuel := 3) (forest := m458766forest) (links := m458766links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m196614lower) m393228lower) (by decide +kernel) m458766roots m458766nodes
def m15138830stock : List Nat := [14, 458752, 2162690, 4325380, 8650760, 14680064]
def m15138830fact : Nat × List Nat × Nat × Nat := (15138830, m15138830stock, 5, 12910596)
def m15138830bounds : BoundsList := [m15138816fact, m458766fact]
def m15138830forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15138830links : LinksFn := fun _ _ => none
def m15138830root := rootAt 15138830 12910596 m15138830stock 4 0 m15138830bounds m15138830forest m15138830links
def m15138830node := nodeAt 15138830 12910596 m15138830stock 4 0 m15138830bounds m15138830forest m15138830links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830roots_0 : treeBlock 0 64 m15138830root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830roots : treeBlock 0 64 m15138830root = true := m15138830roots_0
theorem m15138830nodes : treeBlock 0 0 m15138830node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830lower : Lower 15138830 m15138830stock 12910596 5 :=
  checkedBound (bounds := m15138830bounds) (count := 0) (fuel := 4) (forest := m15138830forest) (links := m15138830links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m458766lower) m15138816lower) (by decide +kernel) m15138830roots m15138830nodes
def m32440350stock : List Nat := [30, 983040, 2162690, 4325380, 8650760, 17301520, 31457280]
def m32440350fact : Nat × List Nat × Nat × Nat := (32440350, m32440350stock, 6, 12910596)
def m32440350bounds : BoundsList := [m30277660fact, m15138830fact]
def m32440350forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32440350links : LinksFn := fun _ _ => none
def m32440350root := rootAt 32440350 12910596 m32440350stock 5 0 m32440350bounds m32440350forest m32440350links
def m32440350node := nodeAt 32440350 12910596 m32440350stock 5 0 m32440350bounds m32440350forest m32440350links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32440350roots_0 : treeBlock 0 64 m32440350root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32440350roots_64 : treeBlock 64 64 m32440350root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32440350roots : treeBlock 0 128 m32440350root = true := (@treeBlock_merge 0 64 64 m32440350root m32440350roots_0 m32440350roots_64)
theorem m32440350nodes : treeBlock 0 0 m32440350node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32440350lower : Lower 32440350 m32440350stock 12910596 6 :=
  checkedBound (bounds := m32440350bounds) (count := 0) (fuel := 5) (forest := m32440350forest) (links := m32440350links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15138830lower) m30277660lower) (by decide +kernel) m32440350roots m32440350nodes
def m163845stock : List Nat := [5, 32769, 131076, 163840]
def m163845fact : Nat × List Nat × Nat × Nat := (163845, m163845stock, 3, 32772)
def m163845bounds : BoundsList := []
def m163845forest : ForestFn := fun i => decodeNode 1 5 0xc5146 i
def m163845links : LinksFn := dagLookupLinks 0x20820804 0x78a8a83 6 3 4 2 1 4
def m163845root := rootAt 163845 32772 m163845stock 2 4 m163845bounds m163845forest m163845links
def m163845node := nodeAt 163845 32772 m163845stock 2 4 m163845bounds m163845forest m163845links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m163845roots_0 : treeBlock 0 16 m163845root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m163845roots : treeBlock 0 16 m163845root = true := m163845roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m163845nodes_0 : treeBlock 0 4 m163845node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m163845nodes : treeBlock 0 4 m163845node = true := m163845nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m163845lower : Lower 163845 m163845stock 32772 3 :=
  checkedBound (bounds := m163845bounds) (count := 4) (fuel := 2) (forest := m163845forest) (links := m163845links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m163845roots m163845nodes
def m425997stock : List Nat := [13, 32769, 131076, 262152, 425984]
def m425997fact : Nat × List Nat × Nat × Nat := (425997, m425997stock, 4, 294916)
def m425997bounds : BoundsList := [m393228fact, m163845fact]
def m425997forest : ForestFn := fun i => decodeNode 1 6 0x2aa0a i
def m425997links : LinksFn := dagLookupLinks 0xccc3 0x553405 4 2 5 2 1 3
def m425997root := rootAt 425997 294916 m425997stock 3 3 m425997bounds m425997forest m425997links
def m425997node := nodeAt 425997 294916 m425997stock 3 3 m425997bounds m425997forest m425997links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m425997roots_0 : treeBlock 0 32 m425997root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m425997roots : treeBlock 0 32 m425997root = true := m425997roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m425997nodes_0 : treeBlock 0 3 m425997node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m425997nodes : treeBlock 0 3 m425997node = true := m425997nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m425997lower : Lower 425997 m425997stock 294916 4 :=
  checkedBound (bounds := m425997bounds) (count := 3) (fuel := 3) (forest := m425997forest) (links := m425997links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m163845lower) m393228lower) (by decide +kernel) m425997roots m425997nodes
def m14057485stock : List Nat := [13, 425984, 1081345, 4325380, 8650760, 13631488]
def m14057485fact : Nat × List Nat × Nat × Nat := (14057485, m14057485stock, 5, 12877828)
def m14057485bounds : BoundsList := [m14057472fact, m425997fact]
def m14057485forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14057485links : LinksFn := fun _ _ => none
def m14057485root := rootAt 14057485 12877828 m14057485stock 4 0 m14057485bounds m14057485forest m14057485links
def m14057485node := nodeAt 14057485 12877828 m14057485stock 4 0 m14057485bounds m14057485forest m14057485links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057485roots_0 : treeBlock 0 64 m14057485root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057485roots : treeBlock 0 64 m14057485root = true := m14057485roots_0
theorem m14057485nodes : treeBlock 0 0 m14057485node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057485lower : Lower 14057485 m14057485stock 12877828 5 :=
  checkedBound (bounds := m14057485bounds) (count := 0) (fuel := 4) (forest := m14057485forest) (links := m14057485links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m425997lower) m14057472lower) (by decide +kernel) m14057485roots m14057485nodes
def m31359005stock : List Nat := [29, 950272, 1081345, 4325380, 8650760, 17301520, 30408704]
def m31359005fact : Nat × List Nat × Nat × Nat := (31359005, m31359005stock, 6, 12877828)
def m31359005bounds : BoundsList := [m30277660fact, m14057485fact]
def m31359005forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m31359005links : LinksFn := fun _ _ => none
def m31359005root := rootAt 31359005 12877828 m31359005stock 5 0 m31359005bounds m31359005forest m31359005links
def m31359005node := nodeAt 31359005 12877828 m31359005stock 5 0 m31359005bounds m31359005forest m31359005links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31359005roots_0 : treeBlock 0 64 m31359005root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31359005roots_64 : treeBlock 64 64 m31359005root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31359005roots : treeBlock 0 128 m31359005root = true := (@treeBlock_merge 0 64 64 m31359005root m31359005roots_0 m31359005roots_64)
theorem m31359005nodes : treeBlock 0 0 m31359005node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31359005lower : Lower 31359005 m31359005stock 12877828 6 :=
  checkedBound (bounds := m31359005bounds) (count := 0) (fuel := 5) (forest := m31359005forest) (links := m31359005links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14057485lower) m30277660lower) (by decide +kernel) m31359005roots m31359005nodes
def m491535stock : List Nat := [15, 32769, 65538, 131076, 262152, 491520]
def m491535fact : Nat × List Nat × Nat × Nat := (491535, m491535stock, 4, 360452)
def m491535bounds : BoundsList := [m458766fact]
def m491535forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m491535links : LinksFn := fun _ _ => none
def m491535root := rootAt 491535 360452 m491535stock 3 0 m491535bounds m491535forest m491535links
def m491535node := nodeAt 491535 360452 m491535stock 3 0 m491535bounds m491535forest m491535links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m491535roots_0 : treeBlock 0 64 m491535root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m491535roots : treeBlock 0 64 m491535root = true := m491535roots_0
theorem m491535nodes : treeBlock 0 0 m491535node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m491535lower : Lower 491535 m491535stock 360452 4 :=
  checkedBound (bounds := m491535bounds) (count := 0) (fuel := 3) (forest := m491535forest) (links := m491535links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m458766lower) (by decide +kernel) m491535roots m491535nodes
def m7569415stock : List Nat := [7, 229376, 1081345, 2162690, 4325380, 7340032]
def m7569415fact : Nat × List Nat × Nat × Nat := (7569415, m7569415stock, 4, 4292612)
def m7569415bounds : BoundsList := [m7569408fact]
def m7569415forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m7569415links : LinksFn := fun _ _ => none
def m7569415root := rootAt 7569415 4292612 m7569415stock 3 0 m7569415bounds m7569415forest m7569415links
def m7569415node := nodeAt 7569415 4292612 m7569415stock 3 0 m7569415bounds m7569415forest m7569415links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569415roots_0 : treeBlock 0 64 m7569415root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569415roots : treeBlock 0 64 m7569415root = true := m7569415roots_0
theorem m7569415nodes : treeBlock 0 0 m7569415node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569415lower : Lower 7569415 m7569415stock 4292612 4 :=
  checkedBound (bounds := m7569415bounds) (count := 0) (fuel := 3) (forest := m7569415forest) (links := m7569415links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m7569408lower) (by decide +kernel) m7569415roots m7569415nodes
def m16220175stock : List Nat := [15, 491520, 1081345, 2162690, 4325380, 8650760, 15728640]
def m16220175fact : Nat × List Nat × Nat × Nat := (16220175, m16220175stock, 6, 12943364)
def m16220175bounds : BoundsList := [m16220160fact, m15138830fact, m14057485fact, m491535fact, m7569415fact]
def m16220175forest : ForestFn := fun i => decodeNode 3 13 (packDigits [0x44c74e2841d2390, 0x32939]) i
def m16220175links : LinksFn := dagLookupLinks 0x31c29a28301 (packDigits [0x93c74b141074072, 0x131c4ca172]) 6 3 10 3 1 4
def m16220175root := rootAt 16220175 12943364 m16220175stock 5 6 m16220175bounds m16220175forest m16220175links
def m16220175node := nodeAt 16220175 12943364 m16220175stock 5 6 m16220175bounds m16220175forest m16220175links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175roots_0 : treeBlock 0 64 m16220175root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175roots_64 : treeBlock 64 64 m16220175root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175roots : treeBlock 0 128 m16220175root = true := (@treeBlock_merge 0 64 64 m16220175root m16220175roots_0 m16220175roots_64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175nodes_0 : treeBlock 0 6 m16220175node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175nodes : treeBlock 0 6 m16220175node = true := m16220175nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175lower : Lower 16220175 m16220175stock 12943364 6 :=
  checkedBound (bounds := m16220175bounds) (count := 6) (fuel := 5) (forest := m16220175forest) (links := m16220175links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m7569415lower) m491535lower) m14057485lower) m15138830lower) m16220160lower) (by decide +kernel) m16220175roots m16220175nodes
def m33521695stock : List Nat := [31, 1015808, 1081345, 2162690, 4325380, 8650760, 17301520, 32505856]
def m33521695fact : Nat × List Nat × Nat × Nat := (33521695, m33521695stock, 7, 12943364)
def m33521695bounds : BoundsList := [m32440350fact, m31359005fact, m16220175fact]
def m33521695forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33521695links : LinksFn := fun _ _ => none
def m33521695root := rootAt 33521695 12943364 m33521695stock 6 0 m33521695bounds m33521695forest m33521695links
def m33521695node := nodeAt 33521695 12943364 m33521695stock 6 0 m33521695bounds m33521695forest m33521695links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695roots_0 : treeBlock 0 64 m33521695root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695roots_64 : treeBlock 64 64 m33521695root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695roots_128 : treeBlock 128 64 m33521695root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695roots_192 : treeBlock 192 64 m33521695root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695roots : treeBlock 0 256 m33521695root = true := (@treeBlock_merge 0 128 128 m33521695root (@treeBlock_merge 0 64 64 m33521695root m33521695roots_0 m33521695roots_64) (@treeBlock_merge 128 64 64 m33521695root m33521695roots_128 m33521695roots_192))
theorem m33521695nodes : treeBlock 0 0 m33521695node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695lower : Lower 33521695 m33521695stock 12943364 7 :=
  checkedBound (bounds := m33521695bounds) (count := 0) (fuel := 6) (forest := m33521695forest) (links := m33521695links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16220175lower) m31359005lower) m32440350lower) (by decide +kernel) m33521695roots m33521695nodes
def m33553439stock : List Nat := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856]
def m33553439fact : Nat × List Nat × Nat × Nat := (33553439, m33553439stock, 8, 12950532)
def m33553439bounds : BoundsList := [m33553408fact, m33521695fact]
def m33553439forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33553439links : LinksFn := fun _ _ => none
def m33553439root := rootAt 33553439 12950532 m33553439stock 7 0 m33553439bounds m33553439forest m33553439links
def m33553439node := nodeAt 33553439 12950532 m33553439stock 7 0 m33553439bounds m33553439forest m33553439links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_0 : treeBlock 0 64 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_64 : treeBlock 64 64 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_128 : treeBlock 128 64 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_192 : treeBlock 192 64 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_256 : treeBlock 256 64 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_320 : treeBlock 320 64 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_384 : treeBlock 384 64 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_448 : treeBlock 448 64 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots : treeBlock 0 512 m33553439root = true := (@treeBlock_merge 0 256 256 m33553439root (@treeBlock_merge 0 128 128 m33553439root (@treeBlock_merge 0 64 64 m33553439root m33553439roots_0 m33553439roots_64) (@treeBlock_merge 128 64 64 m33553439root m33553439roots_128 m33553439roots_192)) (@treeBlock_merge 256 128 128 m33553439root (@treeBlock_merge 256 64 64 m33553439root m33553439roots_256 m33553439roots_320) (@treeBlock_merge 384 64 64 m33553439root m33553439roots_384 m33553439roots_448)))
theorem m33553439nodes : treeBlock 0 0 m33553439node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439lower : Lower 33553439 m33553439stock 12950532 8 :=
  checkedBound (bounds := m33553439bounds) (count := 0) (fuel := 7) (forest := m33553439forest) (links := m33553439links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m33521695lower) m33553408lower) (by decide +kernel) m33553439roots m33553439nodes
def m33554431stock : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def m33554431fact : Nat × List Nat × Nat × Nat := (33554431, m33554431stock, 9, 12950756)
def m33554431bounds : BoundsList := [m33554400fact, m33553439fact]
def m33554431forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33554431links : LinksFn := fun _ _ => none
def m33554431root := rootAt 33554431 12950756 m33554431stock 8 0 m33554431bounds m33554431forest m33554431links
def m33554431node := nodeAt 33554431 12950756 m33554431stock 8 0 m33554431bounds m33554431forest m33554431links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_0 : treeBlock 0 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_64 : treeBlock 64 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_128 : treeBlock 128 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_192 : treeBlock 192 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_256 : treeBlock 256 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_320 : treeBlock 320 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_384 : treeBlock 384 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_448 : treeBlock 448 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_512 : treeBlock 512 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_576 : treeBlock 576 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_640 : treeBlock 640 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_704 : treeBlock 704 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_768 : treeBlock 768 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_832 : treeBlock 832 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_896 : treeBlock 896 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_960 : treeBlock 960 64 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots : treeBlock 0 1024 m33554431root = true := (@treeBlock_merge 0 512 512 m33554431root (@treeBlock_merge 0 256 256 m33554431root (@treeBlock_merge 0 128 128 m33554431root (@treeBlock_merge 0 64 64 m33554431root m33554431roots_0 m33554431roots_64) (@treeBlock_merge 128 64 64 m33554431root m33554431roots_128 m33554431roots_192)) (@treeBlock_merge 256 128 128 m33554431root (@treeBlock_merge 256 64 64 m33554431root m33554431roots_256 m33554431roots_320) (@treeBlock_merge 384 64 64 m33554431root m33554431roots_384 m33554431roots_448))) (@treeBlock_merge 512 256 256 m33554431root (@treeBlock_merge 512 128 128 m33554431root (@treeBlock_merge 512 64 64 m33554431root m33554431roots_512 m33554431roots_576) (@treeBlock_merge 640 64 64 m33554431root m33554431roots_640 m33554431roots_704)) (@treeBlock_merge 768 128 128 m33554431root (@treeBlock_merge 768 64 64 m33554431root m33554431roots_768 m33554431roots_832) (@treeBlock_merge 896 64 64 m33554431root m33554431roots_896 m33554431roots_960))))
theorem m33554431nodes : treeBlock 0 0 m33554431node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431lower : Lower 33554431 m33554431stock 12950756 9 :=
  checkedBound (bounds := m33554431bounds) (count := 0) (fuel := 8) (forest := m33554431forest) (links := m33554431links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m33553439lower) m33554400lower) (by decide +kernel) m33554431roots m33554431nodes

end PEqualNP.Outside.V_meta_123777__k9

open PEqualNP.Outside.V_meta_123777__k9 in
theorem PEqualNP.Outside.V_meta_123777__k9 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950756 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950756 (5 * i.val + j.val)) C →
  9 ≤ C.size)) := by
  constructor
  ·
    refine ⟨{ gates := [
      ⟨.or, [3, 5]⟩,
      ⟨.or, [10, 6]⟩,
      ⟨.or, [7, 4]⟩,
      ⟨.or, [0, 12]⟩,
      ⟨.or, [11, 12]⟩,
      ⟨.and, [11, 13]⟩,
      ⟨.or, [15, 9]⟩,
      ⟨.not, [16]⟩,
      ⟨.and, [17, 14]⟩], output := 18 }, ?_, by decide, by decide, by decide +kernel⟩
    simp [PEqualNP.MetaComplexity.FanInTwo]
  ·
    intro C hfan _ hrep
    by_contra! hsmall
    let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000,
      0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
    let goal : BitVec 25 := 12950756
    have checked : Lower (fullMask 25) (raw.map BitVec.toNat) goal.toNat 9 := by
      apply promiseLowerStock (stock := m33554431stock) (by decide +kernel)
      exact m33554431lower
    exact promiseLower raw goal (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950756 (5*i.val+j.val))
      (by decide +kernel) (by decide +kernel) checked (by decide : 8 < 9)
      ⟨C, hfan, (by omega), hrep⟩
