import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123838__k12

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
theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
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
theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]
theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i
theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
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
def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]
theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩
theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih
def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w
theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩
theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)
theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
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
def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)
theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok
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
def SignedSeparates (mask goal : Nat) (s : Finset Nat) : Prop :=
  ∃ pol : Nat → Bool, ∀ p n, mask.testBit p = true → mask.testBit n = true →
    goal.testBit p = true → goal.testBit n = false →
    ∃ x ∈ s, x.testBit p = pol x ∧ x.testBit n = !(pol x)
theorem signedBin {op dir : Bool} {a b p n : Nat}
    (onP : (binWord op a b).testBit p = dir)
    (onN : (binWord op a b).testBit n = !dir) :
    (a.testBit p = dir ∧ a.testBit n = !dir) ∨
    (b.testBit p = dir ∧ b.testBit n = !dir) := by
  cases op <;> cases dir <;> cases h1 : a.testBit p <;> cases h2 : a.testBit n <;>
    cases h3 : b.testBit p <;> cases h4 : b.testBit n <;>
    simp_all [binWord, Nat.testBit_and, Nat.testBit_or]
theorem tightSigned {k t mask goal : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (size : S.card + t = k+1) :
    SignedSeparates mask goal S := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    exact ⟨fun _ => true, fun _ _ _ _ hp hn => ⟨goal, by simp, hp, hn⟩⟩
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,fresh,tail⟩ | ⟨U,a,b,op,rfl,_,_,ab,fresh,tail⟩
    · let z := mask ^^^ a
      have zU : z ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have cap := (liveWordSize tail).2
      change (insert z U).card + u ≤ k+1 at cap
      rw [Finset.card_insert_of_notMem zU] at cap
      have aU : a ∉ U := by
        intro mem
        rw [Finset.insert_eq_of_mem mem] at size
        omega
      rw [Finset.card_insert_of_notMem aU] at size
      obtain ⟨pol,sep⟩ := ih tail (by
        change (insert z U).card + u = k+1
        rw [Finset.card_insert_of_notMem zU]
        omega)
      refine ⟨fun x => if x = a then !(pol z) else pol x, ?_⟩
      intro p n mp mn gp gn
      obtain ⟨x,hm,xp,xn⟩ := sep p n mp mn gp gn
      rcases Finset.mem_insert.mp hm with rfl | mem
      · refine ⟨a, Finset.mem_insert_self .., ?_, ?_⟩
        · simpa [z,Nat.testBit_xor,mp] using congrArg Bool.not xp
        · simpa [z,Nat.testBit_xor,mn] using congrArg Bool.not xn
      · have neq : x ≠ a := fun h => aU (h ▸ mem)
        exact ⟨x, Finset.mem_insert_of_mem mem, by simpa [neq] using xp, by simpa [neq] using xn⟩
    · let z := binWord op a b
      have zU : z ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have cap := (liveWordSize tail).2
      change (insert z U).card + t ≤ k+1 at cap
      rw [Finset.card_insert_of_notMem zU] at cap
      have ca := Finset.card_insert_le a (insert b U)
      have cb := Finset.card_insert_le b U
      have aU : a ∉ U := by
        intro ha
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)] at size
        omega
      have bU : b ∉ U := by
        intro hb
        rw [Finset.insert_eq_of_mem hb] at size
        have := Finset.card_insert_le a U
        omega
      have an : a ∉ insert b U := by simp [ab, aU]
      rw [Finset.card_insert_of_notMem an, Finset.card_insert_of_notMem bU] at size
      obtain ⟨pol,sep⟩ := ih tail (by
        change (insert z U).card + t = k+1
        rw [Finset.card_insert_of_notMem zU]
        omega)
      refine ⟨fun x => if x=a ∨ x=b then pol z else pol x, ?_⟩
      intro p n mp mn gp gn
      obtain ⟨x,hm,xp,xn⟩ := sep p n mp mn gp gn
      rcases Finset.mem_insert.mp hm with rfl | mem
      · rcases signedBin xp xn with h | h
        · exact ⟨a, Finset.mem_insert_self .., by simpa using h.1, by simpa using h.2⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by simpa using h.1, by simpa using h.2⟩
      · have na : x ≠ a := fun h => aU (h ▸ mem)
        have nb : x ≠ b := fun h => bU (h ▸ mem)
        exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem), by simpa [na,nb] using xp, by simpa [na,nb] using xn⟩
theorem nearSigned {mask goal fuel : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)}
    (live : WordViable mask goal (fuel,ws,hist)) (near : ws.length = fuel) :
    SignedSeparates mask goal ws.toFinset := by
  obtain ⟨nd,k,t,cap,h⟩ := live
  change ws.Nodup at nd
  change LiveWord mask goal k t ws.toFinset at h
  change k ≤ fuel at cap
  have card := (liveWordSize h).2
  rw [List.toFinset_card_of_nodup nd] at card
  by_cases mono : t = 0
  · subst t
    exact ⟨fun _ => true, fun _ _ _ _ hp hn => liveDirected h hp hn⟩
  · apply tightSigned h
    rw [List.toFinset_card_of_nodup nd]
    omega
def orientBits (mask w : Nat) (dir : Bool) : Nat :=
  if dir then w else mask ^^^ w
theorem orientBit {mask w i : Nat} {dir : Bool} (hm : mask.testBit i = true)
    (h : (orientBits mask w dir).testBit i = true) : w.testBit i = dir := by
  cases dir <;> cases hv : w.testBit i <;> simp_all [orientBits, Nat.testBit_xor]
def wordDir (mask goal : Nat) (ws : List Nat) (w : Nat) (dir : Bool) : Bool :=
  dagPartition false (ws.filter (fun v => v != w))
    ((mask &&& goal) &&& orientBits mask w dir)
    ((mask &&& (mask ^^^ goal)) &&& orientBits mask w (!dir))
def unateCheck (mask goal : Nat) (ws : List Nat) : Bool :=
  ws.all (fun w => wordDir mask goal ws w true || wordDir mask goal ws w false)
theorem unateCheckOk {mask goal : Nat} {ws : List Nat}
    (h : SignedSeparates mask goal ws.toFinset) : unateCheck mask goal ws = true := by
  obtain ⟨pol, sep⟩ := h
  apply List.all_eq_true.mpr
  intro w _
  have ok : wordDir mask goal ws w (!(pol w)) = true := by
    cases res : wordDir mask goal ws w (!(pol w)) with
    | true => rfl
    | false =>
      exfalso
      unfold wordDir at res
      obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound res
      simp only [Nat.testBit_and, Bool.and_eq_true] at hp hn
      have gn : goal.testBit n = false := by
        have tmp := hn.1.2
        simpa [Nat.testBit_xor,hn.1.1] using tmp
      have wd := orientBit hp.1.1 hp.2
      obtain ⟨v,mem,vp,vn⟩ := sep p n hp.1.1 hn.1.1 hp.1.2 gn
      by_cases eq : v = w
      · subst v
        have bad := vp.symm.trans wd
        cases hw : pol w <;> simp [hw] at bad
      · have mem' : v ∈ ws.filter (fun x => x != w) :=
          List.mem_filter.mpr ⟨List.mem_toFinset.mp mem,bne_iff_ne.mpr eq⟩
        have same : v.testBit p = v.testBit n := agree v mem'
        have bad := vp.symm.trans (same.trans vn)
        cases hv : pol v <;> simp [hv] at bad
  cases hv : pol w <;> simp_all
def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal)) ||
        (ws.length == fuel && !unateCheck mask goal ws) ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) || cut state))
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
def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
    treeBlock 0 n (fun a =>
      let visit := fun b op retains =>
        dagForceWord (state.2.1.getD a 0) (fun x =>
          dagForceWord (state.2.1.getD b 0) (fun y =>
            dagForceWord (dagGateWord mask op x y) (fun out =>
              treeBlock 0 retains (fun keep =>
                let token := gateToken a b op keep
                if dagTooWide n state.1 token then true else
                  match dagDirectChild mask state a b op keep x y out with
                  | none => true
                  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                      let child := (fuel, forced, history)
                      dagLocal mask goal chart cut child || reference token child)))))
      visit a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
        treeBlock 0 2 (fun op => visit b op 4)))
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
  have signs : (ws.length == fuel && !unateCheck mask goal ws) = false := by
    by_cases near : ws.length = fuel
    · have checked := unateCheckOk (nearSigned viable near)
      simp [near,checked]
    · simp [near]
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, signs, fit, hm]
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
    simp [dagLocal, signs, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, signs, fit, hz, tight, sep, noCut]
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
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,openChild,Bool.false_or] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,openChild,Bool.false_or] using atKeep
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
def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal
def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)
theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok
theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩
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
theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)
theorem inheritedLower {mask cut goal target low : Nat} {stock other : List Nat}
    (submask : mask &&& cut = cut) (same : goal &&& cut = target)
    (supply : stock.all (fun w => availableB cut other (w &&& cut)) = true)
    (proved : Lower cut other target low) : Lower mask stock goal low := by
  apply lowerMap (fun w => w &&& cut) (by simp) submask
    (fun a => by change (mask ^^^ a) &&& cut = _; rw [Nat.and_xor_distrib_right, submask])
    (fun a b => by change (a &&& b) &&& cut = _; simp [Nat.and_assoc, Nat.and_left_comm, Nat.and_comm])
    (fun a b => Nat.and_or_distrib_right a b cut) (suppliesOfCheck supply)
  rwa [same]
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
abbrev MoveTable := Array (List (List (Nat × Nat) × List (Nat × Nat)))
abbrev MoveCertificate := List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))
def digitFields (blocks : Nat → List Nat) (blockLength perDigit width i : Nat) : Nat :=
  let j := i / perDigit
  let digit := (blocks (j / blockLength)).getD (j % blockLength) 0
  unpack digit width (i % perDigit)
def edgeLookup (buckets slots mulA mulB width : Nat) (offsets codes : Nat → Nat)
    (parent token : Nat) : Option (Nat × Nat) :=
  let key := parent * 65536 + token + 1
  let hashA := (key * mulA) % 2147483647
  let hashB := (key * mulB) % 2147483647
  let shift := offsets (hashA % buckets)
  let index := (hashB + shift * (1 + (hashA / buckets) % (slots - 1))) % slots
  let code := codes index
  if code == 0 then none else some ((code - 1) &&& (2 ^ width - 1), (code - 1) >>> width)
def rootAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (moves : MoveTable) (links : LinksFn) (chart : Option ({ rows : List Nat // rows.length = 24 })) (token : Nat) : Bool :=
  let state := rootState stock fuel token
  dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state
def nodeAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (moves : MoveTable) (links : LinksFn) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Nat → Bool :=
  dagCheckNode mask goal chart (dagKnownCloses goal bounds) count
    (dagTrace mask stock fuel forest) moves links (0,0) (fun _ => [])
def inputsOK (mask goal : Nat) (stock : List Nat) (bounds : BoundsList) : Bool :=
  (mask &&& fullMask 25 == mask) && (goal &&& mask == goal) &&
    (goal != 0 && goal != mask) && stock.all (fun w => w &&& mask == w) &&
    decide stock.Nodup && bounds.all (fun b => mask &&& b.1 == b.1)
theorem checkedBound {mask goal fuel count : Nat} {stock : List Nat} {bounds : BoundsList}
    {forest : ForestFn} {moves : MoveTable} {links : LinksFn} (known : Known bounds)
    (autoOK : DagMovesOK mask goal 25 moves) {chart : Option ({ rows : List Nat // rows.length = 24 })} (hc : chartCheck goal chart = true)
    (ok : inputsOK mask goal stock bounds = true)
    (roots : treeBlock 0 (2^stock.length) (rootAt mask goal stock fuel count bounds forest moves links chart) = true)
    (nodes : treeBlock 0 count (nodeAt mask goal stock fuel count bounds forest moves links chart) = true) :
    Lower mask stock goal (fuel+1) := by
  simp only [inputsOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hm,hg⟩,proper⟩,hs⟩,nd⟩,sub⟩ := ok
  apply lowerDag (width := 25) (chart := chart) (moves := moves) (witnesses := [])
    (sample := (0,0)) (tags := fun _ => []) (forest := forest) (links := links)
    hm hg proper (chartOfCheck hc) autoOK (stockMaskedOfCheck hs) nd
    (by rfl) known (fun b hb => beq_iff_eq.mp (List.all_eq_true.mp sub b hb)) _ nodes
  exact roots

def case1_stock : List Nat := [10240, 67584, 270336]
def case1_fact : Nat × List Nat × Nat × Nat := (337920, case1_stock, 4, 264192)
def case1_bounds : BoundsList := []
def case1_forest : ForestFn := fun i => decodeNode 1 4 0xa6 i
def case1_links : LinksFn := dagLookupLinks 0x882 0x1a3 4 2 3 1 1 3
def case1_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 18, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 16, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def case1_root := rootAt 337920 264192 case1_stock 3 2 case1_bounds case1_forest #[] case1_links case1_chart
def case1_node := nodeAt 337920 264192 case1_stock 3 2 case1_bounds case1_forest #[] case1_links case1_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case1_roots : treeBlock 0 8 case1_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case1_nodes : treeBlock 0 2 case1_node = true := by decide +kernel
theorem case1_lower : Lower 337920 case1_stock 264192 4 :=
  checkedBound (bounds := case1_bounds) (count := 2) (fuel := 3) (forest := case1_forest) (moves := #[]) (links := case1_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case1_chart) (by decide +kernel) (by decide +kernel) case1_roots case1_nodes
def case2_stock : List Nat := [10, 10240, 67586, 270344]
def case2_fact : Nat × List Nat × Nat × Nat := (337930, case2_stock, 5, 264194)
def case2_bounds : BoundsList := [case1_fact]
def case2_forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def case2_links : LinksFn := fun _ _ => none
def case2_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 18, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case2_root := rootAt 337930 264194 case2_stock 4 0 case2_bounds case2_forest #[] case2_links case2_chart
def case2_node := nodeAt 337930 264194 case2_stock 4 0 case2_bounds case2_forest #[] case2_links case2_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case2_roots : treeBlock 0 16 case2_root = true := by decide +kernel
theorem case2_nodes : treeBlock 0 0 case2_node = true := rfl
theorem case2_lower : Lower 337930 case2_stock 264194 5 :=
  checkedBound (bounds := case2_bounds) (count := 0) (fuel := 4) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case1_lower) (by intro i v hv; simp at hv) (chart := case2_chart) (by decide +kernel) (by decide +kernel) case2_roots case2_nodes
def case3_stock : List Nat := [9, 32769, 262152]
def case3_fact : Nat × List Nat × Nat × Nat := (294921, case3_stock, 4, 262145)
theorem case3_lower : Lower 294921 case3_stock 262145 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x4210842108421, 0x84210c82f08461, 0x1]) 5 i.val)) case1_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case4_stock : List Nat := [9, 9216, 33793, 270344]
def case4_fact : Nat × List Nat × Nat × Nat := (304137, case4_stock, 5, 262145)
def case4_bounds : BoundsList := [case3_fact]
def case4_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 13, 15, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case4_root := rootAt 304137 262145 case4_stock 4 0 case4_bounds case2_forest #[] case2_links case4_chart
def case4_node := nodeAt 304137 262145 case4_stock 4 0 case4_bounds case2_forest #[] case2_links case4_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case4_roots : treeBlock 0 16 case4_root = true := by decide +kernel
theorem case4_nodes : treeBlock 0 0 case4_node = true := rfl
theorem case4_lower : Lower 304137 case4_stock 262145 5 :=
  checkedBound (bounds := case4_bounds) (count := 0) (fuel := 4) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case3_lower) (by intro i v hv; simp at hv) (chart := case4_chart) (by decide +kernel) (by decide +kernel) case4_roots case4_nodes
def case5_stock : List Nat := [10, 65538, 262152]
def case5_fact : Nat × List Nat × Nat × Nat := (327690, case5_stock, 4, 262146)
theorem case5_lower : Lower 327690 case5_stock 262146 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x80000000000000, 0x481000060]) 5 i.val)) case1_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case6_stock : List Nat := [11, 11264, 33793, 67586, 270344]
def case6_fact : Nat × List Nat × Nat × Nat := (371723, case6_stock, 7, 264195)
def case6_bounds : BoundsList := [case2_fact, case4_fact, case3_fact, case5_fact, case1_fact]
def case6_forest : ForestFn := fun i => decodeNode 4 14 (packDigits [0x406c0170c7040f0, 0xf007501c6045008, 0xc7241]) i
def case6_links : LinksFn := dagLookupLinks (packDigits [0x9910602b50a1084, 0x1628c]) (packDigits [0x403e306c40b800f, 0x383a5044804071c, 0x9c70c08181c]) 7 3 10 4 1 4
def case6_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 13, 15, 16, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case6_root := rootAt 371723 264195 case6_stock 6 10 case6_bounds case6_forest #[] case6_links case6_chart
def case6_node := nodeAt 371723 264195 case6_stock 6 10 case6_bounds case6_forest #[] case6_links case6_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case6_roots : treeBlock 0 32 case6_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case6_nodes : treeBlock 0 10 case6_node = true := by decide +kernel
theorem case6_lower : Lower 371723 case6_stock 264195 7 :=
  checkedBound (bounds := case6_bounds) (count := 10) (fuel := 6) (forest := case6_forest) (moves := #[]) (links := case6_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case1_lower) case5_lower) case3_lower) case4_lower) case2_lower) (by intro i v hv; simp at hv) (chart := case6_chart) (by decide +kernel) (by decide +kernel) case6_roots case6_nodes
def case7_stock : List Nat := [11, 352, 32801, 65602, 262408]
def case7_fact : Nat × List Nat × Nat × Nat := (360811, case7_stock, 7, 262179)
theorem case7_lower : Lower 360811 case7_stock 262179 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298421084218801, 0x108421484f80902, 0x2]) 5 i.val)) case6_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case8_stock : List Nat := [320, 10240, 67648, 270592]
def case8_fact : Nat × List Nat × Nat × Nat := (338240, case8_stock, 5, 264192)
theorem case8_lower : Lower 338240 case8_stock 264192 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x1800000006800b, 0x480080100]) 5 i.val)) case4_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case9_stock : List Nat := [288, 9216, 33824, 270592]
def case9_fact : Nat × List Nat × Nat × Nat := (304416, case9_stock, 5, 262176)
theorem case9_lower : Lower 304416 case9_stock 262176 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x28000000040005, 0x4800781a0]) 5 i.val)) case4_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case10_stock : List Nat := [352, 11264, 33824, 67648, 270592]
def case10_fact : Nat × List Nat × Nat × Nat := (372064, case10_stock, 6, 264224)
def case10_bounds : BoundsList := [case8_fact, case9_fact]
def case10_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 11, 18, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 8, 10, 13, 15, 16, 6, 6, 6, 6, 6, 6], rfl⟩
def case10_root := rootAt 372064 264224 case10_stock 5 0 case10_bounds case2_forest #[] case2_links case10_chart
def case10_node := nodeAt 372064 264224 case10_stock 5 0 case10_bounds case2_forest #[] case2_links case10_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case10_roots : treeBlock 0 32 case10_root = true := by decide +kernel
theorem case10_nodes : treeBlock 0 0 case10_node = true := rfl
theorem case10_lower : Lower 372064 case10_stock 264224 6 :=
  checkedBound (bounds := case10_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case9_lower) case8_lower) (by intro i v hv; simp at hv) (chart := case10_chart) (by decide +kernel) (by decide +kernel) case10_roots case10_nodes
def case11_stock : List Nat := [10, 320, 10240, 67650, 270600]
def case11_fact : Nat × List Nat × Nat × Nat := (338250, case11_stock, 6, 264194)
def case11_bounds : BoundsList := [case8_fact]
def case11_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 18, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 6, 8, 13, 16, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case11_root := rootAt 338250 264194 case11_stock 5 0 case11_bounds case2_forest #[] case2_links case11_chart
def case11_node := nodeAt 338250 264194 case11_stock 5 0 case11_bounds case2_forest #[] case2_links case11_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case11_roots : treeBlock 0 32 case11_root = true := by decide +kernel
theorem case11_nodes : treeBlock 0 0 case11_node = true := rfl
theorem case11_lower : Lower 338250 case11_stock 264194 6 :=
  checkedBound (bounds := case11_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case8_lower) (by intro i v hv; simp at hv) (chart := case11_chart) (by decide +kernel) (by decide +kernel) case11_roots case11_nodes
def case12_stock : List Nat := [9, 288, 9216, 33825, 270600]
def case12_fact : Nat × List Nat × Nat × Nat := (304425, case12_stock, 6, 262177)
theorem case12_lower : Lower 304425 case12_stock 262177 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2842d0a82118401, 0x84210c82f08501, 0x1]) 5 i.val)) case11_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case13_stock : List Nat := [9, 288, 32801, 262408]
def case13_fact : Nat × List Nat × Nat × Nat := (295209, case13_stock, 5, 262177)
theorem case13_lower : Lower 295209 case13_stock 262177 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x284210842118401, 0x84210c82f08501, 0x1]) 5 i.val)) case2_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case14_stock : List Nat := [10, 320, 65602, 262408]
def case14_fact : Nat × List Nat × Nat × Nat := (328010, case14_stock, 5, 262146)
theorem case14_lower : Lower 328010 case14_stock 262146 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x18000000018001, 0x480080100]) 5 i.val)) case4_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case15_stock : List Nat := [11, 352, 11264, 33825, 67650, 270600]
def case15_fact : Nat × List Nat × Nat × Nat := (372075, case15_stock, 9, 264227)
def case15_bounds : BoundsList := [case6_fact, case7_fact, case10_fact, case11_fact, case12_fact, case13_fact, case4_fact, case9_fact, case14_fact, case2_fact, case8_fact]
def case15_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 1 then [0x28020080101f00, 0x314040080401003, 0x3140831c0262003, 0x80b01c0a01101, 0x31c0e3140a3140b, 8463364063960330, 0x31e1401d0162011, 0x3141602a1633414, 0x334016201492c16, 5098649121991451, 0x3291d31d1d01c1e, 0x32a230132231c1b, 0x31f223142531422, 0x32a2931e1b62022, 0x92c1b62b1b6201b, 0x31d2f31c2e33601, 0x6292e3283131e2e, 0x6203401f3462801, 0x62a0192c3462b34, 0x9350192c0163639, 0xc38019370193601, 4855445562863360, 0x314430084301c42, 4862042638919746, 0x31d423144203642, 0x31e4c0364c01d40, 0x3650029406204c, 0x6365362a4003740, 0x937409364092c40, 0x85903700c3940, 0x85c01c5b01159, 0x3145b0365b3145c] else [0x286201d5931d5b, 0x36623146301263, 0x29596206231e62, 0x32a590375903669, 0xc3959937596366c, 0x28710087003f00, 4908433699508338, 4634452372233333, 0x287a0287531c76, 0x3347531c7c04075, 8286342804085886, 0x408131c8203481, 0x31c863348102884, 0x34890297062881, 0x6288c0357033489, 0x31c8f3348e04170, 0x31c92334706288e, 0x31e926209331493, 0x31c983367092c92, 0x62a706209a62870]) 32 3 20) i; (w &&& 255, w >>> 8)
def case15_links : LinksFn := edgeLookup 95 323 1758946 474975 8 (digitFields (fun _ => [150996224, 282578834950147, 844476553632000, 282587424097031, 0xd0107050f1d01, 8456459910906675, 6495915284171522, 2250713989632, 6757605980701954, 0x761a0006150713, 0x8060000020644, 7603191696392705, 0x882b1023060006, 1292437249]) 32 7 8) (digitFields (fun j => if Nat.blt j 1 then [0x46001721001100, 0x58120473742e1f, 0x79156a000f898d, 0x8b488f00507800, 0x993e944d693281, 9702302652377984, 24430066342447, 8163145413004318, 0x43234402459496, 0x331e7b76000086, 0x600600340e9695, 0x4d1c85045d9941, 0x82377b3f6d7e91, 0x77083c2800182f, 5067204890164855, 0x3e293019883a83, 0x3f685a3b657c66, 0x6a202b2d0b463d, 0x7d516e07485273, 0x828703017f0532, 0x86285b6e798f63, 0x857c6b83552717, 0x931b878a26726f, 0x9a73774c655777, 0x470f062b030d63, 0x7d7d887836548e, 0x7f880049332400, 0x649578713b0010, 0x2a408355320c16, 0x537b54833a185c, 8820657928233310, 0x5f3590000d0031] else [0x800b3d001f7470, 0x679b5944788404, 9616642722964836, 0x7991006c335145, 0x8b384f0038870a, 0x8a545d00750884, 9329936139419757, 0x929c00054b79, 0x4a399072322309, 5643071954026544, 0x4220293a4e7a26, 0x787f005c7e0500, 0x3c470700850062, 0x7a901321062c8d, 36]) 32 7 8)
def case15_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 11, 18, 0, 0, 0, 0, 0, 0, 0, 3, 6, 8, 10, 13, 15, 16, 3, 3, 3, 3, 3], rfl⟩
def case15_root := rootAt 372075 264227 case15_stock 8 156 case15_bounds case15_forest #[] case15_links case15_chart
def case15_node := nodeAt 372075 264227 case15_stock 8 156 case15_bounds case15_forest #[] case15_links case15_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case15_roots : treeBlock 0 64 case15_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case15_nodes_0 : treeBlock 0 78 case15_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case15_nodes_78 : treeBlock 78 78 case15_node = true := by decide +kernel
theorem case15_nodes : treeBlock 0 156 case15_node = true := (@treeBlock_merge 0 78 78 _ case15_nodes_0 case15_nodes_78)
theorem case15_lower : Lower 372075 case15_stock 264227 9 :=
  checkedBound (bounds := case15_bounds) (count := 156) (fuel := 8) (forest := case15_forest) (moves := #[]) (links := case15_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case8_lower) case2_lower) case14_lower) case9_lower) case4_lower) case13_lower) case12_lower) case11_lower) case10_lower) case7_lower) case6_lower) (by intro i v hv; simp at hv) (chart := case15_chart) (by decide +kernel) (by decide +kernel) case15_roots case15_nodes
def case16_stock : List Nat := [11, 352, 11264, 1082401, 2164802, 8659208, 11534336]
def case16_fact : Nat × List Nat × Nat × Nat := (11906411, case16_stock, 10, 11798563)
def case16_bounds : BoundsList := [case15_fact]
def case16_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 11, 18, 20, 21, 23, 0, 0, 0, 0, 3, 6, 8, 10, 13, 15, 16, 3, 3, 3, 3, 3], rfl⟩
def case16_root := rootAt 11906411 11798563 case16_stock 9 0 case16_bounds case2_forest #[] case2_links case16_chart
def case16_node := nodeAt 11906411 11798563 case16_stock 9 0 case16_bounds case2_forest #[] case2_links case16_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case16_roots : treeBlock 0 128 case16_root = true := by decide +kernel
theorem case16_nodes : treeBlock 0 0 case16_node = true := rfl
theorem case16_lower : Lower 11906411 case16_stock 11798563 10 :=
  checkedBound (bounds := case16_bounds) (count := 0) (fuel := 9) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case15_lower) (by intro i v hv; simp at hv) (chart := case16_chart) (by decide +kernel) (by decide +kernel) case16_roots case16_nodes
def case17_stock : List Nat := [27648, 1082368, 2164736, 8658944, 28311552]
def case17_fact : Nat × List Nat × Nat × Nat := (29223936, case17_stock, 7, 11798528)
def case17_forest : ForestFn := fun i => decodeNode 3 9 (packDigits [0x2512ec40e8892f8, 0xd4d]) i
def case17_links : LinksFn := dagLookupLinks 0x41810203970c4681 (packDigits [0x7d5a9544d01241f, 0x88474b4]) 7 3 6 3 1 4
def case17_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 18, 20, 21, 23, 11, 11, 11, 11, 11, 11, 11, 10, 13, 14, 15, 16, 19, 24, 10, 10, 10, 10, 10], rfl⟩
def case17_root := rootAt 29223936 11798528 case17_stock 6 8 case1_bounds case17_forest #[] case17_links case17_chart
def case17_node := nodeAt 29223936 11798528 case17_stock 6 8 case1_bounds case17_forest #[] case17_links case17_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case17_roots : treeBlock 0 32 case17_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case17_nodes : treeBlock 0 8 case17_node = true := by decide +kernel
theorem case17_lower : Lower 29223936 case17_stock 11798528 7 :=
  checkedBound (bounds := case1_bounds) (count := 8) (fuel := 6) (forest := case17_forest) (moves := #[]) (links := case17_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case17_chart) (by decide +kernel) (by decide +kernel) case17_roots case17_nodes
def case18_stock : List Nat := [864, 1081376, 2162752, 8651008, 28311552]
def case18_fact : Nat × List Nat × Nat × Nat := (29197152, case18_stock, 7, 11796512)
theorem case18_lower : Lower 29197152 case18_stock 11796512 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298000000000000, 0xb82959c80f82500, 0x18]) 5 i.val)) case17_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case19_stock : List Nat := [864, 27648, 33824, 67648, 270592]
def case19_fact : Nat × List Nat × Nat × Nat := (913248, case19_stock, 7, 264224)
def case19_forest : ForestFn := fun i => decodeNode 2 12 0xc710420a107c i
def case19_links : LinksFn := dagLookupLinks 0x11834c1 0x81c4083c7085001f 5 2 10 2 1 3
def case19_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 11, 18, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 8, 9, 10, 13, 14, 15, 16, 19, 6, 6, 6], rfl⟩
def case19_root := rootAt 913248 264224 case19_stock 6 4 case1_bounds case19_forest #[] case19_links case19_chart
def case19_node := nodeAt 913248 264224 case19_stock 6 4 case1_bounds case19_forest #[] case19_links case19_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case19_roots : treeBlock 0 32 case19_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case19_nodes : treeBlock 0 4 case19_node = true := by decide +kernel
theorem case19_lower : Lower 913248 case19_stock 264224 7 :=
  checkedBound (bounds := case1_bounds) (count := 4) (fuel := 6) (forest := case19_forest) (moves := #[]) (links := case19_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case19_chart) (by decide +kernel) (by decide +kernel) case19_roots case19_nodes
def case20_stock : List Nat := [288, 32800, 262400]
def case20_fact : Nat × List Nat × Nat × Nat := (295200, case20_stock, 4, 262176)
theorem case20_lower : Lower 295200 case20_stock 262176 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x280000000000000, 0x480f00100]) 5 i.val)) case1_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case21_stock : List Nat := [288, 1081376, 8651008, 9437184]
def case21_fact : Nat × List Nat × Nat × Nat := (9732384, case21_stock, 5, 9699360)
def case21_bounds : BoundsList := [case20_fact]
def case21_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 18, 20, 23, 5, 5, 5, 5, 5, 5, 5, 5, 8, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def case21_root := rootAt 9732384 9699360 case21_stock 4 0 case21_bounds case2_forest #[] case2_links case21_chart
def case21_node := nodeAt 9732384 9699360 case21_stock 4 0 case21_bounds case2_forest #[] case2_links case21_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case21_roots : treeBlock 0 16 case21_root = true := by decide +kernel
theorem case21_nodes : treeBlock 0 0 case21_node = true := rfl
theorem case21_lower : Lower 9732384 case21_stock 9699360 5 :=
  checkedBound (bounds := case21_bounds) (count := 0) (fuel := 4) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case20_lower) (by intro i v hv; simp at hv) (chart := case21_chart) (by decide +kernel) (by decide +kernel) case21_roots case21_nodes
def case22_stock : List Nat := [288, 9216, 1082400, 8659200, 9437184]
def case22_fact : Nat × List Nat × Nat × Nat := (9741600, case22_stock, 6, 9699360)
def case22_bounds : BoundsList := [case21_fact]
def case22_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 18, 20, 23, 5, 5, 5, 5, 5, 5, 5, 5, 8, 10, 13, 15, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def case22_root := rootAt 9741600 9699360 case22_stock 5 0 case22_bounds case2_forest #[] case2_links case22_chart
def case22_node := nodeAt 9741600 9699360 case22_stock 5 0 case22_bounds case2_forest #[] case2_links case22_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case22_roots : treeBlock 0 32 case22_root = true := by decide +kernel
theorem case22_nodes : treeBlock 0 0 case22_node = true := rfl
theorem case22_lower : Lower 9741600 case22_stock 9699360 6 :=
  checkedBound (bounds := case22_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case21_lower) (by intro i v hv; simp at hv) (chart := case22_chart) (by decide +kernel) (by decide +kernel) case22_roots case22_nodes
def case23_stock : List Nat := [320, 10240, 2164800, 8659200, 10485760]
def case23_fact : Nat × List Nat × Nat × Nat := (10824000, case23_stock, 6, 10749952)
theorem case23_lower : Lower 10824000 case23_stock 10749952 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x180d0016000000, 0xb80150480080100]) 5 i.val)) case22_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case24_stock : List Nat := [864, 27648, 1082400, 2164800, 8659200, 28311552]
def case24_fact : Nat × List Nat × Nat × Nat := (29224800, case24_stock, 9, 11798560)
def case24_bounds : BoundsList := [case17_fact, case18_fact, case19_fact, case22_fact, case23_fact]
def case24_forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0x81808080a0207e0, 0xb100cc506026300, 0x8c50402426291, 0x80a8326a292c131, 0x820629031c08083, 0x263c19358496418, 0x58162a0b1485880, 0x620870e032]) i
def case24_links : LinksFn := dagLookupLinks (packDigits [0x58160454b606801, 0x585605816058160, 0x805a66819160571, 0x942418c62184610, 0xa0a6294650]) (packDigits [0x70d02a040a0003f, 0x62955881431e3cc, 0x670e1892c5d8a96, 0x50801208041ac41, 0x9352e4b0a62024c, 0x14c5040130c020c, 0x4050101d8a46620, 0x1c380407010180, 0x458810314380782, 0x7030104e4d5292c, 0x1c200a0701c180, 0x48c70b02844c709, 0x4cc70c028]) 10 4 12 5 1 5
def case24_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 11, 18, 20, 21, 23, 5, 5, 5, 5, 5, 5, 6, 8, 9, 10, 13, 14, 15, 16, 19, 24, 6, 6], rfl⟩
def case24_root := rootAt 29224800 11798560 case24_stock 8 27 case24_bounds case24_forest #[] case24_links case24_chart
def case24_node := nodeAt 29224800 11798560 case24_stock 8 27 case24_bounds case24_forest #[] case24_links case24_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case24_roots : treeBlock 0 64 case24_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case24_nodes : treeBlock 0 27 case24_node = true := by decide +kernel
theorem case24_lower : Lower 29224800 case24_stock 11798560 9 :=
  checkedBound (bounds := case24_bounds) (count := 27) (fuel := 8) (forest := case24_forest) (moves := #[]) (links := case24_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case23_lower) case22_lower) case19_lower) case18_lower) case17_lower) (by intro i v hv; simp at hv) (chart := case24_chart) (by decide +kernel) (by decide +kernel) case24_roots case24_nodes
def case25_stock : List Nat := [27, 27648, 33793, 67586, 270344]
def case25_fact : Nat × List Nat × Nat × Nat := (912411, case25_stock, 7, 264195)
theorem case25_lower : Lower 912411 case25_stock 264195 7 :=
  inheritedLower (cut := 371723) (by decide +kernel) (by decide +kernel) (by decide +kernel) case6_lower
def case26_stock : List Nat := [9, 9216, 1082369, 8658952, 9437184]
def case26_fact : Nat × List Nat × Nat × Nat := (9741321, case26_stock, 6, 9699329)
theorem case26_lower : Lower 9741321 case26_stock 9699329 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa8230840108421, 0xb84340c821785a1, 0x1]) 5 i.val)) case22_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case27_stock : List Nat := [10240, 2164736, 8658944, 10485760]
def case27_fact : Nat × List Nat × Nat × Nat := (10823680, case27_stock, 5, 10749952)
theorem case27_lower : Lower 10823680 case27_stock 10749952 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xd0016000000, 0xb80150480080000]) 5 i.val)) case21_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case28_stock : List Nat := [10, 10240, 2164738, 8658952, 10485760]
def case28_fact : Nat × List Nat × Nat × Nat := (10823690, case28_stock, 6, 10749954)
def case28_bounds : BoundsList := [case27_fact]
def case28_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 18, 21, 23, 1, 1, 1, 1, 1, 1, 1, 3, 13, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case28_root := rootAt 10823690 10749954 case28_stock 5 0 case28_bounds case2_forest #[] case2_links case28_chart
def case28_node := nodeAt 10823690 10749954 case28_stock 5 0 case28_bounds case2_forest #[] case2_links case28_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case28_roots : treeBlock 0 32 case28_root = true := by decide +kernel
theorem case28_nodes : treeBlock 0 0 case28_node = true := rfl
theorem case28_lower : Lower 10823690 case28_stock 10749954 6 :=
  checkedBound (bounds := case28_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case27_lower) (by intro i v hv; simp at hv) (chart := case28_chart) (by decide +kernel) (by decide +kernel) case28_roots case28_nodes
def case29_stock : List Nat := [27, 27648, 1082369, 2164738, 8658952, 28311552]
def case29_fact : Nat × List Nat × Nat × Nat := (29223963, case29_stock, 9, 11798531)
def case29_bounds : BoundsList := [case17_fact, case25_fact, case26_fact, case28_fact]
def case29_forest : ForestFn := fun i => decodeNode 4 16 (packDigits [0x4020342012103f0, 0xc13141341233520, 0x892c86208314831, 0x31e1334d31d1935, 0x291620134113351, 0x11c38192c162a16, 0xc4]) i
def case29_links : LinksFn := dagLookupLinks (packDigits [0x824120903903a01, 0x360b0582c124904, 0xd06832372b85c2c, 0xe0ec743a0]) (packDigits [0x70631404048003f, 0x33538c78c31d1cc, 0x498a5162040d04f, 0x55c38524b1362a, 0x3350c10020345b1, 0x25880831414d044, 0x40d3342e4d4a92c, 0x31c0c040d31c080, 0xb31c28c709]) 9 4 12 5 1 5
def case29_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 11, 18, 20, 21, 23, 0, 0, 0, 0, 0, 3, 4, 10, 13, 14, 15, 16, 19, 24, 3, 3, 3], rfl⟩
def case29_root := rootAt 29223963 11798531 case29_stock 8 23 case29_bounds case29_forest #[] case29_links case29_chart
def case29_node := nodeAt 29223963 11798531 case29_stock 8 23 case29_bounds case29_forest #[] case29_links case29_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case29_roots : treeBlock 0 64 case29_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case29_nodes : treeBlock 0 23 case29_node = true := by decide +kernel
theorem case29_lower : Lower 29223963 case29_stock 11798531 9 :=
  checkedBound (bounds := case29_bounds) (count := 23) (fuel := 8) (forest := case29_forest) (moves := #[]) (links := case29_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case28_lower) case26_lower) case25_lower) case17_lower) (by intro i v hv; simp at hv) (chart := case29_chart) (by decide +kernel) (by decide +kernel) case29_roots case29_nodes
def case30_stock : List Nat := [27, 864, 1081377, 2162754, 8651016, 28311552]
def case30_fact : Nat × List Nat × Nat × Nat := (29197179, case30_stock, 9, 11796515)
theorem case30_lower : Lower 29197179 case30_stock 11796515 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298421084418801, 0xb8a959c84f82502, 0x18]) 5 i.val)) case29_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case31_stock : List Nat := [27, 864, 27648, 33825, 67650, 270600]
def case31_fact : Nat × List Nat × Nat × Nat := (913275, case31_stock, 9, 264227)
theorem case31_lower : Lower 913275 case31_stock 264227 9 :=
  inheritedLower (cut := 372075) (by decide +kernel) (by decide +kernel) (by decide +kernel) case15_lower
def case32_stock : List Nat := [11, 352, 1081377, 2162754, 8651016, 11534336]
def case32_fact : Nat × List Nat × Nat × Nat := (11895147, case32_stock, 8, 11796515)
def case32_bounds : BoundsList := [case7_fact]
def case32_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 18, 20, 21, 23, 0, 0, 0, 0, 0, 3, 6, 8, 15, 16, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case32_root := rootAt 11895147 11796515 case32_stock 7 0 case32_bounds case2_forest #[] case2_links case32_chart
def case32_node := nodeAt 11895147 11796515 case32_stock 7 0 case32_bounds case2_forest #[] case2_links case32_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case32_roots : treeBlock 0 64 case32_root = true := by decide +kernel
theorem case32_nodes : treeBlock 0 0 case32_node = true := rfl
theorem case32_lower : Lower 11895147 case32_stock 11796515 8 :=
  checkedBound (bounds := case32_bounds) (count := 0) (fuel := 7) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case7_lower) (by intro i v hv; simp at hv) (chart := case32_chart) (by decide +kernel) (by decide +kernel) case32_roots case32_nodes
def case33_stock : List Nat := [11, 11264, 1082369, 2164738, 8658952, 11534336]
def case33_fact : Nat × List Nat × Nat × Nat := (11906059, case33_stock, 8, 11798531)
theorem case33_lower : Lower 11906059 case33_stock 11798531 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x1084d1296218801, 0xb8a951484f80842, 0x2]) 5 i.val)) case32_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case34_stock : List Nat := [27, 864, 27648, 1082401, 2164802, 8659208, 28311552]
def case34_fact : Nat × List Nat × Nat × Nat := (29224827, case34_stock, 11, 11798563)
def case34_bounds : BoundsList := [case16_fact, case24_fact, case29_fact, case30_fact, case31_fact, case32_fact, case33_fact]
def case34_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 2 then if Nat.blt j 1 then [440236277504, 423060773890, 427894707204, 853096669188, 433810773251, 8613206787, 440257420300, 427380916235, 428966553611, 841853643011, 841820089091, 853134417942, 846161387779, 847725865219, 1261116664835, 1265411637278, 428427982880, 434936943650, 440305857572, 841893483558, 441379403042, 853159583778, 1265476643874, 1684236154914, 841916751874, 1260676065585, 842355261745, 847723770934, 853092679736, 853629545530, 859121786940, 1271436749884] else [1271973820480, 1690210547458, 1260718205954, 1261114573125, 1265409537096, 1679337010946, 1690231912706, 2098258002178, 427519325697, 433965962322, 440412609874, 841985766738, 842000643154, 853797123410, 1265577307218, 1684336818258, 433995325009, 1271513956449, 846815699025, 847352578150, 859700609128, 852775813713, 1260743576683, 1260806291537, 1272554537297, 1684334721105, 2103094232145, 842063554561, 846897487992, 859251812984, 1272099449976, 852817748343] else if Nat.blt j 3 then [859264396151, 1260848035191, 1260822869879, 1272128810118, 1265155779959, 1266191775095, 1271604522124, 1272141592718, 1690374322039, 1680119445623, 1684414418068, 847185396886, 853407047832, 853943926938, 859312832668, 859849498782, 1265205920408, 1272166558872, 1684483618968, 1690420658840, 2103243130008, 1260932115457, 1690965915819, 1265235471617, 1265407443119, 1272221089970, 1690449822386, 1265944710578, 1271696796856, 1272770544056, 2103310044348, 1278153930497] else [1271850093759, 1265277420033, 1266351158723, 1679741766854, 2098513857731, 1272923835843, 2109257564364, 1679767123969, 1679871987151, 1684166951122, 1679779709441, 2098543217877, 1685240696277, 2098094627034, 2109293413633, 2517319503105]) 32 2 21) i; (w &&& 255, w >>> 8)
def case34_links : LinksFn := edgeLookup 152 519 864718 595876 8 (digitFields (fun _ => [0x6000040228181, 0x960c0ac22540a2, 0xa3412b185c180, 71945699344, 0x62180802024415, 274878251010, 0x58044000200200, 611607910549520, 0x50c31c062c000, 0x478002202c020, 35493609898647, 4571520828810, 5213285072899, 0x4a019664e4102, 0x4c2e52e0414fd2, 5678018708702208, 51952750758471, 7349137062352640, 7406587367014550]) 32 8 7) (digitFields (fun j => if Nat.blt j 1 then [0x5054aa00d644b6, 0x92c40a168f0407, 0x2adbde21477d00, 0xa908000f8e621e, 0x693c11106ba705, 8800133119057370, 921926701154383, 0xc04c003f6aba32, 0x584114264abd90, 45782258953218, 43749655410458, 0x9b593094674044, 0x4e4019c29c912a, 0x433f5b8fd19200, 0x4d8e00238ac712, 0x7f00b0183c009d, 0xa4cb6504711e41, 0x311d1fce8b1b00, 0x37c34000529b72, 0x5acd2f88000037, 0xb60084005bb951, 0x81c7a52220bf97, 0x93001162001363, 0x42af0724101879, 0x3164c767be58d0, 0xb565cc7295b30a, 28911784597168, 281477346463286, 0xa1c896f2e662b, 0x248c9e6d22d4bd, 0x5b003eced12b, 0x737a39c8742825] else if Nat.blt j 2 then [9488060464038036, 9463959822511784, 0x8600ad2c5a4d95, 0x5525c5693e7d00, 0x57c61dcd9b80c, 0x7c900eb3705278, 0xa06f75c52f60, 0x2e3b33bb46358d, 0x25007bcb59b7d5, 0x6c095db9580035, 0x775d08d28d303, 9932258799006287, 0x5090df9a5c7026, 0xb11ddd9d5f8b42, 0x49000034bb6e5e, 0xae965dd31f26d8, 0x8780b217826d0d, 0xac4153088769b1, 0x7671a2006800c4, 6010019322023050, 0x549cb4006cb400, 9212275360143713, 0x7e00551e0656, 0x573b9a3e183d5f, 0xc6a18aa94e9f1d, 0x647e3485156c4e, 0x3430a727878f7b, 0x938044c64576, 0x2f790dbcd93d20, 0x29623a2d001a2a, 0x5968e097090b98, 0xd217ad9554c9d7] else [0x9238cf4753d800, 0x375c6e562dbea5, 0xca000017605c82, 0xd7640000631b99, 0x7a0686a03327c1, 0xcdde133600a230, 0x5fa616c160d629, 0xb63a6da8bd9ec0, 0x67665e009ba21c, 0x9928b708a11fbc, 35]) 32 7 8)
def case34_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 11, 18, 20, 21, 23, 0, 0, 0, 0, 3, 4, 6, 8, 9, 10, 13, 14, 15, 16, 19, 24], rfl⟩
def case34_root := rootAt 29224827 11798563 case34_stock 10 224 case34_bounds case34_forest #[] case34_links case34_chart
def case34_node := nodeAt 29224827 11798563 case34_stock 10 224 case34_bounds case34_forest #[] case34_links case34_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case34_roots : treeBlock 0 128 case34_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case34_nodes_0 : treeBlock 0 112 case34_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case34_nodes_112 : treeBlock 112 112 case34_node = true := by decide +kernel
theorem case34_nodes : treeBlock 0 224 case34_node = true := (@treeBlock_merge 0 112 112 _ case34_nodes_0 case34_nodes_112)
theorem case34_lower : Lower 29224827 case34_stock 11798563 11 :=
  checkedBound (bounds := case34_bounds) (count := 224) (fuel := 10) (forest := case34_forest) (moves := #[]) (links := case34_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case33_lower) case32_lower) case31_lower) case30_lower) case29_lower) case24_lower) case16_lower) (by intro i v hv; simp at hv) (chart := case34_chart) (by decide +kernel) (by decide +kernel) case34_roots case34_nodes
def case35_stock : List Nat := [26624, 851968, 2164736, 8658944]
def case35_fact : Nat × List Nat × Nat × Nat := (28141568, case35_stock, 5, 10749952)
def case35_forest : ForestFn := fun i => decodeNode 1 5 0x1e i
def case35_links : LinksFn := dagLookupLinks 0x9 0xf 2 1 4 1 1 2
def case35_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 18, 21, 23, 11, 11, 11, 11, 11, 11, 11, 11, 13, 14, 16, 19, 24, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def case35_root := rootAt 28141568 10749952 case35_stock 4 1 case1_bounds case35_forest #[] case35_links case35_chart
def case35_node := nodeAt 28141568 10749952 case35_stock 4 1 case1_bounds case35_forest #[] case35_links case35_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case35_roots : treeBlock 0 16 case35_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case35_nodes : treeBlock 0 1 case35_node = true := by decide +kernel
theorem case35_lower : Lower 28141568 case35_stock 10749952 5 :=
  checkedBound (bounds := case1_bounds) (count := 1) (fuel := 4) (forest := case35_forest) (moves := #[]) (links := case35_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case35_chart) (by decide +kernel) (by decide +kernel) case35_roots case35_nodes
def case36_stock : List Nat := [25600, 819200, 1082368, 8658944]
def case36_fact : Nat × List Nat × Nat × Nat := (27059200, case36_stock, 5, 9699328)
def case36_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 20, 23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 10, 13, 14, 15, 19, 24, 10, 10, 10, 10, 10, 10], rfl⟩
def case36_root := rootAt 27059200 9699328 case36_stock 4 1 case1_bounds case35_forest #[] case35_links case36_chart
def case36_node := nodeAt 27059200 9699328 case36_stock 4 1 case1_bounds case35_forest #[] case35_links case36_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case36_roots : treeBlock 0 16 case36_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case36_nodes : treeBlock 0 1 case36_node = true := by decide +kernel
theorem case36_lower : Lower 27059200 case36_stock 9699328 5 :=
  checkedBound (bounds := case1_bounds) (count := 1) (fuel := 4) (forest := case35_forest) (moves := #[]) (links := case35_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case36_chart) (by decide +kernel) (by decide +kernel) case36_roots case36_nodes
def case37_stock : List Nat := [19456, 622592, 1082368, 2164736]
def case37_fact : Nat × List Nat × Nat × Nat := (20564992, case37_stock, 5, 3147776)
theorem case37_lower : Lower 20564992 case37_stock 3147776 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3c000000000000, 0xa801472c0054e00, 0x18]) 5 i.val)) case36_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case38_stock : List Nat := [27648, 884736, 1082368, 2164736, 8658944]
def case38_fact : Nat × List Nat × Nat × Nat := (29223936, case38_stock, 7, 11798528)
def case38_bounds : BoundsList := [case35_fact, case36_fact, case37_fact]
def case38_forest : ForestFn := fun i => decodeNode 2 12 (packDigits [0xd507502202107c, 0xca5c75c51]) i
def case38_links : LinksFn := dagLookupLinks 0x48910604080e4701 (packDigits [0x440d4c1d102001f, 0x82021f296c7571, 0x8]) 7 3 10 3 1 4
def case38_root := rootAt 29223936 11798528 case38_stock 6 8 case38_bounds case38_forest #[] case38_links case17_chart
def case38_node := nodeAt 29223936 11798528 case38_stock 6 8 case38_bounds case38_forest #[] case38_links case17_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case38_roots : treeBlock 0 32 case38_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case38_nodes : treeBlock 0 8 case38_node = true := by decide +kernel
theorem case38_lower : Lower 29223936 case38_stock 11798528 7 :=
  checkedBound (bounds := case38_bounds) (count := 8) (fuel := 6) (forest := case38_forest) (moves := #[]) (links := case38_links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case37_lower) case36_lower) case35_lower) (by intro i v hv; simp at hv) (chart := case17_chart) (by decide +kernel) (by decide +kernel) case38_roots case38_nodes
def case39_stock : List Nat := [864, 884736, 1081376, 2162752, 8651008]
def case39_fact : Nat × List Nat × Nat × Nat := (29197152, case39_stock, 7, 11796512)
theorem case39_lower : Lower 29197152 case39_stock 11796512 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298000000000000, 0xb82959c80f82500, 0x18]) 5 i.val)) case38_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case40_stock : List Nat := [864, 27648, 1049632, 2099264, 8397056]
def case40_fact : Nat × List Nat × Nat × Nat := (28340064, case40_stock, 7, 11536416)
theorem case40_lower : Lower 28340064 case40_stock 11536416 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2a0000000000000, 0xa829772c0a6a4c0, 0x18]) 5 i.val)) case38_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case41_stock : List Nat := [832, 851968, 2162752, 8651008]
def case41_fact : Nat × List Nat × Nat × Nat := (28115776, case41_stock, 5, 10747904)
theorem case41_lower : Lower 28115776 case41_stock 10747904 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x18000000000000, 0xb80159c80082500, 0x18]) 5 i.val)) case36_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case42_stock : List Nat := [832, 26624, 2099264, 8397056]
def case42_fact : Nat × List Nat × Nat × Nat := (27290432, case42_stock, 5, 10487808)
theorem case42_lower : Lower 27290432 case42_stock 10487808 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x20000000000000, 0xa801772c006a4c0, 0x18]) 5 i.val)) case36_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case43_stock : List Nat := [832, 26624, 851968, 2164800, 8659200]
def case43_fact : Nat × List Nat × Nat × Nat := (28142400, case43_stock, 7, 10749952)
def case43_bounds : BoundsList := [case35_fact, case41_fact, case42_fact]
def case43_forest : ForestFn := fun i => decodeNode 3 15 (packDigits [0x92c2c6c4ca880f8, 0x669b0e0b1a4]) i
def case43_links : LinksFn := dagLookupLinks 0xe31c29a28301 (packDigits [0x92c2636132a001f, 0x633446345c383]) 6 3 12 3 1 4
def case43_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 18, 21, 23, 11, 11, 11, 11, 11, 11, 11, 11, 6, 8, 9, 13, 14, 16, 19, 24, 6, 6, 6, 6], rfl⟩
def case43_root := rootAt 28142400 10749952 case43_stock 6 7 case43_bounds case43_forest #[] case43_links case43_chart
def case43_node := nodeAt 28142400 10749952 case43_stock 6 7 case43_bounds case43_forest #[] case43_links case43_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case43_roots : treeBlock 0 32 case43_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case43_nodes : treeBlock 0 7 case43_node = true := by decide +kernel
theorem case43_lower : Lower 28142400 case43_stock 10749952 7 :=
  checkedBound (bounds := case43_bounds) (count := 7) (fuel := 6) (forest := case43_forest) (moves := #[]) (links := case43_links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case42_lower) case41_lower) case35_lower) (by intro i v hv; simp at hv) (chart := case43_chart) (by decide +kernel) (by decide +kernel) case43_roots case43_nodes
def case44_stock : List Nat := [800, 25600, 819200, 1082400, 8659200]
def case44_fact : Nat × List Nat × Nat × Nat := (27060000, case44_stock, 7, 9699360)
theorem case44_lower : Lower 27060000 case44_stock 9699360 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x281cd0280000000, 0xb82809c80f02500, 0x18]) 5 i.val)) case43_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case45_stock : List Nat := [608, 19456, 622592, 1082400, 2164800]
def case45_fact : Nat × List Nat × Nat × Nat := (20565600, case45_stock, 7, 3147808)
theorem case45_lower : Lower 20565600 case45_stock 3147808 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2827003c0000000, 0xa828072c0a024c0, 0x18]) 5 i.val)) case43_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case46_stock : List Nat := [864, 27648, 884736, 1082400, 2164800, 8659200]
def case46_fact : Nat × List Nat × Nat × Nat := (29224800, case46_stock, 9, 11798560)
def case46_bounds : BoundsList := [case38_fact, case39_fact, case40_fact, case43_fact, case44_fact, case45_fact]
def case46_forest : ForestFn := fun i => decodeNode 1 7 0x7e i
def case46_links : LinksFn := dagLookupLinks 0x9 0x3f 2 1 6 1 1 2
def case46_root := rootAt 29224800 11798560 case46_stock 8 1 case46_bounds case46_forest #[] case46_links case24_chart
def case46_node := nodeAt 29224800 11798560 case46_stock 8 1 case46_bounds case46_forest #[] case46_links case24_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case46_roots : treeBlock 0 64 case46_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case46_nodes : treeBlock 0 1 case46_node = true := by decide +kernel
theorem case46_lower : Lower 29224800 case46_stock 11798560 9 :=
  checkedBound (bounds := case46_bounds) (count := 1) (fuel := 8) (forest := case46_forest) (moves := #[]) (links := case46_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case45_lower) case44_lower) case43_lower) case40_lower) case39_lower) case38_lower) (by intro i v hv; simp at hv) (chart := case24_chart) (by decide +kernel) (by decide +kernel) case46_roots case46_nodes
def case47_stock : List Nat := [25, 25600, 819200, 1082369, 8658952]
def case47_fact : Nat × List Nat × Nat × Nat := (27059225, case47_stock, 7, 9699329)
theorem case47_lower : Lower 27059225 case47_stock 9699329 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5cd0a82108421, 0xb86819c82f09061, 0x18]) 5 i.val)) case43_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case48_stock : List Nat := [11264, 360448, 1082368, 2164736, 8658944]
def case48_fact : Nat × List Nat × Nat × Nat := (11906048, case48_stock, 5, 11798528)
def case48_forest : ForestFn := fun i => decodeNode 1 6 0x36 i
def case48_links : LinksFn := dagLookupLinks 0x9 0x1b 2 1 5 1 1 2
def case48_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 18, 20, 21, 23, 11, 11, 11, 11, 11, 11, 11, 10, 13, 15, 16, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def case48_root := rootAt 11906048 11798528 case48_stock 4 1 case1_bounds case48_forest #[] case48_links case48_chart
def case48_node := nodeAt 11906048 11798528 case48_stock 4 1 case1_bounds case48_forest #[] case48_links case48_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case48_roots : treeBlock 0 32 case48_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case48_nodes : treeBlock 0 1 case48_node = true := by decide +kernel
theorem case48_lower : Lower 11906048 case48_stock 11798528 5 :=
  checkedBound (bounds := case1_bounds) (count := 1) (fuel := 4) (forest := case48_forest) (moves := #[]) (links := case48_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case48_chart) (by decide +kernel) (by decide +kernel) case48_roots case48_nodes
def case49_stock : List Nat := [11, 11264, 360448, 1082369, 2164738, 8658952]
def case49_fact : Nat × List Nat × Nat × Nat := (11906059, case49_stock, 7, 11798531)
def case49_bounds : BoundsList := [case48_fact]
def case49_forest : ForestFn := fun i => decodeNode 4 15 (packDigits [0x65460a0817801f0, 0xc6cc0a181b86362, 0x692cd2814483f0, 0xc812cd399a4b34c]) i
def case49_links : LinksFn := dagLookupLinks (packDigits [0x42393831222004, 0x818079787154505, 0x8b88]) (packDigits [0x3f2837082f001f, 0x1c1b2a263610284, 0x448283e36302818, 0x53347e406b34583, 0x28501c73346334, 0x73286]) 8 3 11 4 1 4
def case49_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 11, 18, 20, 21, 23, 0, 0, 0, 0, 0, 3, 10, 13, 15, 16, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case49_root := rootAt 11906059 11798531 case49_stock 6 16 case49_bounds case49_forest #[] case49_links case49_chart
def case49_node := nodeAt 11906059 11798531 case49_stock 6 16 case49_bounds case49_forest #[] case49_links case49_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case49_roots : treeBlock 0 64 case49_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case49_nodes : treeBlock 0 16 case49_node = true := by decide +kernel
theorem case49_lower : Lower 11906059 case49_stock 11798531 7 :=
  checkedBound (bounds := case49_bounds) (count := 16) (fuel := 6) (forest := case49_forest) (moves := #[]) (links := case49_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case48_lower) (by intro i v hv; simp at hv) (chart := case49_chart) (by decide +kernel) (by decide +kernel) case49_roots case49_nodes
def case50_stock : List Nat := [26, 851968, 2162690, 8650760]
def case50_fact : Nat × List Nat × Nat × Nat := (28114970, case50_stock, 5, 10747906)
theorem case50_lower : Lower 28114970 case50_stock 10747906 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x80000000000000, 0xb82a09c81001060, 0x18]) 5 i.val)) case35_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case51_stock : List Nat := [27, 884736, 1081345, 2162690, 8650760]
def case51_fact : Nat × List Nat × Nat × Nat := (29196315, case51_stock, 6, 11796483)
def case51_bounds : BoundsList := [case50_fact]
def case51_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 18, 20, 21, 23, 0, 0, 0, 0, 0, 0, 3, 4, 15, 16, 19, 24, 3, 3, 3, 3, 3, 3], rfl⟩
def case51_root := rootAt 29196315 11796483 case51_stock 5 0 case51_bounds case2_forest #[] case2_links case51_chart
def case51_node := nodeAt 29196315 11796483 case51_stock 5 0 case51_bounds case2_forest #[] case2_links case51_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case51_roots : treeBlock 0 32 case51_root = true := by decide +kernel
theorem case51_nodes : treeBlock 0 0 case51_node = true := rfl
theorem case51_lower : Lower 29196315 case51_stock 11796483 6 :=
  checkedBound (bounds := case51_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case50_lower) (by intro i v hv; simp at hv) (chart := case51_chart) (by decide +kernel) (by decide +kernel) case51_roots case51_nodes
def case52_stock : List Nat := [25, 25600, 1049601, 8396808]
def case52_fact : Nat × List Nat × Nat × Nat := (26240025, case52_stock, 5, 9437185)
theorem case52_lower : Lower 26240025 case52_stock 9437185 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xb4210842108421, 0xa0437200211b941, 0x18]) 5 i.val)) case36_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case53_stock : List Nat := [27, 27648, 1049601, 2099202, 8396808]
def case53_fact : Nat × List Nat × Nat × Nat := (28339227, case53_stock, 6, 11536387)
def case53_bounds : BoundsList := [case52_fact]
def case53_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 11, 20, 21, 23, 0, 0, 0, 0, 0, 0, 3, 4, 10, 13, 14, 24, 3, 3, 3, 3, 3, 3], rfl⟩
def case53_root := rootAt 28339227 11536387 case53_stock 5 0 case53_bounds case2_forest #[] case2_links case53_chart
def case53_node := nodeAt 28339227 11536387 case53_stock 5 0 case53_bounds case2_forest #[] case2_links case53_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case53_roots : treeBlock 0 32 case53_root = true := by decide +kernel
theorem case53_nodes : treeBlock 0 0 case53_node = true := rfl
theorem case53_lower : Lower 28339227 case53_stock 11536387 6 :=
  checkedBound (bounds := case53_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case52_lower) (by intro i v hv; simp at hv) (chart := case53_chart) (by decide +kernel) (by decide +kernel) case53_roots case53_nodes
def case54_stock : List Nat := [26, 26624, 851968, 2164738, 8658952]
def case54_fact : Nat × List Nat × Nat × Nat := (28141594, case54_stock, 6, 10749954)
def case54_bounds : BoundsList := [case35_fact]
def case54_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 18, 21, 23, 1, 1, 1, 1, 1, 1, 1, 3, 4, 13, 14, 16, 19, 24, 3, 3, 3, 3, 3], rfl⟩
def case54_root := rootAt 28141594 10749954 case54_stock 5 0 case54_bounds case2_forest #[] case2_links case54_chart
def case54_node := nodeAt 28141594 10749954 case54_stock 5 0 case54_bounds case2_forest #[] case2_links case54_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case54_roots : treeBlock 0 32 case54_root = true := by decide +kernel
theorem case54_nodes : treeBlock 0 0 case54_node = true := rfl
theorem case54_lower : Lower 28141594 case54_stock 10749954 6 :=
  checkedBound (bounds := case54_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case35_lower) (by intro i v hv; simp at hv) (chart := case54_chart) (by decide +kernel) (by decide +kernel) case54_roots case54_nodes
def case55_stock : List Nat := [19, 19456, 622592, 1082369, 2164738]
def case55_fact : Nat × List Nat × Nat × Nat := (20565011, case55_stock, 5, 3147779)
theorem case55_lower : Lower 20565011 case55_stock 3147779 5 :=
  inheritedLower (cut := 20564992) (by decide +kernel) (by decide +kernel) (by decide +kernel) case37_lower
def case56_stock : List Nat := [27, 27648, 884736, 1082369, 2164738, 8658952]
def case56_fact : Nat × List Nat × Nat × Nat := (29223963, case56_stock, 9, 11798531)
def case56_bounds : BoundsList := [case38_fact, case47_fact, case49_fact, case51_fact, case53_fact, case54_fact, case55_fact, case37_fact, case52_fact, case50_fact, case35_fact]
def case56_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 1 then [985713382793088, 0x65014078101a83, 0x8408cd8382002, 0xc4008d04118a02, 0xc84098d4131482, 567624892129794, 0x65050c50981501, 82900756329076757, 0x65068d08999a93, 0x64c758d0999a1a, 0x1e884d9089e1c1d, 0x63a88c51118a01, 0x187088cd91194a2, 0x650a4c74081a27, 0x3cb0ca1598f01, 0x63e058a561942d, 0x668c8d31819a30, 82907682180373040, 0xc40dcd01b99481, 0x1e88dd909bb1ab7, 0xc40f8d0408203c, 0xc84f98d5f314be, 0x686041021fa23e, 0xc411d8800b2045, 0x18711e4f24b14c7, 0x55358a4081a4b, 0xc85358d26b1a4e, 0x1e89364d66c964d, 83340338571780180, 0xc85658d40e2056, 0x8173d12cc9659, 0xc5379882f32101] else [83412907931671262, 82613288119018078, 82929843435347046, 83345561776298857, 0x81bbd134ca169, 82925600893608065, 0x1e88071080ca181, 8309]) 32 3 19) i; (w &&& 127, w >>> 7)
def case56_links : LinksFn := edgeLookup 68 229 1305988 110095 7 (digitFields (fun _ => [5713131162666112, 567525435886983, 4538888699805985, 52914822103936, 0x381c000543e68b, 22474230120579, 5097370318536705, 0x42003bc28a0281, 245482880]) 32 8 7) (digitFields (fun _ => [0x326f4f1dec25be, 0x346050db1d90ba, 0x3175a2435275e0, 31210499409885, 0xcf2d73d536d583, 0x6d50e4c9f4170e, 0x689551b015320b, 0x67b8028c29ed51, 5376627161614601, 0xd472dc4e4b76e5, 0x90801997f2b81d, 0x3f98d942b9c05c, 0x4c1d18001611bb, 0x8a5dab5549800f, 0xa786d6844d8015, 0xbcdcc0600fc6af, 5018398851439361, 0xe9652429000288, 0x6601e8071be32d, 346845189218454, 0xa24001f3156fb1, 0xc47dd7339cb625, 348120529701390, 0x43008000002627, 0x675f45864f2abc, 0x925c011c0b2bb9, 0x2d3429ec706e2f, 0x3aa0232ac78012, 13353105080]) 32 8 7)
def case56_root := rootAt 29223963 11798531 case56_stock 8 118 case56_bounds case56_forest #[] case56_links case29_chart
def case56_node := nodeAt 29223963 11798531 case56_stock 8 118 case56_bounds case56_forest #[] case56_links case29_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case56_roots : treeBlock 0 64 case56_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case56_nodes : treeBlock 0 118 case56_node = true := by decide +kernel
theorem case56_lower : Lower 29223963 case56_stock 11798531 9 :=
  checkedBound (bounds := case56_bounds) (count := 118) (fuel := 8) (forest := case56_forest) (moves := #[]) (links := case56_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case35_lower) case50_lower) case52_lower) case37_lower) case55_lower) case54_lower) case53_lower) case51_lower) case49_lower) case47_lower) case38_lower) (by intro i v hv; simp at hv) (chart := case29_chart) (by decide +kernel) (by decide +kernel) case56_roots case56_nodes
def case57_stock : List Nat := [27, 864, 884736, 1081377, 2162754, 8651016]
def case57_fact : Nat × List Nat × Nat × Nat := (29197179, case57_stock, 9, 11796515)
theorem case57_lower : Lower 29197179 case57_stock 11796515 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298421084418801, 0xb8a959c84f82502, 0x18]) 5 i.val)) case56_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case58_stock : List Nat := [352, 11264, 1049632, 2099264, 8397056]
def case58_fact : Nat × List Nat × Nat × Nat := (11545952, case58_stock, 5, 11536416)
theorem case58_lower : Lower 11545952 case58_stock 11536416 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2a0000000000000, 0xa829702c0a680c0]) 5 i.val)) case48_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case59_stock : List Nat := [11, 352, 11264, 1049633, 2099266, 8397064]
def case59_fact : Nat × List Nat × Nat × Nat := (11545963, case59_stock, 7, 11536419)
def case59_bounds : BoundsList := [case58_fact]
def case59_forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0xa080f04048203e0, 0x99504c50206c102, 0xb058a42c4013350, 0x80bc1870192c0b1, 0xa9c054e01e78143, 0x663d4028981b80c, 0x51803f03154c0aa, 0x8328d994600d300, 0xc69]) i
def case59_links : LinksFn := dagLookupLinks (packDigits [0x20100804009804, 0x100804020100804, 0xaa542a150a0c120, 0x83c1a4d06834191, 0x3e3f0f0f]) (packDigits [0xfd2037340bc001f, 0x2a0807810125c0, 0x18ca85314100d83, 0xd89629218807335, 0x28330e0b92c298, 0x324d5132a400a8e, 0xa9502a4c0a0f01e, 0x2850c78b935598, 0x718d1a328640d18, 0x6cc71b328]) 9 4 12 5 1 5
def case59_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 11, 20, 21, 23, 0, 0, 0, 0, 0, 3, 6, 8, 10, 13, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case59_root := rootAt 11545963 11536419 case59_stock 6 29 case59_bounds case59_forest #[] case59_links case59_chart
def case59_node := nodeAt 11545963 11536419 case59_stock 6 29 case59_bounds case59_forest #[] case59_links case59_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case59_roots : treeBlock 0 64 case59_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case59_nodes : treeBlock 0 29 case59_node = true := by decide +kernel
theorem case59_lower : Lower 11545963 case59_stock 11536419 7 :=
  checkedBound (bounds := case59_bounds) (count := 29) (fuel := 6) (forest := case59_forest) (moves := #[]) (links := case59_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case58_lower) (by intro i v hv; simp at hv) (chart := case59_chart) (by decide +kernel) (by decide +kernel) case59_roots case59_nodes
def case60_stock : List Nat := [27, 864, 1048609, 2097218, 8388872]
def case60_fact : Nat × List Nat × Nat × Nat := (28312443, case60_stock, 6, 11534371)
theorem case60_lower : Lower 28312443 case60_stock 11534371 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298421084418801, 0xb8a951084212502, 0x18]) 5 i.val)) case53_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case61_stock : List Nat := [26, 832, 26624, 2099266, 8397064]
def case61_fact : Nat × List Nat × Nat × Nat := (27290458, case61_stock, 6, 10487810)
def case61_bounds : BoundsList := [case42_fact]
def case61_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 21, 23, 1, 1, 1, 1, 1, 1, 1, 1, 3, 4, 6, 8, 9, 13, 14, 24, 3, 3, 3, 3], rfl⟩
def case61_root := rootAt 27290458 10487810 case61_stock 5 0 case61_bounds case2_forest #[] case2_links case61_chart
def case61_node := nodeAt 27290458 10487810 case61_stock 5 0 case61_bounds case2_forest #[] case2_links case61_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case61_roots : treeBlock 0 32 case61_root = true := by decide +kernel
theorem case61_nodes : treeBlock 0 0 case61_node = true := rfl
theorem case61_lower : Lower 27290458 case61_stock 10487810 6 :=
  checkedBound (bounds := case61_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case42_lower) (by intro i v hv; simp at hv) (chart := case61_chart) (by decide +kernel) (by decide +kernel) case61_roots case61_nodes
def case62_stock : List Nat := [25, 800, 25600, 1049633, 8397064]
def case62_fact : Nat × List Nat × Nat × Nat := (26240825, case62_stock, 6, 9437217)
theorem case62_lower : Lower 26240825 case62_stock 9437217 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x285cd0a82418401, 0xb8681084210a501, 0x18]) 5 i.val)) case61_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case63_stock : List Nat := [608, 19456, 1049632, 2099264]
def case63_fact : Nat × List Nat × Nat × Nat := (19943008, case63_stock, 5, 3147808)
theorem case63_lower : Lower 19943008 case63_stock 3147808 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x280000000000000, 0xa828072c0a024c0, 0x18]) 5 i.val)) case35_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case64_stock : List Nat := [19, 608, 19456, 1049633, 2099266]
def case64_fact : Nat × List Nat × Nat × Nat := (19943027, case64_stock, 5, 3147811)
theorem case64_lower : Lower 19943027 case64_stock 3147811 5 :=
  inheritedLower (cut := 19943008) (by decide +kernel) (by decide +kernel) (by decide +kernel) case63_lower
def case65_stock : List Nat := [19, 608, 1057, 2114, 19456]
def case65_fact : Nat × List Nat × Nat × Nat := (20083, case65_stock, 5, 2083)
def case65_forest : ForestFn := fun i => decodeNode 1 6 0x3c i
def case65_links : LinksFn := dagLookupLinks 0x9 0x1e 2 1 5 1 1 2
def case65_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 9, 10, 14, 4, 4, 4, 4, 4, 4, 4], rfl⟩
def case65_root := rootAt 20083 2083 case65_stock 4 1 case1_bounds case65_forest #[] case65_links case65_chart
def case65_node := nodeAt 20083 2083 case65_stock 4 1 case1_bounds case65_forest #[] case65_links case65_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case65_roots : treeBlock 0 32 case65_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case65_nodes : treeBlock 0 1 case65_node = true := by decide +kernel
theorem case65_lower : Lower 20083 case65_stock 2083 5 :=
  checkedBound (bounds := case1_bounds) (count := 1) (fuel := 4) (forest := case65_forest) (moves := #[]) (links := case65_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case65_chart) (by decide +kernel) (by decide +kernel) case65_roots case65_nodes
def case66_stock : List Nat := [800, 25600, 1049632, 8397056]
def case66_fact : Nat × List Nat × Nat × Nat := (26240800, case66_stock, 5, 9437216)
theorem case66_lower : Lower 26240800 case66_stock 9437216 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x34000000000000, 0xa00174940043940, 0x18]) 5 i.val)) case36_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case67_stock : List Nat := [26, 832, 2097218, 8388872]
def case67_fact : Nat × List Nat × Nat × Nat := (27263834, case67_stock, 5, 10485762)
theorem case67_lower : Lower 27263834 case67_stock 10485762 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x20000000000000, 0xa8017204001a4c0, 0x18]) 5 i.val)) case36_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case68_stock : List Nat := [27, 864, 27648, 1049633, 2099266, 8397064]
def case68_fact : Nat × List Nat × Nat × Nat := (28340091, case68_stock, 9, 11536419)
def case68_bounds : BoundsList := [case40_fact, case59_fact, case53_fact, case60_fact, case61_fact, case62_fact, case64_fact, case65_fact, case63_fact, case52_fact, case66_fact, case67_fact, case42_fact]
def case68_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 1 then [7883503204056832, 0x3400501e0203503, 0x936080400202a02, 0x314029340a04202, 0x32a023400d31d02, 0x629026200234102, 0x9410292c0264102, 0xf4402c420294202, 4531089591770625, 0x401d011190351b, 0x35193401f01e19, 0x340193361904119, 0x634263421963624, 0x641196361962019, 0xc4119c381994219, 0x2a01f4419c4219, 0x353001c3000830, 0x634303363004130, 0x642309403763630, 0xc4130c383093630, 0x3601f4430c4230, 0x31d3f3143f01e3f, 0x6203f3413f3283f, 0x640476293f6283f, 0x9423f6423f6413f, 0x3144d31401f443f, 0x6204d3354d31d4d, 0x9364d6364d6354d, 0x3456c384dc3c54, 0x936593405831d01, 0x6365c3405b31e01, 0x3285f3405e31f01] else if Nat.blt j 2 then [0x64c5e6345e34c5e, 0x2a6532a0194c5e, 0x636653286733665, 0x9356592c6564265, 0xc4165c386594165, 0x4071f4465c4265, 0x34c733407332b01, 0x3407733501c4c73, 0x641776297762077, 0x942779417792c77, 0x4080f4477c4277, 0x629826208234101, 0xf4482c428292c82, 0xc40893430104087, 0xc3c8c6368b62001, 0x9368b9358b92c8b, 0x6290103491c388b, 0x942936409363693, 0xc4293c4193c3893, 0x636010409af4493, 0x6299c6209c0369c, 0x6429c6419c6369c, 0xc419cc389c9429c, 0x63701040a6f449c, 0x64101f4ca864ca8, 0xf44abc38ab942ab, 0x940b064301040ae, 0x935b292cb292c01, 0x34b6c38b2936b2, 0x93601940b893501, 0x94cbc93701940ba, 0xc38bf94101c4cbc] else [0x92cc163ec194201, 0x94301935c1934c1, 0xc38c8c3801c40c6, 0xc4201c4101034c9, 0xf4401c430133ecc, 16591]) 32 3 20) i; (w &&& 255, w >>> 8)
def case68_links : LinksFn := edgeLookup 121 413 1804809 951842 8 (digitFields (fun _ => [281483566848266, 0xb080104110303, 292487423852804, 0x50a0802070118, 0xe021302000b16, 0xb0005130d2504, 5645996637948950, 0xc090d06020301, 0x4070e06084409, 0xa26030d000f07, 5913191085244680, 854642665260574, 0xe012934110e, 0xa0d0502280807, 0x6d031e07150d00, 0xb15194d8b0306, 0xf0202020007fa, 1026]) 32 7 8) (digitFields (fun j => if Nat.blt j 1 then [937154608169032, 0x633c001e7aac2b, 0x6877189b3a91b1, 0x78cc22247451a1, 0x803056cd7b5b2a, 0x78004431bfb800, 43336329759767, 0x410b1a750e6b20, 0x5232758c053600, 0xb600001d623d69, 0x5a6e41d025529d, 0xb52f1321a0372d, 4689739478518590, 0x48f00817cbeca, 0x963809640a1308, 0x3585003ba76495, 0x7c4853b6000f98, 0x72161b000fbb92, 0xbe870057292c45, 0x36507b455fca0e, 0x71f671406aa76, 0x467f4ec9baa6a1, 0x71610674a383a8, 0x9626571c944c51, 0x76582c7a48886f, 608461173492505, 0x3a3c998423681c, 681255664905, 0x24407280002800, 0x82a2002d595515, 0x9197894049215e, 0x9f01b42b6626] else [0xb0115d1d005c, 9579059912414560, 0x3d465f2eaac67f, 0x312e00924760b9, 0x477db723948600, 0xa21ec07e340000, 887662537087120, 0xc04a42c1622570, 0x9600c34f7f4ba3, 0xbc9a49163f3300, 0x397e0d8ec51e00, 0xc220a73ec9698f, 0x6faa3b6ab28481, 0x380c5d39c39fab, 0xc400009800a5c7, 0x4d8eb7bb38b56d, 0x5a9715c78a0063, 0xc49083ad679b44, 0x4a79544e590476, 0x5cfa98d433300, 0x610029ae350712, 0xa4b143b31114c5, 0x2f17c871376c4c, 0xbd329950129a00, 0xadce00790b7370, 0x2765b393a69cbd, 0x8bb9423a006e60]) 32 7 8)
def case68_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 11, 20, 21, 23, 0, 0, 0, 0, 0, 3, 4, 6, 8, 9, 10, 13, 14, 24, 3, 3, 3], rfl⟩
def case68_root := rootAt 28340091 11536419 case68_stock 8 208 case68_bounds case68_forest #[] case68_links case68_chart
def case68_node := nodeAt 28340091 11536419 case68_stock 8 208 case68_bounds case68_forest #[] case68_links case68_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case68_roots : treeBlock 0 64 case68_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case68_nodes_0 : treeBlock 0 104 case68_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case68_nodes_104 : treeBlock 104 104 case68_node = true := by decide +kernel
theorem case68_nodes : treeBlock 0 208 case68_node = true := (@treeBlock_merge 0 104 104 _ case68_nodes_0 case68_nodes_104)
theorem case68_lower : Lower 28340091 case68_stock 11536419 9 :=
  checkedBound (bounds := case68_bounds) (count := 208) (fuel := 8) (forest := case68_forest) (moves := #[]) (links := case68_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case42_lower) case67_lower) case66_lower) case52_lower) case63_lower) case65_lower) case64_lower) case62_lower) case61_lower) case60_lower) case53_lower) case59_lower) case40_lower) (by intro i v hv; simp at hv) (chart := case68_chart) (by decide +kernel) (by decide +kernel) case68_roots case68_nodes
def case69_stock : List Nat := [352, 360448, 1081376, 2162752, 8651008]
def case69_fact : Nat × List Nat × Nat × Nat := (11895136, case69_stock, 5, 11796512)
theorem case69_lower : Lower 11895136 case69_stock 11796512 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298000000000000, 0xb82950480f80100]) 5 i.val)) case48_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case70_stock : List Nat := [352, 11264, 360448, 1082400, 2164800, 8659200]
def case70_fact : Nat × List Nat × Nat × Nat := (11906400, case70_stock, 8, 11798560)
def case70_bounds : BoundsList := [case48_fact, case69_fact, case58_fact]
def case70_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 1 then [4786176264249088, 7886801738931203, 8445362778938625, 0x360b02a0101009, 0x35016360b3280c, 0x3281131d0131401, 0x336013290131e01, 0x92c016200162915, 0x937019360193501, 0x81d02f00c3801, 0x341f01c1f0111d, 8194667713663517, 0x2a1d0102501e1d, 0x636273282833627, 0x31d1d3141d0351d, 0x6201d3282e31e1d, 0x629326361d6291d, 0x9371d9361d92c1d, 4845549948778240, 7946175423454265, 8504730283160635, 0x314373283f0103f, 0x32a3731e3731d37, 0x636453284633645, 0x629376203733537, 0x937376294c63637, 0x28500084f03f00, 0x284f3345002851, 0x28540285500854, 0x8590285700857, 0x29576205931459, 0x620573145702a57] else [0x2a543346102954, 0x334543145403463, 0x3355492c6631466, 0x294f6205433654, 0x6406c3346d3346c, 0x34710347002a4f, 0x40740354f34070, 0x334773144f0414f, 0x3344f340793294f, 0x6207d3347b3147b, 0x3367b3357b92c7d, 0x640833354f92c7b, 0x3414f340853364f, 0x634896294f6204f, 0xc388c6404f6354f, 430116847951]) 32 3 20) i; (w &&& 255, w >>> 8)
def case70_links : LinksFn := edgeLookup 80 272 907451 1661702 8 (digitFields (fun _ => [0x6030501040804, 605913232966660, 0xa0201060209, 8172704407233797, 874365163997451, 17613677658885, 0xa1215000307, 633383893994761, 1099600431373, 0xe00145f010200, 0x800560002e51e, 2293771]) 32 7 8) (digitFields (fun j => if Nat.blt j 1 then [0x522e0b31116d85, 7093340490119720, 7600057982467963, 0x7c1f004c457a7e, 0x6b5e000d40324a, 967872513642301, 0x725263711a2964, 0xc215a218f8a00, 0x8647296f4d6535, 4534777522234112, 563358196964110, 0x5a180a2d715433, 0x3c61337c06257f, 0x885f424f621400, 0x385c244e486d00, 0x4b72154d004755, 0x7816800200e55, 6192713836145775, 0x6822138e2f84, 0xd670064004846, 0x345d1d4e870035, 0x515c0058306e17, 0x43005c82791623, 0x866900833e7d6a, 0x594709447a7e59, 0xc5a6069560118, 0x7d376500194162, 0xd846734395629, 7414176543042048, 0x4124772265606, 0x7529203c666e5d, 84793216403566] else [6263068991837044, 0x8a05537841733b, 46729948844554, 0x63490e77584804, 0x735b57601c896c, 0x8012788100288d, 0x5e505e00582a]) 32 7 8)
def case70_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 11, 18, 20, 21, 23, 5, 5, 5, 5, 5, 5, 6, 8, 10, 13, 15, 16, 6, 6, 6, 6, 6, 6], rfl⟩
def case70_root := rootAt 11906400 11798560 case70_stock 7 143 case70_bounds case70_forest #[] case70_links case70_chart
def case70_node := nodeAt 11906400 11798560 case70_stock 7 143 case70_bounds case70_forest #[] case70_links case70_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case70_roots : treeBlock 0 64 case70_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case70_nodes_0 : treeBlock 0 71 case70_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case70_nodes_71 : treeBlock 71 72 case70_node = true := by decide +kernel
theorem case70_nodes : treeBlock 0 143 case70_node = true := (@treeBlock_merge 0 71 72 _ case70_nodes_0 case70_nodes_71)
theorem case70_lower : Lower 11906400 case70_stock 11798560 8 :=
  checkedBound (bounds := case70_bounds) (count := 143) (fuel := 7) (forest := case70_forest) (moves := #[]) (links := case70_links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case58_lower) case69_lower) case48_lower) (by intro i v hv; simp at hv) (chart := case70_chart) (by decide +kernel) (by decide +kernel) case70_roots case70_nodes
def case71_stock : List Nat := [11, 352, 11264, 360448, 1082401, 2164802, 8659208]
def case71_fact : Nat × List Nat × Nat × Nat := (11906411, case71_stock, 9, 11798563)
def case71_bounds : BoundsList := [case70_fact]
def case71_root := rootAt 11906411 11798563 case71_stock 8 0 case71_bounds case2_forest #[] case2_links case16_chart
def case71_node := nodeAt 11906411 11798563 case71_stock 8 0 case71_bounds case2_forest #[] case2_links case16_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case71_roots : treeBlock 0 128 case71_root = true := by decide +kernel
theorem case71_nodes : treeBlock 0 0 case71_node = true := rfl
theorem case71_lower : Lower 11906411 case71_stock 11798563 9 :=
  checkedBound (bounds := case71_bounds) (count := 0) (fuel := 8) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case70_lower) (by intro i v hv; simp at hv) (chart := case16_chart) (by decide +kernel) (by decide +kernel) case71_roots case71_nodes
def case72_stock : List Nat := [26, 832, 26624, 851968, 2164802, 8659208]
def case72_fact : Nat × List Nat × Nat × Nat := (28142426, case72_stock, 8, 10749954)
def case72_bounds : BoundsList := [case43_fact]
def case72_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 11, 18, 21, 23, 1, 1, 1, 1, 1, 1, 1, 3, 4, 6, 8, 9, 13, 14, 16, 19, 24, 3, 3], rfl⟩
def case72_root := rootAt 28142426 10749954 case72_stock 7 0 case72_bounds case2_forest #[] case2_links case72_chart
def case72_node := nodeAt 28142426 10749954 case72_stock 7 0 case72_bounds case2_forest #[] case2_links case72_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case72_roots : treeBlock 0 64 case72_root = true := by decide +kernel
theorem case72_nodes : treeBlock 0 0 case72_node = true := rfl
theorem case72_lower : Lower 28142426 case72_stock 10749954 8 :=
  checkedBound (bounds := case72_bounds) (count := 0) (fuel := 7) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case43_lower) (by intro i v hv; simp at hv) (chart := case72_chart) (by decide +kernel) (by decide +kernel) case72_roots case72_nodes
def case73_stock : List Nat := [25, 800, 25600, 819200, 1082401, 8659208]
def case73_fact : Nat × List Nat × Nat × Nat := (27060025, case73_stock, 8, 9699361)
theorem case73_lower : Lower 27060025 case73_stock 9699361 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x285cd0a82418401, 0xb86819c82f0a501, 0x18]) 5 i.val)) case72_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case74_stock : List Nat := [19, 608, 19456, 622592, 1082401, 2164802]
def case74_fact : Nat × List Nat × Nat × Nat := (20565619, case74_stock, 7, 3147811)
theorem case74_lower : Lower 20565619 case74_stock 3147811 7 :=
  inheritedLower (cut := 20565600) (by decide +kernel) (by decide +kernel) (by decide +kernel) case45_lower
def case75_stock : List Nat := [27, 864, 27648, 884736, 1082401, 2164802, 8659208]
def case75_fact : Nat × List Nat × Nat × Nat := (29224827, case75_stock, 11, 11798563)
def case75_bounds : BoundsList := [case46_fact, case56_fact, case57_fact, case68_fact, case71_fact, case72_fact, case73_fact, case74_fact, case70_fact, case45_fact, case44_fact, case43_fact, case40_fact]
def case75_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 3 then if Nat.blt j 1 then [115968376320, 115976720386, 1791014359044, 5042305002499, 5085280233987, 6717342646787, 6738817876483, 1791011751939, 1786778131472, 3440337125393, 5059539409936, 6764641813520, 8411762558992, 3466049396752, 3414617253916, 3388860039196, 5063897667615, 3466157649951, 5085397675036, 6736775245852, 0x92807189c1c, 8392547663874, 6760468481026, 0x9280b589c2d, 5063973182466, 6734715842609, 6738813682225, 0x9280d989c36, 8392607172610, 8413851326978, 0x928009e9e02, 90458588161] else if Nat.blt j 2 then [1817039628352, 5085518528578, 5042560867392, 5087658404416, 6764843145792, 1761203232832, 3367573554252, 5085573442636, 3440588390988, 6736976572492, 3466304849996, 3410569740374, 3386943230038, 3466400137814, 5085602801756, 5115668361310, 5042558246998, 8392778351714, 8392790927423, 5111444302399, 0x92819d29c67, 5115571509823, 5117718986860, 6764839344238, 1765238153279, 142216293490, 1817253931124, 3440751575158, 5042774776947, 5111494640243, 5115789613683, 6762909954163] else [0x9281cde8873, 142283801714, 1817321033860, 1787268845702, 3410754699398, 3367833201802, 5042871239306, 8392946123402, 3440818290832, 5042841885827, 5113709226627, 8392917163139, 0x92820de9a83, 3466516797594, 3436628962460, 3387245215902, 5064430344350, 3466694520990, 5062274472092, 6717984375452, 6765229408924, 5090016796828, 5043013059756, 6761001163436, 0x9282b189cac, 5115784239282, 5062375135412, 6735265296564, 6717808607924, 8393147838650, 6719954518204, 6761077047486] else if Nat.blt j 4 then [142545027698, 6763237120193, 3462571919553, 164045824193, 6762905765490, 0x928329e88ca, 1813331876044, 8392845860466, 138317564112, 8414321089138, 0x9281c9e9e72, 3440273037526, 1817681364184, 3368165343450, 3415409971929, 6718240234713, 6763337783513, 8393277873369, 0x928365e9ad9, 3368224070872, 3387551410408, 3436960312551, 3467008312039, 5086210975982, 6718336686320, 6718298954983, 0x92839d882e7, 5090573441240, 6737693798647, 138493724919, 142796286680, 5116368427261] else if Nat.blt j 5 then [6763488768253, 164297482493, 142829847768, 6718424784133, 6763522332933, 3462865520901, 164339425541, 5114065749720, 5086387543256, 6761433177816, 6718492286168, 8393538308312, 8395419582744, 8412601424154, 164406534428, 8416894818589, 164423311576, 5043513367553, 5062844897572, 8393592046884, 5086488193827, 5086496582947, 5112274775843, 5088610916653, 6740080357680, 5116528593200, 5062912006452, 5090829304116, 0x9284d1e8934, 5118674901306, 8393697292579, 8393705685795] else [8393714081059, 1813833359681, 0x92848d89f23, 168871106886, 190360888099, 6718718767105, 113067454796, 6740193608523, 8393756018507, 6736660431186, 5112441374036, 6766001166676, 164658192724, 143190950913, 6761735166300, 0x92856d89d5b, 6740955404640, 5138269904226, 6787534729571, 6761785898338, 8441097531746, 190503893346, 8393898629633, 6718869773313, 6738197119343, 8393923796481, 8413251541363, 8393940961281, 8411697676664, 8415994616833, 164809187329]) 32 2 22) i; (w &&& 511, w >>> 9)
def case75_links : LinksFn := edgeLookup 278 947 1202090 1142791 9 (digitFields (fun j => if Nat.blt j 1 then [17609667905536, 0x6092a17010604, 0x7160700020218, 0x8020e12010101, 0x5001d220d0701, 0xe000500050602, 0x4020413010300, 9288695723264019, 0xb11010f0004, 5079748436169728, 570655259033604, 30065820167, 8847802304256, 275079302151, 284803609922818, 0x5160016120d00, 0xd250000030100, 0x70050b23180904, 6758697976659980, 0xa051000020307, 0x5070006030c00, 0x400080704010a, 7713845478657, 0x4090102160301, 0x7010203020703, 0x8050106020115, 0x5010502001e03, 48442936142876, 20023372424194, 380641510246147, 0xa890149050105, 0xa000400021b29] else [0x505000e020454, 0x57a2712120f31, 34728975881, 0x2e010107012e00, 0x37004f4e0c0964, 8444335418910989, 0x46f90b0108200c, 133244783693]) 32 7 8) (digitFields (fun j => if Nat.blt j 2 then if Nat.blt j 1 then [9499814770554880, 0x6c002bca2ea00, 6306111534198935, 7713443526770176, 4578720889457343, 0x27c4c0289a8e00, 0x26c004dae1faf4, 0x2637c4a2c5ac92, 0xac3e722556cd3, 9752142285718277, 0x4ec56a072b350, 0x96001e8c4ccad, 0x8739204a9faea, 0xb2552850af057, 0x26a12640311374, 0x4422250b1cd53, 0xb528b3ad92274, 2969108794463, 0x3d7e2cc4c2200, 9573956081696479, 24196143216818, 0x2b8fc17802995e, 0xf9336d8712703, 5420635018768617, 0xd68378491ca03, 4695066987734016, 5032402997512192, 0x3b60998b922c7, 4902450620827651, 9722480499761226, 707673185886965, 0x2496dbb1e87471] else [8952131403383024, 0x2641a6e830e88c, 0x774d851b8836a, 8182703018737987, 0xfc978d4340b1c, 0x258d149a957600, 9447045849531987, 9265893100904543, 0x2a6002d001a800, 6911067504561770, 0x3b450002d9f3d, 4942099224743048, 0xaa419a292f3, 8133854031522135, 0x78bc4c06d1101, 9373081166549791, 9905996994445450, 7151654100047720, 0xfc8002901af4e, 8245139805569358, 0x23d2f7fd798436, 0x622d4c8000060, 24546739843584, 0x2f4951a2c4c15f, 20435602825985, 23159290518180, 0x2c6a282276723d, 9094885343616526, 0x278169fca84c41, 0x66b70042c008e, 5787782462662144, 573582996695] else if Nat.blt j 3 then [0x2d4776d2c14d03, 7757260755949721, 5209143041770575, 9963918326034279, 684000195923473, 9966681545136964, 1857195167337, 0xf37200278c4ec, 6141117968949469, 0x24a00ac002ed64, 7753146568300815, 5091853877268080, 8666368912133124, 7810930630319926, 9802013600419343, 0x24ae05e878a970, 0xdaa95dcaaf8, 424924758551617, 0x2ea0025000ea08, 0xde1fb484c5a00, 0x98469b8247504, 0x240ca2f05a988d, 5922733474354848, 0x9168bd9340035, 4893004059902216, 0xdab544028d032, 5075296449724423, 0xc8bd2c38170eb, 0x27e9d192ac9112, 0xd55729936f318, 6020891962887, 0xf695a9c4200] else if Nat.blt j 4 then [5599345131281550, 0x2ca8fb7bad08d0, 815124869956632, 0x9d235648622ec, 6807736972635, 5749922962154088, 5478339435342942, 7022031952919, 0x4d4d35864e444, 0x5020000f8fa39, 7213895860740737, 8786509157721390, 0x8c59b92699c90, 0x28c2eacd84f68e, 0xcb0028000786c, 8489305329919175, 0x2d76c0018d1a00, 0x4a7879575f612, 8596237189428928, 9073789530313, 356456942859857, 0xc8b703280b042, 8842438277177534, 0x920d1485a4e4b, 0x24d6b004746000, 4693980633446417, 5681053859935251, 0xa8f73507d128d, 9131697614391638, 0x2bb5a0021c2ca5, 0x7023740a1ee12, 6729701175350071] else [0xa42ab8d5400a8, 5348064829474382, 5453620662781689, 7864274937971299, 5679765464641809, 6285598935206, 9857842268159135, 0x2625c15829cc00, 5545958448879924, 9733438509834266, 0x254960c549249a, 0xfb071c8008f38, 0xe12c11801689f, 0x5179b9cc504fe, 8249167240340841, 9323892171254960, 0x70261ad095415, 0x2c813bed992e7c, 0x4002001d85e05, 7921845380772191, 0x6e69309bd0a07, 0xa00078c10013d, 8348128917087957, 8869531067183649, 0x2e326a739c9ae3, 5180301580497408, 0x2645f038029ed1, 0x3cd55aa1c5400, 0x844556801d221, 23686545422]) 32 6 9)
def case75_root := rootAt 29224827 11798563 case75_stock 10 382 case75_bounds case75_forest #[] case75_links case34_chart
def case75_node := nodeAt 29224827 11798563 case75_stock 10 382 case75_bounds case75_forest #[] case75_links case34_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case75_roots : treeBlock 0 128 case75_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case75_nodes_0 : treeBlock 0 95 case75_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case75_nodes_95 : treeBlock 95 96 case75_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case75_nodes_191 : treeBlock 191 95 case75_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case75_nodes_286 : treeBlock 286 96 case75_node = true := by decide +kernel
theorem case75_nodes : treeBlock 0 382 case75_node = true := (@treeBlock_merge 0 191 191 _ (@treeBlock_merge 0 95 96 _ case75_nodes_0 case75_nodes_95) (@treeBlock_merge 191 95 96 _ case75_nodes_191 case75_nodes_286))
theorem case75_lower : Lower 29224827 case75_stock 11798563 11 :=
  checkedBound (bounds := case75_bounds) (count := 382) (fuel := 10) (forest := case75_forest) (moves := #[]) (links := case75_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case40_lower) case43_lower) case44_lower) case45_lower) case70_lower) case74_lower) case73_lower) case72_lower) case71_lower) case68_lower) case57_lower) case56_lower) case46_lower) (by intro i v hv; simp at hv) (chart := case34_chart) (by decide +kernel) (by decide +kernel) case75_roots case75_nodes
def case76_stock : List Nat := [448, 14336, 458752, 2164800, 4329600, 8659200]
def case76_fact : Nat × List Nat × Nat × Nat := (15153600, case76_stock, 7, 14948480)
theorem case76_lower : Lower 15153600 case76_stock 14948480 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x39800000006818b, 0xb82d50481180100]) 5 i.val)) case49_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case77_stock : List Nat := [416, 13312, 425984, 1082400, 4329600, 8659200]
def case77_fact : Nat × List Nat × Nat × Nat := (14071200, case77_stock, 7, 13897888)
theorem case77_lower : Lower 14071200 case77_stock 13897888 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6280000000400e5, 0xb82d404811781a0]) 5 i.val)) case49_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case78_stock : List Nat := [14336, 458752, 2164736, 4329472, 8658944]
def case78_fact : Nat × List Nat × Nat × Nat := (15153152, case78_stock, 5, 14948352)
def case78_forest : ForestFn := fun i => decodeNode 1 11 0x18f41a826 i
def case78_links : LinksFn := dagLookupLinks 0xcc61 0x2c78834013 4 2 10 2 1 3
def case78_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 12, 18, 21, 22, 23, 11, 11, 11, 11, 11, 11, 13, 16, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def case78_root := rootAt 15153152 14948352 case78_stock 4 3 case1_bounds case78_forest #[] case78_links case78_chart
def case78_node := nodeAt 15153152 14948352 case78_stock 4 3 case1_bounds case78_forest #[] case78_links case78_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case78_roots : treeBlock 0 32 case78_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case78_nodes : treeBlock 0 3 case78_node = true := by decide +kernel
theorem case78_lower : Lower 15153152 case78_stock 14948352 5 :=
  checkedBound (bounds := case1_bounds) (count := 3) (fuel := 4) (forest := case78_forest) (moves := #[]) (links := case78_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case78_chart) (by decide +kernel) (by decide +kernel) case78_roots case78_nodes
def case79_stock : List Nat := [13312, 425984, 1082368, 4329472, 8658944]
def case79_fact : Nat × List Nat × Nat × Nat := (14070784, case79_stock, 5, 13897728)
theorem case79_lower : Lower 14070784 case79_stock 13897728 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628000000000000, 0xb82d404811781a0]) 5 i.val)) case48_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case80_stock : List Nat := [15360, 491520, 1082368, 2164736, 4329472, 8658944]
def case80_fact : Nat × List Nat × Nat × Nat := (16235520, case80_stock, 6, 15996928)
def case80_bounds : BoundsList := [case78_fact, case79_fact]
def case80_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 12, 18, 20, 21, 22, 23, 11, 11, 11, 11, 11, 10, 13, 15, 16, 17, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def case80_root := rootAt 16235520 15996928 case80_stock 5 0 case80_bounds case2_forest #[] case2_links case80_chart
def case80_node := nodeAt 16235520 15996928 case80_stock 5 0 case80_bounds case2_forest #[] case2_links case80_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case80_roots : treeBlock 0 64 case80_root = true := by decide +kernel
theorem case80_nodes : treeBlock 0 0 case80_node = true := rfl
theorem case80_lower : Lower 16235520 case80_stock 15996928 6 :=
  checkedBound (bounds := case80_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case79_lower) case78_lower) (by intro i v hv; simp at hv) (chart := case80_chart) (by decide +kernel) (by decide +kernel) case80_roots case80_nodes
def case81_stock : List Nat := [480, 491520, 1081376, 2162752, 4325504, 8651008]
def case81_fact : Nat × List Nat × Nat × Nat := (16220640, case81_stock, 6, 15990944)
theorem case81_lower : Lower 16220640 case81_stock 15990944 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298000000000000, 0xbda9504a2f80107]) 5 i.val)) case80_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case82_stock : List Nat := [480, 15360, 1049632, 2099264, 4198528, 8397056]
def case82_fact : Nat × List Nat × Nat × Nat := (15744480, case82_stock, 6, 15734944)
def case82_forest : ForestFn := fun i => decodeNode 2 12 0xca10720710bc i
def case82_links : LinksFn := dagLookupLinks 0x11834c1 0x81040e3ca083802f 5 2 10 2 1 3
def case82_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 11, 12, 20, 21, 22, 23, 5, 5, 5, 5, 6, 8, 10, 13, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def case82_root := rootAt 15744480 15734944 case82_stock 5 4 case59_bounds case82_forest #[] case82_links case82_chart
def case82_node := nodeAt 15744480 15734944 case82_stock 5 4 case59_bounds case82_forest #[] case82_links case82_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case82_roots : treeBlock 0 64 case82_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case82_nodes : treeBlock 0 4 case82_node = true := by decide +kernel
theorem case82_lower : Lower 15744480 case82_stock 15734944 6 :=
  checkedBound (bounds := case59_bounds) (count := 4) (fuel := 5) (forest := case82_forest) (moves := #[]) (links := case82_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case58_lower) (by intro i v hv; simp at hv) (chart := case82_chart) (by decide +kernel) (by decide +kernel) case82_roots case82_nodes
def case83_stock : List Nat := [480, 15360, 491520, 1082400, 2164800, 4329600, 8659200]
def case83_fact : Nat × List Nat × Nat × Nat := (16236000, case83_stock, 9, 15997088)
def case83_bounds : BoundsList := [case70_fact, case76_fact, case77_fact, case80_fact, case81_fact, case82_fact]
def case83_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 1 then [0x28020080105f00, 4786394771761667, 7890100273814534, 8445568940514561, 7896700040515596, 0x31c110340c3280d, 0x6280c31c133340c, 0x2a170081602801, 0x3281a0121601116, 0x2a1c0081c02816, 0x3141e01d1e0081e, 0x92c1e6201e31d1e, 0x32b1c3141c02b1c, 0x92c1c62b1c6201c, 0x291692d1c0262a, 0x3362d0282e0362d, 0x314163343103716, 0x336163363432916, 0x62a363293631436, 0xc383692c3663636, 0x637166201633716, 0x33241c381693616, 0x424402901c3916, 0x334450284602845, 0x642443364933444, 0x3344d3344c04301, 0x33650314016404c, 0x3285331e0131d01, 0x334016345332854, 0x3365931d5731457, 0x3365b32a5b33657, 0x92c5b6295b6205b] else [0x6365733757c385b, 0xc38579375792c57, 0x33501c395733266, 0x642693346a34269, 0x620016406d34301, 0x642706347062901, 0x642016427363501, 0x634776427563675, 0xc38759427593675, 0x9420164301f4475, 0xc42019367e9347e, 0xf450163e82f4401]) 32 3 20) i; (w &&& 255, w >>> 8)
def case83_links : LinksFn := edgeLookup 92 312 1499166 245252 8 (digitFields (fun _ => [0xd813000c10120d4, 0xc9202302102c86, 0x43041811148306, 0x88f053181842009, 0x24300704215e016, 0xc40d924d0404cc, 0x34200088d0450c0, 349379723792495, 0xdf290740204980, 45]) 32 10 6) (digitFields (fun j => if Nat.blt j 1 then [0x80193900745642, 0x4347614d0f1a10, 6772403222350153, 0x48562567613268, 5989071399161390, 0x40287900003262, 71941969084957, 0xf0d2b0c3524, 34648042055, 0xa451b717f1b70, 0x7f2b3d0f8200, 9342713661377118, 0x34165539001401, 58502322015011, 6001149062762091, 0x3b5a264100427b, 0x490e4d5a6b0e46, 0x59630b1d3f2854, 0x25385d5b7c007e, 0x2c304e1c811e47, 0x2a120022004824, 0x4a233846153731, 6776554006716740, 0x5f761b1000724f, 0x3c393b72001912, 0x631c00516a3b45, 4764883708962, 0x6d601f12532023, 0x271e006a0f1d3e, 0x2f3a03002b1465, 0x2d5c50102c3c5c, 0x7d5e567b7637] else [0x540f3074714c05, 0x58003378781762, 0x4684142700730b, 0x57005530515d6f, 0x67113466360014, 5072197683327588, 5421723228856441, 0x40606b4a2d046c, 0x2f1f2e10365c00, 0x2e2c7555290018, 6478460558932608, 0x680e1a293a2a1b, 1528715823]) 32 7 8)
def case83_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 11, 12, 18, 20, 21, 22, 23, 5, 5, 5, 6, 8, 10, 13, 15, 16, 17, 6, 6, 6, 6, 6], rfl⟩
def case83_root := rootAt 16236000 15997088 case83_stock 8 132 case83_bounds case83_forest #[] case83_links case83_chart
def case83_node := nodeAt 16236000 15997088 case83_stock 8 132 case83_bounds case83_forest #[] case83_links case83_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case83_roots : treeBlock 0 128 case83_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case83_nodes_0 : treeBlock 0 66 case83_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case83_nodes_66 : treeBlock 66 66 case83_node = true := by decide +kernel
theorem case83_nodes : treeBlock 0 132 case83_node = true := (@treeBlock_merge 0 66 66 _ case83_nodes_0 case83_nodes_66)
theorem case83_lower : Lower 16236000 case83_stock 15997088 9 :=
  checkedBound (bounds := case83_bounds) (count := 132) (fuel := 8) (forest := case83_forest) (moves := #[]) (links := case83_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case82_lower) case81_lower) case80_lower) case77_lower) case76_lower) case70_lower) (by intro i v hv; simp at hv) (chart := case83_chart) (by decide +kernel) (by decide +kernel) case83_roots case83_nodes
def case84_stock : List Nat := [15, 15360, 491520, 1082369, 2164738, 4329476, 8658952]
def case84_fact : Nat × List Nat × Nat × Nat := (16235535, case84_stock, 9, 15996931)
theorem case84_lower : Lower 16235535 case84_stock 15996931 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880421084, 0xbd6d424a11791ab, 0x4]) 5 i.val)) case83_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case85_stock : List Nat := [15, 480, 491520, 1081377, 2162754, 4325508, 8651016]
def case85_fact : Nat × List Nat × Nat × Nat := (16220655, case85_stock, 9, 15990947)
theorem case85_lower : Lower 16220655 case85_stock 15990947 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082421084, 0xbd2d5249f181105, 0x4]) 5 i.val)) case83_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case86_stock : List Nat := [7, 224, 1057, 2114, 4228, 7168]
def case86_fact : Nat × List Nat × Nat × Nat := (7399, case86_stock, 6, 6307)
def case86_forest : ForestFn := fun i => decodeNode 4 15 (packDigits [0x38606c00b800f0, 0x5c00b4194181c4, 0x6a18a218e48108, 0x6c18a318e6810c, 0x1d00390]) i
def case86_links : LinksFn := dagLookupLinks (packDigits [0x580b1492412009, 0x31280c01e2d2683, 0x542a150a0d026]) (packDigits [0x168406c102e000f, 0x9e0d8b06a382e18, 0xca03038883a401c, 0x80202010100e0a, 0x204810258e158a, 0x6810358e1d8a0c]) 9 4 11 5 1 5
def case86_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 0, 0, 0, 0, 0, 0, 2, 6, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def case86_root := rootAt 7399 6307 case86_stock 5 18 case1_bounds case86_forest #[] case86_links case86_chart
def case86_node := nodeAt 7399 6307 case86_stock 5 18 case1_bounds case86_forest #[] case86_links case86_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case86_roots : treeBlock 0 64 case86_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case86_nodes : treeBlock 0 18 case86_node = true := by decide +kernel
theorem case86_lower : Lower 7399 case86_stock 6307 6 :=
  checkedBound (bounds := case1_bounds) (count := 18) (fuel := 5) (forest := case86_forest) (moves := #[]) (links := case86_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case86_chart) (by decide +kernel) (by decide +kernel) case86_roots case86_nodes
def case87_stock : List Nat := [15, 480, 1057, 2114, 4228, 8456, 15360]
def case87_fact : Nat × List Nat × Nat × Nat := (15855, case87_stock, 7, 6307)
def case87_bounds : BoundsList := [case86_fact]
def case87_forest : ForestFn := fun i => decodeNode 4 15 (packDigits [0xbe017802e801f0, 0x668a0a180e28344, 0x190119a4b284]) i
def case87_links : LinksFn := dagLookupLinks (packDigits [0x1a125d234081004, 0xe5a6d5]) (packDigits [0x85f105e085d001f, 0x1c5640432820341, 0x8301030283b3428, 0x3828301c4b34282, 0x4b1c]) 7 3 11 4 1 4
def case87_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 0, 0, 0, 0, 0, 0, 2, 3, 6, 8, 10, 13, 2, 2, 2, 2, 2, 2], rfl⟩
def case87_root := rootAt 15855 6307 case87_stock 6 11 case87_bounds case87_forest #[] case87_links case87_chart
def case87_node := nodeAt 15855 6307 case87_stock 6 11 case87_bounds case87_forest #[] case87_links case87_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case87_roots : treeBlock 0 128 case87_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case87_nodes : treeBlock 0 11 case87_node = true := by decide +kernel
theorem case87_lower : Lower 15855 case87_stock 6307 7 :=
  checkedBound (bounds := case87_bounds) (count := 11) (fuel := 6) (forest := case87_forest) (moves := #[]) (links := case87_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case86_lower) (by intro i v hv; simp at hv) (chart := case87_chart) (by decide +kernel) (by decide +kernel) case87_roots case87_nodes
def case88_stock : List Nat := [14, 448, 14336, 2099266, 4198532, 8397064]
def case88_fact : Nat × List Nat × Nat × Nat := (14694862, case88_stock, 7, 14686338)
theorem case88_lower : Lower 14694862 case88_stock 14686338 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x39803008206818b, 0xb82d50000000100]) 5 i.val)) case59_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case89_stock : List Nat := [13, 416, 13312, 1049633, 4198532, 8397064]
def case89_fact : Nat × List Nat × Nat × Nat := (13645229, case89_stock, 7, 13635745)
theorem case89_lower : Lower 13645229 case89_stock 13635745 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6282308801404e5, 0xb86d408421085a1, 0x1]) 5 i.val)) case59_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case90_stock : List Nat := [15, 15360, 1049601, 2099202, 4198404, 8396808]
def case90_fact : Nat × List Nat × Nat × Nat := (15744015, case90_stock, 6, 15734787)
theorem case90_lower : Lower 15744015 case90_stock 15734787 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880421084, 0xbd6d421084211ab, 0x4]) 5 i.val)) case82_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case91_stock : List Nat := [15, 480, 1048609, 2097218, 4194436, 8388872]
def case91_fact : Nat × List Nat × Nat × Nat := (15729135, case91_stock, 6, 15728803)
theorem case91_lower : Lower 15729135 case91_stock 15728803 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082421084, 0xbd2d52108421105, 0x4]) 5 i.val)) case82_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case92_stock : List Nat := [13, 13312, 1049601, 4198404, 8396808]
def case92_fact : Nat × List Nat × Nat × Nat := (13644813, case92_stock, 5, 13635585)
theorem case92_lower : Lower 13644813 case92_stock 13635585 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xc210842108421, 0xb06970b02a68441, 0x1]) 5 i.val)) case48_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case93_stock : List Nat := [14, 448, 2097218, 4194436, 8388872]
def case93_fact : Nat × List Nat × Nat × Nat := (14680526, case93_stock, 5, 14680194)
theorem case93_lower : Lower 14680526 case93_stock 14680194 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8c000000000000, 0xb02b701c0640040]) 5 i.val)) case48_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case94_stock : List Nat := [15, 480, 15360, 1049633, 2099266, 4198532, 8397064]
def case94_fact : Nat × List Nat × Nat × Nat := (15744495, case94_stock, 9, 15734947)
def case94_bounds : BoundsList := [case87_fact, case88_fact, case89_fact, case59_fact, case82_fact, case90_fact, case91_fact, case58_fact, case92_fact, case93_fact]
def case94_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 3 then if Nat.blt j 1 then [17184095744, 17192456194, 1692225524226, 36511824386, 38658914312, 40806397962, 111723714572, 62281646092, 34431056897, 163288464897, 3410284138516, 1692313616897, 3367351249431, 1692222116375, 1711662311452, 1713696553473, 1786845216257, 3410342858786, 3367409969665, 3367259361829, 204011753985, 60309901354, 1735347157036, 60326683178, 1735372341295, 38831679535, 86117464116, 3410422550582, 137678043690, 1735405877306, 34615606314, 86163607613] else if Nat.blt j 2 then [139763017789, 1735448219714, 1692394088514, 1711721041990, 1735343356970, 86213934154, 1735477569610, 1692544285774, 3367581924942, 1737625851982, 5064077623370, 1737492033610, 3367431333976, 90576807978, 5042674101339, 3412529279067, 5059879535658, 8392543863850, 17603550720, 36931260518, 86335567976, 3410640654442, 60586730597, 1735632388205, 62701463661, 34842098789, 17670623333, 36997970038, 39145465976, 64915263610, 114307387516, 1692708262014] else [64965988469, 1716380903553, 5042833473665, 3367745507957, 6717820791925, 3410787062373, 1735758588005, 1787306588773, 1761545174117, 3410821022309, 3410628460645, 3415128560790, 6717959198870, 5089960684133, 6739228518556, 255552555109, 86574633120, 60813222560, 60821611680, 86599809696, 1761637060776, 35076979872, 112394791083, 86570860715, 37245423792, 39392923826, 86637570228, 39418073270, 88810208438, 1716603201718, 5043055771830, 1692955333296] else if Nat.blt j 4 then [1763822681264, 5064505442480, 88719519920, 1692888623302, 1761780054688, 1787558247584, 1693077366944, 1763944322253, 5043152252109, 1763756765389, 3438793212064, 5060374463648, 8393038791840, 18098486784, 61056497884, 1736089561308, 86818318556, 86851457250, 1693165054690, 1761905890018, 1693194807522, 5043269692649, 1764033589481, 5090484961506, 6739752806640, 88967383266, 112696781044, 1787730225397, 3436998060276, 18232666331, 112730323707, 18249443579] else if Nat.blt j 5 then [3368324328703, 6718399600895, 1693269912315, 3441321995003, 5043345582344, 8393420473595, 1736295082715, 3437102530829, 164353835739, 1693135706843, 1762094633236, 1693387739355, 1693396128023, 5064945844505, 1738486083865, 1764254705950, 5090707259671, 6739975104802, 1738234824983, 1736404533542, 3437207775526, 1813730716379, 1693480026331, 3441531704109, 5090799544624, 8393630183725, 3411500499675, 3368173345499, 3463057265371, 3441590823131, 5043614017852, 8393688909115] else [3437321022171, 3441624383707, 5090891819332, 8393722458435, 3464810496731, 5086630812891, 6765493649739, 8414761091406, 2400475]) 32 2 22) i; (w &&& 511, w >>> 9)
def case94_links : LinksFn := edgeLookup 195 664 1924814 1290360 9 (digitFields (fun j => if Nat.blt j 1 then [318241104724992, 35184372352514, 35184509714967, 0xc12020180801, 0x6040302c0200, 879609710127114, 281545977897984, 387096831074319, 962207423488, 0x4204058380002, 0x602170001a19, 671877035196417, 387028109754377, 0xe12008000a12, 35390934482949, 35461133765120, 0x611038140e02, 69930587146, 528384190841856, 985162821153837, 0x4403028241c01, 70792342680064, 809584158330369, 0x3c01001082a02, 36422131651595, 0x3a010500c0000, 1447279723527, 0xe571a81c1000, 73463810752566, 703963271302709, 738871958312970, 0x80a1881e7801] else [3076]) 32 6 9) (digitFields (fun j => if Nat.blt j 2 then if Nat.blt j 1 then [6056474088308829, 0x3b31622c02242, 36941685883, 9029085065995057, 0xf80acc94f6, 9628109122586, 9343067905236018, 0x2907b7ad152c07, 0x827000544d2a2, 7618275174620160, 0x98dea2c627ae7, 0x23ce5933157495, 9844081599794, 6131307325559303, 0xce8e003cda073, 8356736579565196, 7717233543777283, 0xe00002bf12135, 8206142939856896, 0xa649000028016, 20433051375229, 9218316809139712, 0x5c12373b65000, 0xd277742a846af, 9334994824933433, 5383154881863, 8447560453506111, 0x258e4023f1d400, 0x23f211d8542852, 9169270449181696, 9016308612003107, 0xaee54e8013ebe] else [6631498765069543, 8809177537121871, 462277161094333, 0x5c6040a969139, 9299230100060809, 6423168467632401, 4736644636531455, 7927511346138291, 5216452885610577, 6263093126645533, 5441523737551930, 5080595200475283, 0x647f3c0618345, 7928414412752592, 0xf256854c170f8, 7960428911926064, 9128775223131656, 9862919616497876, 4860742272082444, 4730681458469573, 0xf34935b48010f, 0xb25493bb0980d, 0x48ee02ba0fae3, 4594750033134231, 6000197152418924, 8488463976429647, 6099511808202397, 0x7457769b80120, 0x278855ac904a23, 0xb31c003ace932, 0x51103f0004d42, 0x280068e3b8e4b7] else if Nat.blt j 3 then [4964844837011631, 4623866786480302, 9970882541915944, 574177413184589, 0x298da23d35bf4a, 0xc9025a911992e, 0x5ae65c8ac00f1, 0x2485b179181488, 0x2410521a08bb0b, 6720260100429059, 1857841907866, 0x4e6753c1d3c6c, 0x2551c011c60927, 21581079534182, 5226613644739263, 0x3ebb2c31232dd, 7496890554790912, 0x24b2a0048c2600, 5121489191887122, 0x2693d222d000a9, 7229028368437506, 8269292223458861, 9507763472661814, 7787394073644766, 0x6744a310d6876, 0x52b10c0006aca, 527802028551168, 6763066298851840, 3444741150222, 8243211545897687, 9764087529681, 0x244482722d4c3e] else [7608079318133041, 0xf72c0accdb83b, 9761021109267679, 0x4815448f29806, 9024421577365239, 0x393d001428800, 7011749127520311, 19585071971615, 0x2690122be5fabb, 0x662a0cbc0fe2c, 0xeb2b5c82468a9, 0xb8376f0010216, 0xc52f0eca444e0, 9160538261985978, 4356588783]) 32 6 9)
def case94_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 20, 21, 22, 23, 0, 0, 2, 3, 6, 8, 10, 13, 2, 2, 2, 2, 2, 2], rfl⟩
def case94_root := rootAt 15744495 15734947 case94_stock 8 337 case94_bounds case94_forest #[] case94_links case94_chart
def case94_node := nodeAt 15744495 15734947 case94_stock 8 337 case94_bounds case94_forest #[] case94_links case94_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case94_roots : treeBlock 0 128 case94_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case94_nodes_0 : treeBlock 0 84 case94_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case94_nodes_84 : treeBlock 84 84 case94_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case94_nodes_168 : treeBlock 168 84 case94_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case94_nodes_252 : treeBlock 252 85 case94_node = true := by decide +kernel
theorem case94_nodes : treeBlock 0 337 case94_node = true := (@treeBlock_merge 0 168 169 _ (@treeBlock_merge 0 84 84 _ case94_nodes_0 case94_nodes_84) (@treeBlock_merge 168 84 85 _ case94_nodes_168 case94_nodes_252))
theorem case94_lower : Lower 15744495 case94_stock 15734947 9 :=
  checkedBound (bounds := case94_bounds) (count := 337) (fuel := 8) (forest := case94_forest) (moves := #[]) (links := case94_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case93_lower) case92_lower) case58_lower) case91_lower) case90_lower) case82_lower) case59_lower) case89_lower) case88_lower) case87_lower) (by intro i v hv; simp at hv) (chart := case94_chart) (by decide +kernel) (by decide +kernel) case94_roots case94_nodes
def case95_stock : List Nat := [14, 448, 14336, 458752, 2164802, 4329604, 8659208]
def case95_fact : Nat × List Nat × Nat × Nat := (15153614, case95_stock, 9, 14948482)
theorem case95_lower : Lower 15153614 case95_stock 14948482 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x39803008206818b, 0xb82d50481180100]) 5 i.val)) case71_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case96_stock : List Nat := [13, 416, 13312, 425984, 1082401, 4329604, 8659208]
def case96_fact : Nat × List Nat × Nat × Nat := (14071213, case96_stock, 9, 13897889)
theorem case96_lower : Lower 14071213 case96_stock 13897889 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6282308801404e5, 0xb86d40c831785a1, 0x1]) 5 i.val)) case71_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case97_stock : List Nat := [11, 352, 360448, 1081377, 2162754, 8651016]
def case97_fact : Nat × List Nat × Nat × Nat := (11895147, case97_stock, 7, 11796515)
theorem case97_lower : Lower 11895147 case97_stock 11796515 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298421084218801, 0xb8a951484f80902, 0x2]) 5 i.val)) case49_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case98_stock : List Nat := [13, 416, 425984, 1081377, 4325508, 8651016]
def case98_fact : Nat × List Nat × Nat × Nat := (14057901, case98_stock, 7, 13893793)
theorem case98_lower : Lower 14057901 case98_stock 13893793 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x82108421404a7, 0xb86960c82f88461, 0x1]) 5 i.val)) case49_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case99_stock : List Nat := [14, 14336, 458752, 2164738, 4329476, 8658952]
def case99_fact : Nat × List Nat × Nat × Nat := (15153166, case99_stock, 7, 14948354)
theorem case99_lower : Lower 15153166 case99_stock 14948354 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8800000006816c, 0xb82b60481088060]) 5 i.val)) case49_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case100_stock : List Nat := [15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208]
def case100_fact : Nat × List Nat × Nat × Nat := (16236015, case100_stock, 11, 15997091)
def case100_bounds : BoundsList := [case83_fact, case84_fact, case85_fact, case94_fact, case95_fact, case96_fact, case71_fact, case87_fact, case97_fact, case49_fact, case98_fact, case77_fact, case99_fact, case76_fact]
def case100_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 5 then if Nat.blt j 2 then if Nat.blt j 1 then [1640677637120, 360803258370, 463898464260, 7060968218630, 20169209970693, 7164042207237, 0xc84020cd00c, 20169202389006, 26955250728976, 7043775533060, 464032671764, 6769045446678, 20169344210965, 7061097209877, 6863593426972, 0xc400e0ca41c, 20169402917916, 0xc400a30e01c, 20169470017572, 0xc841398ac14, 20358473764904, 20246838172692, 20169546313748, 26869485591572, 0xc8401b0e414, 0xc6a19188032, 20358566828082, 33569887019058, 20255546322947, 20366763286585, 26955243126844, 33569492754494] else [0xc80013d1403, 7164567541826, 0xc842198d044, 20358708645958, 0xc8024b0e043, 0xc84213d1043, 0xc842618d84c, 20247115771980, 33570105122892, 20169865103426, 26870014071891, 26870048415810, 33570021248066, 20461244978242, 20238668466268, 20341764470876, 27059068930140, 40270389121116, 26938885355522, 33570314848357, 33570349201410, 40278224879618, 447591185408, 447607777390, 344545351792, 0xc40380cd870, 26870257332336, 7044745463919, 20238902560879, 20341999317103, 33570398734447, 361843445870] else if Nat.blt j 3 then [6941749336192, 0xc6c400c5080, 26870391550080, 6770001762431, 6950390365319, 0xc5243988087, 26870450270343, 0xc404798807f, 0xc563fa4b08f, 0xc6849990892, 0xc6e3fa50892, 20170234188950, 20264723460248, 26878973894783, 0xc404e99086e, 20256384406685, 26870634842269, 20170093170845, 26870693550244, 26939438206062, 26870736291950, 33578981068910, 7062379102317, 0xc68578d08ae, 0xc68589908ae, 26870777448622, 33570925641908, 0xc6c5b9908ad, 20170703177911, 26870852932791, 20359600214199, 20248072073406] else if Nat.blt j 4 then [26870769836222, 26965259116738, 33579509551277, 20359816755309, 20462895943880, 26956886507722, 33571136944327, 27059213123783, 26956962791632, 33656282091728, 40270531727572, 2052999169133, 448496980184, 465693604058, 7062763380956, 20171005133019, 362609172699, 6942571419874, 0xc6c710c50e2, 26871213633762, 6770823846106, 6951212449001, 0xc52749880e9, 26871272354025, 0xc40789880da, 0xc566d24b0f1, 0xc687a9908f4, 0xc6e6d2508f4, 20170997552376, 20265486823674, 26879737258202, 7166145374425] else [0xc847f8cd100, 20171307929858, 26957356269828, 0xc846cbd10ff, 0xc6a84188108, 20360361990408, 33571682181384, 20257341485273, 20368558448911, 26957038289170, 33571287916820, 7148641522905, 7166363490584, 0xc848c98d11a, 20360503808284, 0xc808fb0e119, 0xc848c3d1119, 0xc849118d922, 20248910934306, 33571900285218, 20171660265752, 26871809234217, 26871843578136, 33571816410392, 20463040140568, 20240463628594, 20343559633202, 27060864092466, 40272184283442, 26940680517848, 33572110010683, 33572144363736] else if Nat.blt j 8 then if Nat.blt j 6 then [40280020041944, 449386380288, 552482154820, 7252631159110, 466617172292, 7149585498442, 0xc40a68c514c, 6848965292365, 7072302017868, 20171953056076, 20266443125076, 26880693559628, 6771763382601, 0xc6cac8cd559, 20172062132569, 26872211887449, 0xc40a4bd1159, 26872287375714, 0xc6ea498a549, 20257827261769, 26872077683017, 26966567739754, 33580818174281, 0xc40b7993144, 0xc52b7b0e170, 33572544646511, 0xc9ca23d156f, 0xc82bb188176, 20464363964790, 26958354514298, 33572604950902, 20171889131894] else if Nat.blt j 7 then [20249197744512, 27061014314308, 26958472741252, 40272335288644, 552470136132, 364090818954, 467170034060, 7150139146638, 6961203280272, 0xc40c9988190, 0xc56c824b193, 20172523494800, 20267013550488, 26881263985040, 7064391584139, 0xc40ce8d099d, 20172632544669, 26872782312861, 0xc54c5bd119d, 0xc84c598d98b, 20172733985163, 20266972406185, 26872631332235, 26967121387950, 33581371822475, 7253554682250, 0xc54da99318a, 26873000407477, 33573132635573, 0xc9cc53d15b5, 0xc9cde1909bc, 20172893389246] else [26958941717948, 33573192153532, 20258375680444, 26941854136714, 26872623729095, 27070193013194, 40272922491274, 7046460687754, 450577344976, 7253805564370, 364712350160, 7150759903702, 6772837077464, 6867319566809, 7073476421080, 20173186171352, 0xc6eec18a5d8, 26881867964888, 6772937787861, 0xc40f28cd5e5, 20259135870437, 26873386306021, 0xc40eabd11e5, 26873460982254, 0xc6aea98add5, 20173102321109, 20250413294068, 26959151435221, 33581992579541, 0xc40fd9931d0, 0xc6afdb0e1fc, 33573719051771] else if Nat.blt j 9 then [0xc9ce83d15fb, 0xc8301188202, 20465538370050, 26959528919558, 33573779356162, 20173063537154, 20353451364876, 27062188719568, 26959647146512, 40273509693904, 7252619118032, 7254393555478, 0xc6d0c993216, 26873840067097, 33573972282905, 0xc9d0b3d1619, 0xc9d10190a20, 20362710024738, 26873881246240, 33574031001120, 20362629300768, 20345623230998, 27062775908907, 33574157619734, 40274096897558, 0xc80a1c94616, 7254644415028, 20173924414004, 20251235377720, 33574223154743, 0xc9d1a3d1637, 0xc9d1f190a3e] else if Nat.blt j 10 then [20173983908416, 26960032237118, 33574282672702, 20465960174142, 26960116908616, 33574391702068, 27071618287156, 40274348554804, 0xc98a1c94634, 7254896872018, 20260075418194, 26874343383637, 33574475599445, 0xc9d293d1655, 0xc9d2e190a5c, 20363213341278, 26874384562780, 33574534317660, 20466211832412, 20363298013798, 27063280011858, 33574660936274, 40274600214098, 20549837866578, 40283442594416, 20466486307139, 26943305351796, 20449339992691, 27063556846199, 27166636049018, 33660626612860, 40274877049459] else [27164088300147, 27063682675330, 33643572560516, 33761156479618, 33660803560072, 46972476680515, 5600579]) 32 2 23) i; (w &&& 1023, w >>> 10)
def case100_links : LinksFn := edgeLookup 456 1554 389480 1991366 10 (digitFields (fun j => if Nat.blt j 1 then [306763828036357, 0x5040100011100, 0xe140c0000000a, 5066592564348947, 6765359572910608, 0x540d0611052002, 0x60400120d0904, 0x705180a0b110a, 562949987762432, 0x4050502030417, 0x3a011302170f04, 0x804030c01080e, 0xf2217010000, 0x60b0733020912, 4398047170816, 6755420967010560, 2293833341190, 37383412121601, 1219972104709, 849922488276234, 2199124253204, 284881053941784, 286994043242241, 562950104416522, 4815870173905152, 0x72000000c0000, 0xc32170f16052f, 2207697540098, 0xe0810020900, 380495766494469, 849931565532950, 290288249671168] else if Nat.blt j 2 then [4504729327763762, 4295033091, 844433990942985, 4790585098308865, 111755529216, 0x80204032c0001, 5069861119477000, 604735947409956, 0x5040403033d13, 285921527203345, 282613227918848, 0xd0402552c1911, 288162258686984, 288316860530701, 283675023377408, 24193735458854, 289240361481235, 6476141592186117, 0x801020a050e00, 566703805176846, 18696731295932, 1099820369167, 563006146609158, 0x2b770b0b0300bc, 0x700100703080b, 6475028977425152, 0xf24016502062e, 303555630339411, 0x4041705184a07, 0x4085321332b91, 0x4e00000106001c, 563066572704281] else [6779635941510169, 2]) 32 7 8) (digitFields (fun j => if Nat.blt j 4 then if Nat.blt j 2 then if Nat.blt j 1 then [0x70b29140021231, 0x93d479766208251, 98513270078969084, 0x900067cbb3c9f0, 0x350fa791564ed9b, 0x4b26d5055405485, 625014646773900, 0x53c0018559595e8, 0x205fa4acc09c5dd, 0x488e56c1927243, 467878128291168, 0x99ca20c45a94150, 0x6edc3001f83b477, 0x289e08be2351997, 97291495560853859, 0xc56b9281661e37, 0x198f33841c3f8ef, 0x968aca1e6491cdd, 0x3b61712d27019f7, 0x510004994c2a099, 0xfdc40025e3d16e, 0x500fa55dc854d64, 443551206054445, 0x99dcd92240020fd, 0x8c50000f60f823, 0x532612a5723a181, 0x5bd53299d96f003, 0x7f83a002421fd07, 0x1ac009ee763bda3, 0x231ed3800090872, 0x3740077c80191d5, 0x2be26961360c9d2] else [0x95c004892365a50, 0x6ddea001c13d498, 0x8a494a2c0713607, 0x96656555e311e4a, 0x7e5c23b5b784914, 0x3dd7d7249f2a872, 34734559280472, 0x580d5002118549d, 0x3a4cd860007ac2a, 0x68368d3751a6, 0x1780053e04878ea, 0x241af4903f0a133, 0x67d5286d06521d7, 0x755ef39488495a8, 0x2e5608a2231e8f7, 586337124533598, 0xc884001e59a8aa, 0x63cd158609001f5, 0x21cb37a4f379247, 0x87dd99c9d39d5aa, 0x2dda10aa100010d, 0x180002959c540f9, 0x574963000f784c3, 0x668cc2d5a31cd30, 0x57000866147c230, 0x4b8e52191e9ec00, 0xa2978172770bc00, 0x8aa3a7495f7017e, 0x4a0004a8cb32000, 0x7c86c235474346a, 0x627c0d5a243995, 0x70d5c01848358a1] else if Nat.blt j 3 then [0x4f5969ba2540187, 0x2a1bd1d82600170, 0xf4e4002282b61a, 0x546330009c72665, 0x4f00ba0de11c4e2, 0x2202b306130a4e7, 0x370bc2add68843c, 0x25800695088595a, 0x739d8479c13410e, 0x17d7c625e4a2400, 0x5748a3063d44c36, 0x3f8942f96b06cc9, 0x20d991289587082, 0x3e60d26800001e6, 0x2c855625dc69091, 0x2f6127940026caa, 0x61f48b6767d53a, 0x77d0b7822c235e8, 0x6574000620a620, 632329820283904, 0x9863a5f024089c9, 0x49e8105c1f4556c, 0x9067a02d7c56400, 86277031507122510, 0x4e4686508f67626, 0x81021e15653dff, 0x2e9939a5c800078, 0x7b4b80023780dd7, 0x820e20b22b97dbe, 0x8b65f751431fdda, 0x629c70006a09940, 0x46c0056a665601e] else [0x60db05dce100000, 0x864308f00014800, 0x38e6564a3814404, 0x8d65b0024d4654c, 0x375114dce34d1e7, 0x6e0ec204472f8b3, 1099542239630, 24565443071097, 0x7b1900005b5894d, 238944341102, 0x51855a1994281d1, 0x3105468a6e9598c, 0x5aa057603084520, 84542699439645017, 0x924b03da8d0009f, 0x469f81f8db000c3, 0x8511063c531496e, 88289957022552372, 0x26d793a5ea3ec21, 0x2c01a001993c244, 0x89166c95332d03, 0x1cda02480006800, 78349086879241216, 0x5e19105c00a2274, 556857614908879, 0xc635131140e, 0x5a5b26e02b0e1a2, 0x3bcff331668196b, 522268302344244, 0xb481521c6084da, 0x615654b08b2d175, 0x4d17a5292b38648] else if Nat.blt j 6 then if Nat.blt j 5 then [0xdc00829b15ccd3, 0x888b18c03a00194, 0x5fa326e49b071a7, 0x66c009bd2d7cdba, 0x9acb71818e0022c, 95088939463758, 0x5d6842718b5b49e, 0x6905d7ac7267828, 0x65491000586405a, 0x739714260000101, 0x7dad4900037800, 0x84d4e0156773de6, 0xf57b6a99e2861b, 0x18db36d9687e895, 0x66e0e01cea95494, 0x925c003d867d55f, 0x2b9fb804000824f, 0x1c48205c0062c88, 0x8a10a3c20546182, 70815887661313, 327172996148645, 0x6900755df8471c2, 0xb4868a11a82, 327994909889774, 0x94cbc6ba7e00086, 0x2e1ed9a9976d621, 0x769854c5e14a5df, 0x2fc007cc00a0c00, 0x9508e179de67606, 0x631541751c4742f, 458496783034613, 439960791417471] else [0x6fd1a8b0ee0003e, 0x2e0ac589ab18d3f, 0x4a0145fd7a049f6, 0x904f14c6897c111, 0x8453648df2390f3, 0x20a52074977a14d, 0x58d51002080027d, 0xc85822e42e79, 0x780265547445c0e, 0x4b2278edec3c5fb, 0x22c4425e74584df, 0x9eca945a85015fe, 0x6442e80844379af, 0x69127288ec9cc0d, 374037081613312, 0x32827161c286893, 0x75e0b3edc56f084, 0x9b19889260661ad, 0xdd224ccea910f0, 0x7c59d0c18d73402, 0x712458001e121bd, 0x8f8006540943d3c, 0xa1d9377037294c7, 695252505132560, 0x3b0006a0231ec3b, 0x9ea415c8000e410, 0x82c00890006d1eb, 78970375241748007, 289337529340518, 0x55d5b5e55578e64, 0xd5de1f22e00000, 0x4963d26114974bc] else if Nat.blt j 7 then [0x3150c4223656c80, 0x97d7b99da80008a, 0x6d5981dd6f71da7, 0x35660000115340a, 0x7644d020fc610b6, 0x91093066510edbf, 0x9b15a538001e800, 0x9618800000875b0, 0xd2808954262280, 0x64885670864e4af, 0x3a60c9c0e606c78, 0x3f5791bd4b9f800, 0x97000001842c5b2, 0x76cb94760a2ed5f, 0x6181d348ba094d9, 544382134096475, 0x7dc7d665cb375cc, 0x7a5fd1522037224, 89188544878622160, 0x9bdc48728c82240, 0x970006b9fc030b2, 0xe41d9af280a0, 0x45429a180727889, 0x9187500229571ea, 0x788e86724b0007d, 0x88eb4e18544202, 0x21e1f788c99322b, 0x5a97174d3200103, 74694469882452342, 0x8e56d8d2795710d, 648944243020405, 0x290004b83f33867] else if Nat.blt j 8 then [0x33a5710cc9000db, 0x5da0a74c3146e46, 0x5b05e000991e8ab, 0x90c7e001a300102, 0x430000cde345cb0, 0x29d77525f964409, 0x209dd059dd0cd7d, 372221435657599, 0x9d856682637e5b4, 0x410711014921c00, 0x3180061a688600a, 0x54084856963dc5, 0x950007b86506dbb, 0x954387b0355b961, 519426108571269, 0x67a011041346cd7, 0x8e57e1c1454fa4c, 0x185fc3ec000d8f2, 0x7b14a241db59000, 0x44a3c0b9ac7d82c, 0x8484c1b4e838e36, 0x315b60012f0b99a, 0x7d0bf0b4fd0023e, 0x475359e21e3da85, 0x22c8d498505c000, 0x52c4d415ba67cc2, 0x345a591a0f47c0d, 0x6fca605d585d268, 80474668254174320, 0x3b9ea81e622767d, 0x59cdf9a2495b580, 0x834224dc4940dbe] else [0x391c8002337a581, 0x8ca5e4240d648a3, 0x1ca601d499084d2]) 32 6 10)
def case100_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 18, 20, 21, 22, 23, 0, 2, 3, 6, 8, 10, 13, 15, 16, 17, 2, 2, 2], rfl⟩
def case100_root := rootAt 16236015 15997091 case100_stock 10 653 case100_bounds case100_forest #[] case100_links case100_chart
def case100_node := nodeAt 16236015 15997091 case100_stock 10 653 case100_bounds case100_forest #[] case100_links case100_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_roots : treeBlock 0 256 case100_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_nodes_0 : treeBlock 0 81 case100_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_nodes_81 : treeBlock 81 82 case100_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_nodes_163 : treeBlock 163 81 case100_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_nodes_244 : treeBlock 244 82 case100_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_nodes_326 : treeBlock 326 81 case100_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_nodes_407 : treeBlock 407 82 case100_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_nodes_489 : treeBlock 489 82 case100_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case100_nodes_571 : treeBlock 571 82 case100_node = true := by decide +kernel
theorem case100_nodes : treeBlock 0 653 case100_node = true := (@treeBlock_merge 0 326 327 _ (@treeBlock_merge 0 163 163 _ (@treeBlock_merge 0 81 82 _ case100_nodes_0 case100_nodes_81) (@treeBlock_merge 163 81 82 _ case100_nodes_163 case100_nodes_244)) (@treeBlock_merge 326 163 164 _ (@treeBlock_merge 326 81 82 _ case100_nodes_326 case100_nodes_407) (@treeBlock_merge 489 82 82 _ case100_nodes_489 case100_nodes_571)))
theorem case100_lower : Lower 16236015 case100_stock 15997091 11 :=
  checkedBound (bounds := case100_bounds) (count := 653) (fuel := 10) (forest := case100_forest) (moves := #[]) (links := case100_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case76_lower) case99_lower) case77_lower) case98_lower) case49_lower) case97_lower) case87_lower) case71_lower) case96_lower) case95_lower) case94_lower) case85_lower) case84_lower) case83_lower) (by intro i v hv; simp at hv) (chart := case100_chart) (by decide +kernel) (by decide +kernel) case100_roots case100_nodes
def case101_stock : List Nat := [14336, 67584, 135168, 270336, 458752]
def case101_fact : Nat × List Nat × Nat × Nat := (473088, case101_stock, 4, 268288)
def case101_forest : ForestFn := fun i => decodeNode 1 6 0xc12 i
def case101_links : LinksFn := dagLookupLinks 0x882 0x1c09 4 2 5 1 1 3
def case101_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 12, 18, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 16, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def case101_root := rootAt 473088 268288 case101_stock 3 2 case1_bounds case101_forest #[] case101_links case101_chart
def case101_node := nodeAt 473088 268288 case101_stock 3 2 case1_bounds case101_forest #[] case101_links case101_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case101_roots : treeBlock 0 32 case101_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case101_nodes : treeBlock 0 2 case101_node = true := by decide +kernel
theorem case101_lower : Lower 473088 case101_stock 268288 4 :=
  checkedBound (bounds := case1_bounds) (count := 2) (fuel := 3) (forest := case101_forest) (moves := #[]) (links := case101_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case101_chart) (by decide +kernel) (by decide +kernel) case101_roots case101_nodes
def case102_stock : List Nat := [448, 14336, 67648, 135296, 270592, 458752]
def case102_fact : Nat × List Nat × Nat × Nat := (473536, case102_stock, 6, 268416)
def case102_bounds : BoundsList := [case101_fact]
def case102_forest : ForestFn := fun i => decodeNode 4 14 (packDigits [0x6c017007040f0, 0x880d803500b802d, 0x10c0e801ca0e432]) i
def case102_links : LinksFn := dagLookupLinks (packDigits [0xa0a0a0a0a09109, 0xd0c1c0b1b0a1a]) (packDigits [0x205a306c40b800f, 0x487270d8c1a942e, 0x50388ca020e2c3a, 0x3010]) 8 4 10 4 1 5
def case102_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 12, 18, 7, 7, 7, 7, 7, 7, 7, 7, 6, 8, 13, 16, 17, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def case102_root := rootAt 473536 268416 case102_stock 5 13 case102_bounds case102_forest #[] case102_links case102_chart
def case102_node := nodeAt 473536 268416 case102_stock 5 13 case102_bounds case102_forest #[] case102_links case102_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case102_roots : treeBlock 0 64 case102_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case102_nodes : treeBlock 0 13 case102_node = true := by decide +kernel
theorem case102_lower : Lower 473536 case102_stock 268416 6 :=
  checkedBound (bounds := case102_bounds) (count := 13) (fuel := 5) (forest := case102_forest) (moves := #[]) (links := case102_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case101_lower) (by intro i v hv; simp at hv) (chart := case102_chart) (by decide +kernel) (by decide +kernel) case102_roots case102_nodes
def case103_stock : List Nat := [416, 13312, 33824, 135296, 270592, 425984]
def case103_fact : Nat × List Nat × Nat × Nat := (439712, case103_stock, 6, 266400)
theorem case103_lower : Lower 439712 case103_stock 266400 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2800d6280000000, 0x4a2f00107]) 5 i.val)) case102_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case104_stock : List Nat := [480, 15360, 33824, 67648, 135296, 270592, 491520]
def case104_fact : Nat × List Nat × Nat × Nat := (507360, case104_stock, 7, 268448)
def case104_bounds : BoundsList := [case102_fact, case103_fact]
def case104_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 11, 12, 18, 5, 5, 5, 5, 5, 5, 5, 6, 8, 10, 13, 15, 16, 17, 6, 6, 6, 6, 6], rfl⟩
def case104_root := rootAt 507360 268448 case104_stock 6 0 case104_bounds case2_forest #[] case2_links case104_chart
def case104_node := nodeAt 507360 268448 case104_stock 6 0 case104_bounds case2_forest #[] case2_links case104_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case104_roots : treeBlock 0 128 case104_root = true := by decide +kernel
theorem case104_nodes : treeBlock 0 0 case104_node = true := rfl
theorem case104_lower : Lower 507360 case104_stock 268448 7 :=
  checkedBound (bounds := case104_bounds) (count := 0) (fuel := 6) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case103_lower) case102_lower) (by intro i v hv; simp at hv) (chart := case104_chart) (by decide +kernel) (by decide +kernel) case104_roots case104_nodes
def case105_stock : List Nat := [15, 15360, 33793, 67586, 135172, 270344, 491520]
def case105_fact : Nat × List Nat × Nat × Nat := (506895, case105_stock, 7, 268291)
theorem case105_lower : Lower 506895 case105_stock 268291 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880421084, 0x2108424a11791ab, 0x4]) 5 i.val)) case104_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case106_stock : List Nat := [15, 480, 32801, 65602, 131204, 262408, 491520]
def case106_fact : Nat × List Nat × Nat × Nat := (492015, case106_stock, 7, 262307)
theorem case106_lower : Lower 492015 case106_stock 262307 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082421084, 0x21084249f181105, 0x4]) 5 i.val)) case104_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case107_stock : List Nat := [14, 448, 14336, 67650, 135300, 270600, 458752]
def case107_fact : Nat × List Nat × Nat × Nat := (473550, case107_stock, 7, 268418)
theorem case107_lower : Lower 473550 case107_stock 268418 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x388105982000000, 0x49a81822c]) 5 i.val)) case104_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case108_stock : List Nat := [13, 416, 13312, 33825, 135300, 270600, 425984]
def case108_fact : Nat × List Nat × Nat × Nat := (439725, case108_stock, 7, 266401)
theorem case108_lower : Lower 439725 case108_stock 266401 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6082f2a80108421, 0x84210c90d18627, 0x1]) 5 i.val)) case104_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case109_stock : List Nat := [11, 352, 11264, 33825, 67650, 270600, 360448]
def case109_fact : Nat × List Nat × Nat × Nat := (372075, case109_stock, 7, 264227)
theorem case109_lower : Lower 372075 case109_stock 264227 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5984f028a210842, 0x108421486d40a01, 0x2]) 5 i.val)) case104_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case110_stock : List Nat := [7, 224, 7168, 33825, 67650, 135300, 229376]
def case110_fact : Nat × List Nat × Nat × Nat := (236775, case110_stock, 7, 6307)
theorem case110_lower : Lower 236775 case110_stock 6307 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x38870598237a8a0, 0x18c6318c6318e2c, 0x3]) 5 i.val)) case87_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case111_stock : List Nat := [13, 416, 32801, 131204, 262408, 425984]
def case111_fact : Nat × List Nat × Nat × Nat := (426413, case111_stock, 6, 262305)
theorem case111_lower : Lower 426413 case111_stock 262305 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x384230082108421, 0x84210c9f108505, 0x1]) 5 i.val)) case102_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case112_stock : List Nat := [14, 14336, 67586, 135172, 270344, 458752]
def case112_fact : Nat × List Nat × Nat × Nat := (473102, case112_stock, 6, 268290)
theorem case112_lower : Lower 473102 case112_stock 268290 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x600030880000000, 0x4a11001ab]) 5 i.val)) case102_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case113_stock : List Nat := [15, 480, 15360, 33825, 67650, 135300, 270600, 491520]
def case113_fact : Nat × List Nat × Nat × Nat := (507375, case113_stock, 9, 268451)
def case113_bounds : BoundsList := [case104_fact, case105_fact, case106_fact, case87_fact, case107_fact, case108_fact, case109_fact, case110_fact, case111_fact, case112_fact]
def case113_forest : ForestFn := fun i => decodeNode 6 19 (packDigits [0x602808080080fc0, 0x8c401802040080, 0x481fc002f80c38, 0x6c0008160282808, 0x1a1e02a38068683, 0x92c38c4088cd0e0, 0x38a8071406f00, 0xb990180202e0df0, 0x174a03432868650, 0xa3e028781fe0253, 0x4079e98fb102019, 0x98f00424014460, 0x92c3c64c98]) i
def case113_cert : MoveCertificate := [([([(266305, 0), (8322, 4), (260, 8), (8, 12)], [(32768, 12), (66560, 8), (133152, 4)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x38930598247a8a0, 0xbdab49c9a81ba2c, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x38930598247a8a0, 0xbdab49c9a81ba2c, 0x18]) 5 i.val))), ([([(393228, 0), (32769, 1), (64, 4), (384, 5), (32, 6)], [(2048, 6), (12288, 5), (1024, 4), (65538, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2992d6296418801, 0xbdab49ca2f83907, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2992d6296418801, 0xbdab49ca2f83907, 0x18]) 5 i.val))), ([([(304128, 0), (67584, 1), (4, 4), (9, 5), (2, 6)], [(128, 6), (288, 5), (64, 4), (135168, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6292308804418e5, 0xbdab49ca117b9ab, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6292308804418e5, 0xbdab49ca117b9ab, 0x18]) 5 i.val))), ([([(328000, 0), (32800, 2), (4, 8), (10, 10), (1, 12)], [(4096, 12), (10240, 10), (1024, 8), (131200, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8928298e46a96c, 0xbdab49c9f08b860, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8928298e46a96c, 0xbdab49c9f08b860, 0x18]) 5 i.val))), ([([(262144, 0), (32768, 2), (198, 4), (264, 5), (33, 7)], [(6144, 11), (8192, 10), (1024, 8), (196608, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x39923008246a98b, 0xbdab49c9f183905, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x92d5a984418a7, 0xbdab49ca0f8b861, 0x18]) 5 i.val))), ([([(262144, 0), (98304, 1), (4, 8), (8, 10), (3, 11)], [(4224, 7), (8448, 5), (3168, 4), (131072, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x92d5a984418a7, 0xbdab49ca0f8b861, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x39923008246a98b, 0xbdab49c9f183905, 0x18]) 5 i.val))), ([([(264228, 0), (8192, 3), (64, 4), (257, 7), (2, 11), (8, 14)], [(131072, 14), (4096, 11), (32896, 7), (1024, 4), (65536, 3)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5992f028a488987, 0xbdab49c86d43a01, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5992f028a488987, 0xbdab49c86d43a01, 0x18]) 5 i.val))), ([([(262144, 0), (32, 2), (8192, 3), (129, 5), (4, 8), (256, 9), (8, 12)], [(65536, 13), (2048, 10), (32768, 7), (132160, 4), (4098, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6092f2a80481961, 0xbdab49c90d1ba27, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9931608e47a805, 0xbdab49c9a343a0b, 0x18]) 5 i.val)))]
def case113_links : LinksFn := edgeLookup 33 113 1095875 1200700 6 (digitFields (fun _ => [0xd2c0080241083, 0x400022a9380785, 0x9c3a082400000d9, 9444]) 32 10 6) (digitFields (fun _ => [0x75c0620c9c0680b, 0x820021400404814, 0x67c0f04c4e3990d, 0x3500038d2219849, 0x214002742537d26, 0x48990000c000a4, 0x57c224288d00001, 0x8c00518a209852, 36454834253000, 0x898572540007d4d, 0x3281029c0730815, 0x634056891702217, 74334696608175309, 0x420c6150c600019, 0x47c487201b0801e, 0x60240a01c06427, 0x400e7980a58800, 0x214630440300016, 36320628074505]) 32 6 10)
def case113_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 18, 0, 0, 0, 0, 0, 2, 3, 6, 8, 10, 13, 15, 16, 17, 2, 2, 2], rfl⟩
def case113_root := rootAt 507375 268451 case113_stock 8 40 case113_bounds case113_forest (dagMoves case113_cert) case113_links case113_chart
def case113_node := nodeAt 507375 268451 case113_stock 8 40 case113_bounds case113_forest (dagMoves case113_cert) case113_links case113_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case113_roots : treeBlock 0 256 case113_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case113_nodes : treeBlock 0 40 case113_node = true := by decide +kernel
theorem case113_lower : Lower 507375 case113_stock 268451 9 :=
  checkedBound (bounds := case113_bounds) (count := 40) (fuel := 8) (forest := case113_forest) (moves := (dagMoves case113_cert)) (links := case113_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case112_lower) case111_lower) case110_lower) case109_lower) case108_lower) case107_lower) case87_lower) case106_lower) case105_lower) case104_lower) (dagMovesOfCheck (cert := case113_cert) (by decide +kernel)) (chart := case113_chart) (by decide +kernel) (by decide +kernel) case113_roots case113_nodes
def case114_stock : List Nat := [448, 14336, 458752, 2164800, 4329600, 8659200, 14680064]
def case114_fact : Nat × List Nat × Nat × Nat := (15153600, case114_stock, 7, 14948480)
def case114_bounds : BoundsList := [case102_fact]
def case114_forest : ForestFn := fun i => decodeNode 5 16 (packDigits [0x543650205e003e0, 0x46650606e0c6c26, 0xb07e0c6c6020866, 0x668e650b668c068, 0xc80b6690668b]) i
def case114_links : LinksFn := dagLookupLinks (packDigits [0x843393831222004, 0x898881646060595, 0x9b989190]) (packDigits [0x1f8a0dc105e001f, 0x6ca84c6c132828, 0x8d8766433280d8e, 0xd6505834200813, 0x668633447201ecd, 0x731c301420cd0e, 0x1065]) 8 3 11 5 1 4
def case114_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 12, 18, 21, 22, 23, 7, 7, 7, 7, 7, 6, 8, 13, 16, 17, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def case114_root := rootAt 15153600 14948480 case114_stock 6 18 case114_bounds case114_forest #[] case114_links case114_chart
def case114_node := nodeAt 15153600 14948480 case114_stock 6 18 case114_bounds case114_forest #[] case114_links case114_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case114_roots : treeBlock 0 128 case114_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case114_nodes : treeBlock 0 18 case114_node = true := by decide +kernel
theorem case114_lower : Lower 15153600 case114_stock 14948480 7 :=
  checkedBound (bounds := case114_bounds) (count := 18) (fuel := 6) (forest := case114_forest) (moves := #[]) (links := case114_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case102_lower) (by intro i v hv; simp at hv) (chart := case114_chart) (by decide +kernel) (by decide +kernel) case114_roots case114_nodes
def case115_stock : List Nat := [416, 13312, 425984, 1082400, 4329600, 8659200, 13631488]
def case115_fact : Nat × List Nat × Nat × Nat := (14071200, case115_stock, 7, 13897888)
theorem case115_lower : Lower 14071200 case115_stock 13897888 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2800d6280000000, 0xbda8004a2f00107]) 5 i.val)) case114_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case116_stock : List Nat := [480, 15360, 491520, 1082400, 2164800, 4329600, 8659200, 15728640]
def case116_fact : Nat × List Nat × Nat × Nat := (16236000, case116_stock, 8, 15997088)
def case116_bounds : BoundsList := [case104_fact, case114_fact, case115_fact]
def case116_root := rootAt 16236000 15997088 case116_stock 7 0 case116_bounds case2_forest #[] case2_links case83_chart
def case116_node := nodeAt 16236000 15997088 case116_stock 7 0 case116_bounds case2_forest #[] case2_links case83_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case116_roots : treeBlock 0 256 case116_root = true := by decide +kernel
theorem case116_nodes : treeBlock 0 0 case116_node = true := rfl
theorem case116_lower : Lower 16236000 case116_stock 15997088 8 :=
  checkedBound (bounds := case116_bounds) (count := 0) (fuel := 7) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case115_lower) case114_lower) case104_lower) (by intro i v hv; simp at hv) (chart := case83_chart) (by decide +kernel) (by decide +kernel) case116_roots case116_nodes
def case117_stock : List Nat := [15, 15360, 491520, 1082369, 2164738, 4329476, 8658952, 15728640]
def case117_fact : Nat × List Nat × Nat × Nat := (16235535, case117_stock, 8, 15996931)
theorem case117_lower : Lower 16235535 case117_stock 15996931 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880421084, 0xbd6d424a11791ab, 0x4]) 5 i.val)) case116_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case118_stock : List Nat := [15, 480, 491520, 1081377, 2162754, 4325508, 8651016, 15728640]
def case118_fact : Nat × List Nat × Nat × Nat := (16220655, case118_stock, 8, 15990947)
theorem case118_lower : Lower 16220655 case118_stock 15990947 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082421084, 0xbd2d5249f181105, 0x4]) 5 i.val)) case116_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case119_stock : List Nat := [14, 448, 2114, 4228, 8456, 14336]
def case119_fact : Nat × List Nat × Nat × Nat := (14798, case119_stock, 5, 6274)
def case119_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 11, 12, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6, 8, 13, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def case119_root := rootAt 14798 6274 case119_stock 4 1 case1_bounds case35_forest #[] case35_links case119_chart
def case119_node := nodeAt 14798 6274 case119_stock 4 1 case1_bounds case35_forest #[] case35_links case119_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case119_roots : treeBlock 0 64 case119_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case119_nodes : treeBlock 0 1 case119_node = true := by decide +kernel
theorem case119_lower : Lower 14798 case119_stock 6274 5 :=
  checkedBound (bounds := case1_bounds) (count := 1) (fuel := 4) (forest := case35_forest) (moves := #[]) (links := case35_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case119_chart) (by decide +kernel) (by decide +kernel) case119_roots case119_nodes
def case120_stock : List Nat := [14, 448, 14336, 2099266, 4198532, 8397064, 14680064]
def case120_fact : Nat × List Nat × Nat × Nat := (14694862, case120_stock, 6, 14686338)
def case120_bounds : BoundsList := [case119_fact]
def case120_forest : ForestFn := fun i => decodeNode 1 6 0x3e i
def case120_links : LinksFn := dagLookupLinks 0x9 0x1f 2 1 5 1 1 2
def case120_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 11, 12, 21, 22, 23, 1, 1, 1, 1, 1, 2, 3, 6, 8, 13, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def case120_root := rootAt 14694862 14686338 case120_stock 5 1 case120_bounds case120_forest #[] case120_links case120_chart
def case120_node := nodeAt 14694862 14686338 case120_stock 5 1 case120_bounds case120_forest #[] case120_links case120_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case120_roots : treeBlock 0 128 case120_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case120_nodes : treeBlock 0 1 case120_node = true := by decide +kernel
theorem case120_lower : Lower 14694862 case120_stock 14686338 6 :=
  checkedBound (bounds := case120_bounds) (count := 1) (fuel := 5) (forest := case120_forest) (moves := #[]) (links := case120_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case119_lower) (by intro i v hv; simp at hv) (chart := case120_chart) (by decide +kernel) (by decide +kernel) case120_roots case120_nodes
def case121_stock : List Nat := [13, 416, 13312, 1049633, 4198532, 8397064, 13631488]
def case121_fact : Nat × List Nat × Nat × Nat := (13645229, case121_stock, 6, 13635745)
theorem case121_lower : Lower 13645229 case121_stock 13635745 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2842d6282118801, 0xbda810842108507, 0x1]) 5 i.val)) case120_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case122_stock : List Nat := [11, 352, 11264, 1049633, 2099266, 8397064, 11534336]
def case122_fact : Nat × List Nat × Nat × Nat := (11545963, case122_stock, 6, 11536419)
theorem case122_lower : Lower 11545963 case122_stock 11536419 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x84d5a842418a2, 0xbd6821084210861, 0x2]) 5 i.val)) case120_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case123_stock : List Nat := [15, 480, 15360, 1049633, 2099266, 4198532, 8397064, 15728640]
def case123_fact : Nat × List Nat × Nat × Nat := (15744495, case123_stock, 8, 15734947)
def case123_bounds : BoundsList := [case87_fact, case120_fact, case121_fact, case122_fact]
def case123_forest : ForestFn := fun i => decodeNode 5 16 (packDigits [0x2810821010107e0, 0xe0c521c40166a16, 0xc688650965080b, 0xc68c650d050c0de, 0x690051105100ee0, 0x94669505140fe06, 0x465196514069706, 0xc814c694681]) i
def case123_links : LinksFn := dagLookupLinks (packDigits [0x60b0582c1605c05, 0x27a389c0d25a2c1, 0x58ac1529a48a411, 0x1f2f878bc1d2be, 0x2230980c]) (packDigits [0x3b961bc70be003f, 0x41041010987f3c, 0x8a45c4023350d8a, 0x9650563421940d, 0x6507634301412c7, 0x933440141a070d, 0x34501422071105, 0x6f1a34d018650b, 0x5942e0d15668e64, 0x2a0719638b8286]) 9 3 11 5 1 4
def case123_root := rootAt 15744495 15734947 case123_stock 7 29 case123_bounds case123_forest #[] case123_links case94_chart
def case123_node := nodeAt 15744495 15734947 case123_stock 7 29 case123_bounds case123_forest #[] case123_links case94_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case123_roots : treeBlock 0 256 case123_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case123_nodes : treeBlock 0 29 case123_node = true := by decide +kernel
theorem case123_lower : Lower 15744495 case123_stock 15734947 8 :=
  checkedBound (bounds := case123_bounds) (count := 29) (fuel := 7) (forest := case123_forest) (moves := #[]) (links := case123_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case122_lower) case121_lower) case120_lower) case87_lower) (by intro i v hv; simp at hv) (chart := case94_chart) (by decide +kernel) (by decide +kernel) case123_roots case123_nodes
def case124_stock : List Nat := [14, 14336, 458752, 2164738, 4329476, 8658952, 14680064]
def case124_fact : Nat × List Nat × Nat × Nat := (15153166, case124_stock, 7, 14948354)
theorem case124_lower : Lower 15153166 case124_stock 14948354 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x600030880000000, 0xbd6c004a11001ab]) 5 i.val)) case114_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case125_stock : List Nat := [14, 448, 14336, 458752, 2164802, 4329604, 8659208, 14680064]
def case125_fact : Nat × List Nat × Nat × Nat := (15153614, case125_stock, 8, 14948482)
def case125_bounds : BoundsList := [case114_fact, case124_fact]
def case125_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 11, 12, 18, 21, 22, 23, 1, 1, 1, 1, 2, 3, 6, 8, 13, 16, 17, 2, 2, 2, 2, 2], rfl⟩
def case125_root := rootAt 15153614 14948482 case125_stock 7 0 case125_bounds case2_forest #[] case2_links case125_chart
def case125_node := nodeAt 15153614 14948482 case125_stock 7 0 case125_bounds case2_forest #[] case2_links case125_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case125_roots : treeBlock 0 256 case125_root = true := by decide +kernel
theorem case125_nodes : treeBlock 0 0 case125_node = true := rfl
theorem case125_lower : Lower 15153614 case125_stock 14948482 8 :=
  checkedBound (bounds := case125_bounds) (count := 0) (fuel := 7) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case124_lower) case114_lower) (by intro i v hv; simp at hv) (chart := case125_chart) (by decide +kernel) (by decide +kernel) case125_roots case125_nodes
def case126_stock : List Nat := [13, 416, 13312, 425984, 1082401, 4329604, 8659208, 13631488]
def case126_fact : Nat × List Nat × Nat × Nat := (14071213, case126_stock, 8, 13897889)
theorem case126_lower : Lower 14071213 case126_stock 13897889 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2842d6282118801, 0xbda810ca2f08507, 0x1]) 5 i.val)) case125_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case127_stock : List Nat := [11, 352, 11264, 360448, 1082401, 2164802, 8659208, 11534336]
def case127_fact : Nat × List Nat × Nat × Nat := (11906411, case127_stock, 8, 11798563)
theorem case127_lower : Lower 11906411 case127_stock 11798563 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x84d5a842418a2, 0xbd68214a0f10861, 0x2]) 5 i.val)) case125_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case128_stock : List Nat := [11, 352, 360448, 1081377, 2162754, 8651016, 11534336]
def case128_fact : Nat × List Nat × Nat × Nat := (11895147, case128_stock, 7, 11796515)
theorem case128_lower : Lower 11895147 case128_stock 11796515 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x88482984210842, 0xbd2a2149f010860, 0x2]) 5 i.val)) case114_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case129_stock : List Nat := [13, 416, 425984, 1081377, 4325508, 8651016, 13631488]
def case129_fact : Nat × List Nat × Nat × Nat := (14057901, case129_stock, 7, 13893793)
theorem case129_lower : Lower 14057901 case129_stock 13893793 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x384230082108421, 0xbd2c10c9f108505, 0x1]) 5 i.val)) case114_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case130_stock : List Nat := [15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640]
def case130_fact : Nat × List Nat × Nat × Nat := (16236015, case130_stock, 10, 15997091)
def case130_bounds : BoundsList := [case113_fact, case116_fact, case117_fact, case118_fact, case123_fact, case125_fact, case126_fact, case127_fact, case128_fact, case129_fact, case124_fact, case114_fact]
def case130_forest : ForestFn := fun i => decodeNode 5 18 (packDigits [0xc668205f800fe0, 0x84361c1066c419a, 0x4a709e8836210cc, 0x824a026202d89c2, 0x8101a03c068e07f, 0x7a240685061c446, 0x3cc9cf7a254c98f, 0xb4e928652b0e928, 0xaae392]) i
def case130_cert : MoveCertificate := [([([(12976140, 0), (1081345, 1), (64, 4), (384, 5), (32, 6)], [(2048, 6), (12288, 5), (1024, 4), (2162690, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2992d6296418801, 0xbda959ca2f83907, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2992d6296418801, 0xbda959ca2f83907, 0x18]) 5 i.val))), ([([(9741312, 0), (2164736, 1), (4, 4), (9, 5), (2, 6)], [(128, 6), (288, 5), (64, 4), (4329472, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6292308804418e5, 0xbd6d49ca117b9ab, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6292308804418e5, 0xbd6d49ca117b9ab, 0x18]) 5 i.val))), ([([(10813760, 0), (1081376, 2), (4, 8), (10, 10), (1, 12)], [(4096, 12), (10240, 10), (1024, 8), (4325504, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8928298e46a96c, 0xbd2b69c9f08b860, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8928298e46a96c, 0xbd2b69c9f08b860, 0x18]) 5 i.val))), ([([(8650752, 0), (1081344, 2), (198, 4), (264, 5), (33, 7)], [(6144, 11), (8192, 10), (1024, 8), (6488064, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x39923008246a98b, 0xbd2d59c9f183905, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x92d5a984418a7, 0xbd6969ca0f8b861, 0x18]) 5 i.val))), ([([(8650752, 0), (3244032, 1), (4, 8), (8, 10), (3, 11)], [(4224, 7), (8448, 5), (3168, 4), (4325376, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x92d5a984418a7, 0xbd6969ca0f8b861, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x39923008246a98b, 0xbd2d59c9f183905, 0x18]) 5 i.val)))]
def case130_links : LinksFn := edgeLookup 24 80 1122578 605269 5 (digitFields (fun _ => [0xdc000000002, 9579158439134082, 9671305900245779]) 32 8 7) (digitFields (fun _ => [0x57628b5081119, 0x90b1204162798, 0x6f570e1c0a3602, 0x552f061a0d0000, 4503675713623587, 5646033960239279, 0x7003707017715, 0x5135695067500, 0x5818144f380000, 0x2b031b29781517, 0x421317968f1235, 811702]) 32 7 8)
def case130_root := rootAt 16236015 15997091 case130_stock 9 28 case130_bounds case130_forest (dagMoves case130_cert) case130_links case100_chart
def case130_node := nodeAt 16236015 15997091 case130_stock 9 28 case130_bounds case130_forest (dagMoves case130_cert) case130_links case100_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case130_roots : treeBlock 0 512 case130_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case130_nodes : treeBlock 0 28 case130_node = true := by decide +kernel
theorem case130_lower : Lower 16236015 case130_stock 15997091 10 :=
  checkedBound (bounds := case130_bounds) (count := 28) (fuel := 9) (forest := case130_forest) (moves := (dagMoves case130_cert)) (links := case130_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case114_lower) case124_lower) case129_lower) case128_lower) case127_lower) case126_lower) case125_lower) case123_lower) case118_lower) case117_lower) case116_lower) case113_lower) (dagMovesOfCheck (cert := case130_cert) (by decide +kernel)) (chart := case100_chart) (by decide +kernel) (by decide +kernel) case130_roots case130_nodes
def case131_stock : List Nat := [608, 19456, 1049632, 2099264, 19922944]
def case131_fact : Nat × List Nat × Nat × Nat := (19943008, case131_stock, 5, 3147808)
theorem case131_lower : Lower 19943008 case131_stock 3147808 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a920018b8002b4, 0x3800]) 5 i.val)) case65_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case132_stock : List Nat := [864, 27648, 1049632, 2099264, 8397056, 28311552]
def case132_fact : Nat × List Nat × Nat × Nat := (28340064, case132_stock, 7, 11536416)
def case132_bounds : BoundsList := [case131_fact]
def case132_forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0xe080408020203e0, 0x98a040d42052101, 0x4cd42654131d0, 0x24d4325816350b1, 0xa1e03af009781e8, 0xa07c0029798f480, 0x3d8028a808d4026, 0xc028d81f800a6a0, 0x34d98e6c0d36021, 0x3]) i
def case132_links : LinksFn := dagLookupLinks (packDigits [0x441104410113004, 0x481204812044510, 0x601714952048120, 0x7c1e16559064181, 0x9c26181a00801f1, 0x2809c670]) (packDigits [0xfd403e380f4001f, 0x290c0781008680, 0x1cc746314140d44, 0xd4a62024cd4832a, 0x8364d4c92c2d8, 0x40074f009080202, 0xd060354c0a51028, 0x1154025231e080, 0x40d590295c0a16, 0xd1b028600782034, 0x33478c715042740, 0x70071c0103cd09f]) 10 4 12 5 1 5
def case132_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 11, 20, 21, 23, 5, 5, 5, 5, 5, 5, 5, 6, 8, 9, 10, 13, 14, 24, 6, 6, 6, 6, 6], rfl⟩
def case132_root := rootAt 28340064 11536416 case132_stock 6 32 case132_bounds case132_forest #[] case132_links case132_chart
def case132_node := nodeAt 28340064 11536416 case132_stock 6 32 case132_bounds case132_forest #[] case132_links case132_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case132_roots : treeBlock 0 64 case132_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case132_nodes : treeBlock 0 32 case132_node = true := by decide +kernel
theorem case132_lower : Lower 28340064 case132_stock 11536416 7 :=
  checkedBound (bounds := case132_bounds) (count := 32) (fuel := 6) (forest := case132_forest) (moves := #[]) (links := case132_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case131_lower) (by intro i v hv; simp at hv) (chart := case132_chart) (by decide +kernel) (by decide +kernel) case132_roots case132_nodes
def case133_stock : List Nat := [992, 31744, 1049632, 2099264, 4198528, 8397056, 32505856]
def case133_fact : Nat × List Nat × Nat × Nat := (32538592, case133_stock, 8, 15734944)
def case133_bounds : BoundsList := [case132_fact]
def case133_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 11, 12, 20, 21, 22, 23, 5, 5, 5, 5, 6, 8, 9, 10, 13, 14, 24, 6, 6, 6, 6, 6], rfl⟩
def case133_root := rootAt 32538592 15734944 case133_stock 7 0 case133_bounds case2_forest #[] case2_links case133_chart
def case133_node := nodeAt 32538592 15734944 case133_stock 7 0 case133_bounds case2_forest #[] case2_links case133_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case133_roots : treeBlock 0 128 case133_root = true := by decide +kernel
theorem case133_nodes : treeBlock 0 0 case133_node = true := rfl
theorem case133_lower : Lower 32538592 case133_stock 15734944 8 :=
  checkedBound (bounds := case133_bounds) (count := 0) (fuel := 7) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case132_lower) (by intro i v hv; simp at hv) (chart := case133_chart) (by decide +kernel) (by decide +kernel) case133_roots case133_nodes
def case134_stock : List Nat := [31, 31744, 1049601, 2099202, 4198404, 8396808, 32505856]
def case134_fact : Nat × List Nat × Nat × Nat := (32537631, case134_stock, 8, 15734787)
theorem case134_lower : Lower 32537631 case134_stock 15734787 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6288308805294a5, 0xbd6d4294a52b9ab, 0x18]) 5 i.val)) case133_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case135_stock : List Nat := [31, 992, 1048609, 2097218, 4194436, 8388872, 32505856]
def case135_fact : Nat × List Nat × Nat × Nat := (32506879, case135_stock, 8, 15728803)
theorem case135_lower : Lower 32506879 case135_stock 15728803 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082a5294a, 0xbd2d55294a52505, 0x18]) 5 i.val)) case133_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case136_stock : List Nat := [23, 736, 1057, 2114, 4228, 23552]
def case136_fact : Nat × List Nat × Nat × Nat := (24311, case136_stock, 7, 6307)
def case136_forest : ForestFn := fun i => decodeNode 4 15 (packDigits [0x7e00f801e801f0, 0x668a0a180e28344, 0x190119a4b284]) i
def case136_links : LinksFn := dagLookupLinks (packDigits [0x1a125d234081004, 0xe5a6d5]) (packDigits [0x83f103e083d001f, 0x1c5640432820341, 0x8301030283b3428, 0x3828301c4b34282, 0x4b1c]) 7 3 11 4 1 4
def case136_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 0, 0, 0, 0, 0, 0, 2, 4, 6, 9, 10, 14, 2, 2, 2, 2, 2, 2], rfl⟩
def case136_root := rootAt 24311 6307 case136_stock 6 11 case1_bounds case136_forest #[] case136_links case136_chart
def case136_node := nodeAt 24311 6307 case136_stock 6 11 case1_bounds case136_forest #[] case136_links case136_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case136_roots : treeBlock 0 64 case136_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case136_nodes : treeBlock 0 11 case136_node = true := by decide +kernel
theorem case136_lower : Lower 24311 case136_stock 6307 7 :=
  checkedBound (bounds := case1_bounds) (count := 11) (fuel := 6) (forest := case136_forest) (moves := #[]) (links := case136_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case136_chart) (by decide +kernel) (by decide +kernel) case136_roots case136_nodes
def case137_stock : List Nat := [736, 23552, 1049632, 2099264, 4198528, 24117248]
def case137_fact : Nat × List Nat × Nat × Nat := (24141536, case137_stock, 6, 7346336)
def case137_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 11, 12, 20, 21, 22, 5, 5, 5, 5, 5, 6, 9, 10, 14, 24, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def case137_root := rootAt 24141536 7346336 case137_stock 5 0 case132_bounds case2_forest #[] case2_links case137_chart
def case137_node := nodeAt 24141536 7346336 case137_stock 5 0 case132_bounds case2_forest #[] case2_links case137_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case137_roots : treeBlock 0 64 case137_root = true := by decide +kernel
theorem case137_nodes : treeBlock 0 0 case137_node = true := rfl
theorem case137_lower : Lower 24141536 case137_stock 7346336 6 :=
  checkedBound (bounds := case132_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case131_lower) (by intro i v hv; simp at hv) (chart := case137_chart) (by decide +kernel) (by decide +kernel) case137_roots case137_nodes
def case138_stock : List Nat := [23, 23552, 1049601, 2099202, 4198404, 24117248]
def case138_fact : Nat × List Nat × Nat × Nat := (24140823, case138_stock, 6, 7346179)
theorem case138_lower : Lower 24140823 case138_stock 7346179 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880318c63, 0x1d6d418c631b86b, 0x18]) 5 i.val)) case137_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case139_stock : List Nat := [23, 736, 1048609, 2097218, 4194436, 24117248]
def case139_fact : Nat × List Nat × Nat × Nat := (24118007, case139_stock, 6, 7340195)
theorem case139_lower : Lower 24118007 case139_stock 7340195 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082318c63, 0x1d2d518c631a465, 0x18]) 5 i.val)) case137_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case140_stock : List Nat := [21, 21504, 1049601, 4198404, 22020096]
def case140_fact : Nat × List Nat × Nat × Nat := (22041621, case140_stock, 5, 5246977)
theorem case140_lower : Lower 22041621 case140_stock 5246977 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6288108818086d4, 0x8421084210b821, 0x1]) 5 i.val)) case65_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case141_stock : List Nat := [22, 704, 2097218, 4194436, 23068672]
def case141_fact : Nat × List Nat × Nat × Nat := (23069398, case141_stock, 5, 6291586)
theorem case141_lower : Lower 23069398 case141_stock 6291586 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3988000838002d5, 0x2400]) 5 i.val)) case65_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case142_stock : List Nat := [23, 736, 23552, 1049633, 2099266, 4198532, 24117248]
def case142_fact : Nat × List Nat × Nat × Nat := (24141559, case142_stock, 8, 7346339)
def case142_bounds : BoundsList := [case136_fact, case137_fact, case138_fact, case139_fact, case131_fact, case140_fact, case141_fact]
def case142_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 20, 21, 22, 0, 0, 0, 2, 4, 6, 9, 10, 14, 24, 2, 2, 2, 2, 2], rfl⟩
def case142_root := rootAt 24141559 7346339 case142_stock 7 1 case142_bounds case46_forest #[] case46_links case142_chart
def case142_node := nodeAt 24141559 7346339 case142_stock 7 1 case142_bounds case46_forest #[] case46_links case142_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case142_roots : treeBlock 0 128 case142_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case142_nodes : treeBlock 0 1 case142_node = true := by decide +kernel
theorem case142_lower : Lower 24141559 case142_stock 7346339 8 :=
  checkedBound (bounds := case142_bounds) (count := 1) (fuel := 7) (forest := case46_forest) (moves := #[]) (links := case46_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case141_lower) case140_lower) case131_lower) case139_lower) case138_lower) case137_lower) case136_lower) (by intro i v hv; simp at hv) (chart := case142_chart) (by decide +kernel) (by decide +kernel) case142_roots case142_nodes
def case143_stock : List Nat := [31, 992, 1057, 2114, 4228, 8456, 31744]
def case143_fact : Nat × List Nat × Nat × Nat := (32767, case143_stock, 7, 6307)
theorem case143_lower : Lower 32767 case143_stock 6307 7 :=
  inheritedLower (cut := 24311) (by decide +kernel) (by decide +kernel) (by decide +kernel) case136_lower
def case144_stock : List Nat := [30, 960, 2097218, 4194436, 8388872, 31457280]
def case144_fact : Nat × List Nat × Nat × Nat := (31458270, case144_stock, 7, 14680194)
theorem case144_lower : Lower 31458270 case144_stock 14680194 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082000000, 0xb82d50000002500, 0x18]) 5 i.val)) case132_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case145_stock : List Nat := [30, 960, 30720, 2099266, 4198532, 8397064, 31457280]
def case145_fact : Nat × List Nat × Nat × Nat := (31488990, case145_stock, 7, 14686338)
theorem case145_lower : Lower 31488990 case145_stock 14686338 7 :=
  inheritedLower (cut := 31458270) (by decide +kernel) (by decide +kernel) (by decide +kernel) case144_lower
def case146_stock : List Nat := [29, 928, 29696, 1049633, 4198532, 8397064, 30408704]
def case146_fact : Nat × List Nat × Nat × Nat := (30439357, case146_stock, 7, 13635745)
theorem case146_lower : Lower 30439357 case146_stock 13635745 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x285cd6282418801, 0xbda81084210a507, 0x18]) 5 i.val)) case145_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case147_stock : List Nat := [27, 864, 27648, 1049633, 2099266, 8397064, 28311552]
def case147_fact : Nat × List Nat × Nat × Nat := (28340091, case147_stock, 7, 11536419)
theorem case147_lower : Lower 28340091 case147_stock 11536419 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9cd5a849418a2, 0xbd6821084211061, 0x18]) 5 i.val)) case145_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case148_stock : List Nat := [29, 29696, 1049601, 4198404, 8396808, 30408704]
def case148_fact : Nat × List Nat × Nat × Nat := (30438429, case148_stock, 7, 13635585)
theorem case148_lower : Lower 30438429 case148_stock 13635585 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880108421, 0xb86d4084210b9a1, 0x18]) 5 i.val)) case132_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case149_stock : List Nat := [31, 992, 31744, 1049633, 2099266, 4198532, 8397064, 32505856]
def case149_fact : Nat × List Nat × Nat × Nat := (32538623, case149_stock, 10, 15734947)
def case149_bounds : BoundsList := [case133_fact, case134_fact, case135_fact, case142_fact, case143_fact, case145_fact, case146_fact, case147_fact, case136_fact, case132_fact, case148_fact, case144_fact]
def case149_forest : ForestFn := fun i => decodeNode 7 19 (packDigits [0x6080083ec003f80, 0x18c74198a030360, 0x1c9b0332906650, 0xa0b036166800b0e, 0x291665038c74598, 0xc400b0e05b1b0b3, 0x9900a31a1462904, 0x320826402ec6a0, 0x1b03636080683f4, 0x936c406cca0e98f, 0x806b0e0dc9b1b62, 0xca1298f23036466, 0xb14a36204666c8c, 0xb63456c546b0e11, 0x5f26a6a4b0d3202, 0xc83f804a09a940, 0x71a995330366608, 0x963363666c54ccc, 0x3676680cb0e19c, 0x666cecc71e9953b, 0xcb0e1dc963b62a7, 0x994a04362886c6c, 0xb2c38652811a4d, 0x2896081283fc062, 0x9928c7258084c0, 0x8cd257a24fc429e, 0xa4a15434c946394, 0x5864c94c512bd12, 0x3d12c321]) i
def case149_links : LinksFn := edgeLookup 44 148 727083 1857983 7 (digitFields (fun _ => [6215025467329539, 0x261cf942604000, 5713064569765891, 0x63c98b023c183, 0x8808703000b404, 77595074]) 32 8 7) (digitFields (fun _ => [4834494645699243, 0x8ae27887ad800f, 0x485a9c684f1740, 0xa0f8dac3f1e6d9, 0x3c003cca9486ba, 0xa6ee6a088b4705, 0x46f89347f60000, 341617465367453, 0x9c7884e30f8527, 0xca47006cb590c, 0x2cd403700f408f, 9017276859797653, 0x6aa43a266a9c98, 0x3315615aec5339, 0x4d28b838824380, 0x509688081046c8, 0x3e005b69846a94, 0x830e4da0c70200, 67422127]) 32 8 7)
def case149_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 20, 21, 22, 23, 0, 0, 2, 3, 4, 6, 8, 9, 10, 13, 14, 24, 2, 2], rfl⟩
def case149_root := rootAt 32538623 15734947 case149_stock 9 90 case149_bounds case149_forest #[] case149_links case149_chart
def case149_node := nodeAt 32538623 15734947 case149_stock 9 90 case149_bounds case149_forest #[] case149_links case149_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case149_roots : treeBlock 0 256 case149_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case149_nodes : treeBlock 0 90 case149_node = true := by decide +kernel
theorem case149_lower : Lower 32538623 case149_stock 15734947 10 :=
  checkedBound (bounds := case149_bounds) (count := 90) (fuel := 9) (forest := case149_forest) (moves := #[]) (links := case149_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case144_lower) case148_lower) case132_lower) case136_lower) case147_lower) case146_lower) case145_lower) case143_lower) case142_lower) case135_lower) case134_lower) case133_lower) (by intro i v hv; simp at hv) (chart := case149_chart) (by decide +kernel) (by decide +kernel) case149_roots case149_nodes
def case150_stock : List Nat := [960, 983040, 2162752, 4325504, 8651008, 31457280]
def case150_fact : Nat × List Nat × Nat × Nat := (32441280, case150_stock, 7, 14942336)
theorem case150_lower : Lower 32441280 case150_stock 14942336 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x94526020e000000, 0xa82f60000004e00, 0x18]) 5 i.val)) case132_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case151_stock : List Nat := [992, 1015808, 1081376, 2162752, 4325504, 8651008, 32505856]
def case151_fact : Nat × List Nat × Nat × Nat := (33522656, case151_stock, 8, 15990944)
def case151_bounds : BoundsList := [case150_fact]
def case151_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 18, 20, 21, 22, 23, 5, 5, 5, 5, 5, 6, 8, 9, 15, 16, 17, 19, 24, 6, 6, 6, 6], rfl⟩
def case151_root := rootAt 33522656 15990944 case151_stock 7 0 case151_bounds case2_forest #[] case2_links case151_chart
def case151_node := nodeAt 33522656 15990944 case151_stock 7 0 case151_bounds case2_forest #[] case2_links case151_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case151_roots : treeBlock 0 128 case151_root = true := by decide +kernel
theorem case151_nodes : treeBlock 0 0 case151_node = true := rfl
theorem case151_lower : Lower 33522656 case151_stock 15990944 8 :=
  checkedBound (bounds := case151_bounds) (count := 0) (fuel := 7) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case150_lower) (by intro i v hv; simp at hv) (chart := case151_chart) (by decide +kernel) (by decide +kernel) case151_roots case151_nodes
def case152_stock : List Nat := [31, 1015808, 1081345, 2162690, 4325380, 8650760, 32505856]
def case152_fact : Nat × List Nat × Nat × Nat := (33521695, case152_stock, 8, 15990787)
theorem case152_lower : Lower 33521695 case152_stock 15990787 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2948308805294a5, 0xbd6d49ca11794a5, 0x18]) 5 i.val)) case151_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case153_stock : List Nat := [30, 983040, 2162690, 4325380, 8650760, 31457280]
def case153_fact : Nat × List Nat × Nat × Nat := (32440350, case153_stock, 7, 14942210)
theorem case153_lower : Lower 32440350 case153_stock 14942210 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9408200c2000000, 0xb02f50000004e20, 0x18]) 5 i.val)) case132_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case154_stock : List Nat := [30, 960, 983040, 2162754, 4325508, 8651016, 31457280]
def case154_fact : Nat × List Nat × Nat × Nat := (32441310, case154_stock, 8, 14942338)
def case154_bounds : BoundsList := [case150_fact, case153_fact]
def case154_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 18, 21, 22, 23, 1, 1, 1, 1, 1, 1, 2, 3, 4, 6, 8, 9, 16, 17, 19, 24, 2, 2], rfl⟩
def case154_root := rootAt 32441310 14942338 case154_stock 7 0 case154_bounds case2_forest #[] case2_links case154_chart
def case154_node := nodeAt 32441310 14942338 case154_stock 7 0 case154_bounds case2_forest #[] case2_links case154_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case154_roots : treeBlock 0 128 case154_root = true := by decide +kernel
theorem case154_nodes : treeBlock 0 0 case154_node = true := rfl
theorem case154_lower : Lower 32441310 case154_stock 14942338 8 :=
  checkedBound (bounds := case154_bounds) (count := 0) (fuel := 7) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case153_lower) case150_lower) (by intro i v hv; simp at hv) (chart := case154_chart) (by decide +kernel) (by decide +kernel) case154_roots case154_nodes
def case155_stock : List Nat := [29, 950272, 1081345, 4325380, 8650760, 30408704]
def case155_fact : Nat × List Nat × Nat × Nat := (31359005, case155_stock, 7, 13893633)
theorem case155_lower : Lower 31359005 case155_stock 13893633 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x93c8208c0108421, 0xb06f4084210ce21, 0x18]) 5 i.val)) case132_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case156_stock : List Nat := [21, 672, 688128, 1081377, 4325508, 22020096]
def case156_fact : Nat × List Nat × Nat × Nat := (22708917, case156_stock, 5, 5243041)
def case156_forest : ForestFn := fun i => decodeNode 1 6 0x3a i
def case156_links : LinksFn := dagLookupLinks 0x9 0x1d 2 1 5 1 1 2
def case156_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 20, 22, 0, 0, 0, 0, 0, 0, 0, 2, 4, 9, 15, 17, 19, 24, 2, 2, 2, 2, 2], rfl⟩
def case156_root := rootAt 22708917 5243041 case156_stock 4 1 case1_bounds case156_forest #[] case156_links case156_chart
def case156_node := nodeAt 22708917 5243041 case156_stock 4 1 case1_bounds case156_forest #[] case156_links case156_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case156_roots : treeBlock 0 64 case156_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case156_nodes : treeBlock 0 1 case156_node = true := by decide +kernel
theorem case156_lower : Lower 22708917 case156_stock 5243041 5 :=
  checkedBound (bounds := case1_bounds) (count := 1) (fuel := 4) (forest := case156_forest) (moves := #[]) (links := case156_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case156_chart) (by decide +kernel) (by decide +kernel) case156_roots case156_nodes
def case157_stock : List Nat := [29, 928, 950272, 1081377, 4325508, 8651016, 30408704]
def case157_fact : Nat × List Nat × Nat × Nat := (31359933, case157_stock, 8, 13893793)
def case157_bounds : BoundsList := [case155_fact, case156_fact]
def case157_forest : ForestFn := fun i => decodeNode 1 11 0x683ca78ec348fa i
def case157_links : LinksFn := dagLookupLinks 0xa28a28301 (packDigits [0x13ca4b1d10d007d, 0x134]) 6 3 10 3 1 4
def case157_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 18, 20, 22, 23, 0, 0, 0, 0, 0, 2, 3, 4, 8, 9, 15, 17, 19, 24, 2, 2, 2], rfl⟩
def case157_root := rootAt 31359933 13893793 case157_stock 7 5 case157_bounds case157_forest #[] case157_links case157_chart
def case157_node := nodeAt 31359933 13893793 case157_stock 7 5 case157_bounds case157_forest #[] case157_links case157_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case157_roots : treeBlock 0 128 case157_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case157_nodes : treeBlock 0 5 case157_node = true := by decide +kernel
theorem case157_lower : Lower 31359933 case157_stock 13893793 8 :=
  checkedBound (bounds := case157_bounds) (count := 5) (fuel := 7) (forest := case157_forest) (moves := #[]) (links := case157_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case156_lower) case155_lower) (by intro i v hv; simp at hv) (chart := case157_chart) (by decide +kernel) (by decide +kernel) case157_roots case157_nodes
def case158_stock : List Nat := [27, 864, 884736, 1081377, 2162754, 8651016, 28311552]
def case158_fact : Nat × List Nat × Nat × Nat := (29197179, case158_stock, 8, 11796515)
theorem case158_lower : Lower 29197179 case158_stock 11796515 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x108830880941845, 0xbd4549ca0278842, 0x18]) 5 i.val)) case157_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case159_stock : List Nat := [23, 736, 753664, 1081377, 2162754, 4325508, 24117248]
def case159_fact : Nat × List Nat × Nat × Nat := (24871671, case159_stock, 7, 7340195)
def case159_bounds : BoundsList := [case139_fact]
def case159_forest : ForestFn := fun i => decodeNode 2 12 0xca10720d11ec i
def case159_links : LinksFn := dagLookupLinks 0x11834c1 0x82840e3ca086807b 5 2 10 2 1 3
def case159_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 20, 21, 22, 0, 0, 0, 0, 0, 2, 4, 6, 9, 15, 16, 17, 19, 24, 2, 2, 2], rfl⟩
def case159_root := rootAt 24871671 7340195 case159_stock 6 4 case159_bounds case159_forest #[] case159_links case159_chart
def case159_node := nodeAt 24871671 7340195 case159_stock 6 4 case159_bounds case159_forest #[] case159_links case159_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case159_roots : treeBlock 0 128 case159_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case159_nodes : treeBlock 0 4 case159_node = true := by decide +kernel
theorem case159_lower : Lower 24871671 case159_stock 7340195 7 :=
  checkedBound (bounds := case159_bounds) (count := 4) (fuel := 6) (forest := case159_forest) (moves := #[]) (links := case159_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case139_lower) (by intro i v hv; simp at hv) (chart := case159_chart) (by decide +kernel) (by decide +kernel) case159_roots case159_nodes
def case160_stock : List Nat := [864, 884736, 1081376, 2162752, 8651008, 28311552]
def case160_fact : Nat × List Nat × Nat × Nat := (29197152, case160_stock, 7, 11796512)
theorem case160_lower : Lower 29197152 case160_stock 11796512 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x93d26020a000000, 0xa82f40000004e00, 0x18]) 5 i.val)) case132_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case161_stock : List Nat := [31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 32505856]
def case161_fact : Nat × List Nat × Nat × Nat := (33522687, case161_stock, 10, 15990947)
def case161_bounds : BoundsList := [case151_fact, case152_fact, case135_fact, case154_fact, case157_fact, case158_fact, case159_fact, case160_fact, case155_fact, case144_fact, case139_fact]
def case161_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 2 then if Nat.blt j 1 then [866511781632, 1271317220865, 1691146272771, 2103463133190, 134755799041, 15055467530, 852578281996, 1265430506508, 35457349644, 433831753227, 853648424979, 1679355887638, 2098115395851, 15089028618, 433812684827, 846173779486, 1266005131295, 1679395733538, 2098155241758, 860088389130, 1264952161320, 1272405838888, 1690162508844, 1690169000458, 2102945334282, 135829540874, 15143551028, 15147733558, 423167535671, 435515759926, 1260686551606, 35545430070] else [1679443965493, 35543532597, 846253268036, 41985586244, 34510740552, 428580481076, 441465382988, 841971279950, 1266099300683, 2098249611339, 860176469556, 1265048630358, 1265055121972, 2098201379380, 136366411828, 21674082398, 8793366112, 428624521825, 842015124064, 1260774632288, 35633510496, 1679531849311, 35631613023, 434024491118, 42073470062, 34598824050, 435111015518, 441553460342, 847427872888, 1260818675317, 2098337691765, 860264549982] else if Nat.blt j 3 then [1265136710784, 1265143202398, 2098289459806, 136903282782, 21762162824, 1679621636746, 35721790602, 34659651209, 2098379050633, 41088602249, 8902430356, 34672221333, 1679653280916, 434103075993, 842140950172, 2098419480732, 2098402119316, 42162344084, 34703681700, 15380517030, 427693189286, 440578287780, 21837666952, 34722562222, 21843939504, 41165013168, 15409877172, 427712063668, 440597162157, 440519576749, 2098486005436, 453405462716] else [1679737167040, 440637801665, 1260984150724, 2098503366852, 2098494394048, 454479204544, 434219719884, 460920665292, 434228108496, 453555467472, 2098538621064, 852837421269, 1261026290392, 2517304820952, 854088630408, 2098555795677, 866796064989, 873238321378, 2521969086600, 1399944]) 32 2 21) i; (w &&& 255, w >>> 8)
def case161_links : LinksFn := edgeLookup 139 472 1144477 1912052 8 (digitFields (fun _ => [29704028750862, 7599824404811009, 851022251755032, 7323877134960384, 0x9090004020301, 846624189253647, 0x7002922010b0e, 0x450f0e00002107, 4788373307916289, 7036895909646358, 285885908983297, 5078661406771207, 0xc0d030b060505, 0x77037e000a0900, 7894540799973381, 0x341c1100150313, 0x50e4807060303, 0x68041003074717, 562984515011864, 23094106916894]) 32 7 8) (digitFields (fun j => if Nat.blt j 1 then [0xcbc31313d62460, 0xaa5a1100919800, 0x48b5af9d921a35, 0xc7c6238f9b0000, 6718017467400076, 0x5b3760312dd16d, 0x9682b92179c09b, 0x532fb4074a816f, 9249356867970766, 0xeb3a78a2c7c17, 0xcc8f251100ab82, 0x4777006229b8d8, 0xac0c43bd4e79, 0x7dcf2ab9506bbb, 0x438e5761d76a90, 0x689300c9000020, 0x545d4bb800b6a7, 0x58a89796c5b5a3, 0xd629000900bebc, 0xbbae33197e3674, 0x98006ad79e0c96, 719955369750, 0xf001000261c84, 0x7d9a69080094b2, 0xb7d2008cc17001, 8163090675825238, 0xd94228000d782b, 0x8d9da0d14c0061, 0xb178253e4f2246, 0x875e00abcf00ba, 0x7bbf150b38e691, 0xc2a0a50077c90e] else if Nat.blt j 2 then [4716126086649914, 0x57e766460ea9da, 0xde11562000e9c, 0x5ae37569b5db17, 0x2b6d3cd30d1573, 0x668ba663e42db1, 316252698287, 0xb0cd8dd02e399f, 0x4388db3523fca, 0x5cd2ad97d46e65, 0xc44d2345dc7098, 0x62236869242e71, 0xd3bea345301200, 5783153351954145, 0xa11d380090b600, 0x5f1a11cd183000, 8794756408570371, 0xb255889ac3db70, 0xaec8a84f95028b, 0x8520b1c8654e7b, 98108640401057, 7627177575076431, 5646140229260170, 0x8100000f19c453, 0xb799a93b64e590, 0x2a63460aa4e2c7, 0x958c40863499a5, 0x6f9227d4411064, 8662927652716414, 0x40c344714721dd, 0x3b733dc5c2a697, 0xe0004d67ce3f] else [0x891280329c0737, 0xb30014b083df06, 0x4bab4000579d5, 10185887]) 32 7 8)
def case161_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 18, 20, 21, 22, 23, 0, 0, 0, 2, 3, 4, 6, 8, 9, 15, 16, 17, 19, 24, 2], rfl⟩
def case161_root := rootAt 33522687 15990947 case161_stock 9 231 case161_bounds case161_forest #[] case161_links case161_chart
def case161_node := nodeAt 33522687 15990947 case161_stock 9 231 case161_bounds case161_forest #[] case161_links case161_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case161_roots : treeBlock 0 256 case161_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case161_nodes_0 : treeBlock 0 115 case161_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case161_nodes_115 : treeBlock 115 116 case161_node = true := by decide +kernel
theorem case161_nodes : treeBlock 0 231 case161_node = true := (@treeBlock_merge 0 115 116 _ case161_nodes_0 case161_nodes_115)
theorem case161_lower : Lower 33522687 case161_stock 15990947 10 :=
  checkedBound (bounds := case161_bounds) (count := 231) (fuel := 9) (forest := case161_forest) (moves := #[]) (links := case161_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case139_lower) case144_lower) case155_lower) case160_lower) case159_lower) case158_lower) case157_lower) case154_lower) case135_lower) case152_lower) case151_lower) (by intro i v hv; simp at hv) (chart := case161_chart) (by decide +kernel) (by decide +kernel) case161_roots case161_nodes
def case162_stock : List Nat := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 32505856]
def case162_fact : Nat × List Nat × Nat × Nat := (33553439, case162_stock, 10, 15996931)
theorem case162_lower : Lower 33553439 case162_stock 15996931 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x295cd6296418801, 0xbda959ca2f814a5, 0x18]) 5 i.val)) case161_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case163_stock : List Nat := [992, 31744, 1015808, 1082400, 2164800, 4329600, 8659200, 32505856]
def case163_fact : Nat × List Nat × Nat × Nat := (33554400, case163_stock, 10, 15997088)
theorem case163_lower : Lower 33554400 case163_stock 15997088 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x1cd5a989418a7, 0xbd6969ca0f88000, 0x18]) 5 i.val)) case161_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case164_stock : List Nat := [22, 704, 2114, 4228]
def case164_fact : Nat × List Nat × Nat × Nat := (23254, case164_stock, 5, 6274)
theorem case164_lower : Lower 23254 case164_stock 6274 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x80000000000000, 0x6016049c0601040, 0xe]) 5 i.val)) case35_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case165_stock : List Nat := [3, 96, 1057, 2114]
def case165_fact : Nat × List Nat × Nat × Nat := (3171, case165_stock, 5, 2083)
theorem case165_lower : Lower 3171 case165_stock 2083 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x10846108a210842, 0x884012c4250842, 0x2]) 5 i.val)) case21_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case166_stock : List Nat := [5, 160, 1057, 4228]
def case166_fact : Nat × List Nat × Nat × Nat := (5285, case166_stock, 5, 4257)
theorem case166_lower : Lower 5285 case166_stock 4257 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x84220840108421, 0x384250b02150421, 0x1]) 5 i.val)) case21_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case167_stock : List Nat := [23, 736, 1057, 2114, 4228]
def case167_fact : Nat × List Nat × Nat × Nat := (24311, case167_stock, 8, 6307)
def case167_bounds : BoundsList := [case164_fact, case165_fact, case166_fact]
def case167_forest : ForestFn := fun i => decodeNode 4 16 (packDigits [0x1210111008101f0, 0x450286040501310, 0x1329a035102a133, 0x620133613291314, 0x3819361935192c1, 0xc]) i
def case167_links : LinksFn := dagLookupLinks (packDigits [0x45e4f0783c03c01, 0x560a8cca6121904, 0xc06030180c0602c]) (packDigits [0x48201104020001f, 0x35200a840130c0, 0x34cd8c3292cc509, 0xd909353e4b0e620, 0x334141012c38464, 0x140486034180a07, 0xd4701118040a329, 0x280]) 9 4 12 5 1 5
def case167_root := rootAt 24311 6307 case167_stock 7 19 case167_bounds case167_forest #[] case167_links case136_chart
def case167_node := nodeAt 24311 6307 case167_stock 7 19 case167_bounds case167_forest #[] case167_links case136_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case167_roots : treeBlock 0 32 case167_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case167_nodes : treeBlock 0 19 case167_node = true := by decide +kernel
theorem case167_lower : Lower 24311 case167_stock 6307 8 :=
  checkedBound (bounds := case167_bounds) (count := 19) (fuel := 7) (forest := case167_forest) (moves := #[]) (links := case167_links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case166_lower) case165_lower) case164_lower) (by intro i v hv; simp at hv) (chart := case136_chart) (by decide +kernel) (by decide +kernel) case167_roots case167_nodes
def case168_stock : List Nat := [704, 67648, 135296, 720896]
def case168_fact : Nat × List Nat × Nat × Nat := (744128, case168_stock, 5, 6272)
theorem case168_lower : Lower 744128 case168_stock 6272 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x40000000000000, 0x6000b49c0034e20, 0xe]) 5 i.val)) case36_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case169_stock : List Nat := [736, 33824, 67648, 135296, 753664]
def case169_fact : Nat × List Nat × Nat × Nat := (777952, case169_stock, 7, 6304)
def case169_bounds : BoundsList := [case168_fact]
def case169_forest : ForestFn := fun i => decodeNode 2 12 0xcd10d50d207507c i
def case169_links : LinksFn := dagLookupLinks 0x315a44e1 (packDigits [0x44cd0c35107401f, 0x207083]) 5 2 10 3 1 3
def case169_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 11, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 9, 10, 14, 15, 16, 17, 19, 6, 6, 6, 6], rfl⟩
def case169_root := rootAt 777952 6304 case169_stock 6 5 case169_bounds case169_forest #[] case169_links case169_chart
def case169_node := nodeAt 777952 6304 case169_stock 6 5 case169_bounds case169_forest #[] case169_links case169_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case169_roots : treeBlock 0 32 case169_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case169_nodes : treeBlock 0 5 case169_node = true := by decide +kernel
theorem case169_lower : Lower 777952 case169_stock 6304 7 :=
  checkedBound (bounds := case169_bounds) (count := 5) (fuel := 6) (forest := case169_forest) (moves := #[]) (links := case169_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case168_lower) (by intro i v hv; simp at hv) (chart := case169_chart) (by decide +kernel) (by decide +kernel) case169_roots case169_nodes
def case170_stock : List Nat := [23, 33793, 67586, 135172, 753664]
def case170_fact : Nat × List Nat × Nat × Nat := (777239, case170_stock, 7, 6147)
theorem case170_lower : Lower 777239 case170_stock 6147 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880318c63, 0x18c6398e117b86b, 0x3]) 5 i.val)) case169_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case171_stock : List Nat := [22, 704, 67650, 135300, 720896]
def case171_fact : Nat × List Nat × Nat × Nat := (744150, case171_stock, 7, 6274)
theorem case171_lower : Lower 744150 case171_stock 6274 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x82710400000000, 0x6016049c0601040, 0xe]) 5 i.val)) case43_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case172_stock : List Nat := [96, 1056, 2112]
def case172_fact : Nat × List Nat × Nat × Nat := (3168, case172_stock, 4, 2080)
theorem case172_lower : Lower 3168 case172_stock 2080 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x280000000000000, 0x2c0a000c0]) 5 i.val)) case1_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case173_stock : List Nat := [224, 1056, 2112, 4224]
def case173_fact : Nat × List Nat × Nat × Nat := (7392, case173_stock, 5, 6304)
def case173_bounds : BoundsList := [case172_fact]
def case173_forest : ForestFn := fun i => decodeNode 1 6 0x338ce i
def case173_links : LinksFn := dagLookupLinks 0xcc61 0x593107 4 2 5 2 1 3
def case173_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 11, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 10, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def case173_root := rootAt 7392 6304 case173_stock 4 3 case173_bounds case173_forest #[] case173_links case173_chart
def case173_node := nodeAt 7392 6304 case173_stock 4 3 case173_bounds case173_forest #[] case173_links case173_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case173_roots : treeBlock 0 16 case173_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case173_nodes : treeBlock 0 3 case173_node = true := by decide +kernel
theorem case173_lower : Lower 7392 case173_stock 6304 5 :=
  checkedBound (bounds := case173_bounds) (count := 3) (fuel := 4) (forest := case173_forest) (moves := #[]) (links := case173_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case172_lower) (by intro i v hv; simp at hv) (chart := case173_chart) (by decide +kernel) (by decide +kernel) case173_roots case173_nodes
def case174_stock : List Nat := [224, 33824, 67648, 135296, 229376]
def case174_fact : Nat × List Nat × Nat × Nat := (236768, case174_stock, 6, 6304)
def case174_bounds : BoundsList := [case173_fact]
def case174_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 11, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 10, 15, 16, 17, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def case174_root := rootAt 236768 6304 case174_stock 5 0 case174_bounds case2_forest #[] case2_links case174_chart
def case174_node := nodeAt 236768 6304 case174_stock 5 0 case174_bounds case2_forest #[] case2_links case174_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case174_roots : treeBlock 0 32 case174_root = true := by decide +kernel
theorem case174_nodes : treeBlock 0 0 case174_node = true := rfl
theorem case174_lower : Lower 236768 case174_stock 6304 6 :=
  checkedBound (bounds := case174_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case173_lower) (by intro i v hv; simp at hv) (chart := case174_chart) (by decide +kernel) (by decide +kernel) case174_roots case174_nodes
def case175_stock : List Nat := [7, 224, 33825, 67650, 135300, 229376]
def case175_fact : Nat × List Nat × Nat × Nat := (236775, case175_stock, 7, 6307)
def case175_bounds : BoundsList := [case174_fact]
def case175_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 0, 0, 0, 0, 0, 0, 2, 6, 10, 15, 16, 17, 2, 2, 2, 2, 2, 2], rfl⟩
def case175_root := rootAt 236775 6307 case175_stock 6 0 case175_bounds case2_forest #[] case2_links case175_chart
def case175_node := nodeAt 236775 6307 case175_stock 6 0 case175_bounds case2_forest #[] case2_links case175_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case175_roots : treeBlock 0 64 case175_root = true := by decide +kernel
theorem case175_nodes : treeBlock 0 0 case175_node = true := rfl
theorem case175_lower : Lower 236775 case175_stock 6307 7 :=
  checkedBound (bounds := case175_bounds) (count := 0) (fuel := 6) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case174_lower) (by intro i v hv; simp at hv) (chart := case175_chart) (by decide +kernel) (by decide +kernel) case175_roots case175_nodes
def case176_stock : List Nat := [3, 96, 33825, 67650, 98304]
def case176_fact : Nat × List Nat × Nat × Nat := (101475, case176_stock, 6, 2083)
theorem case176_lower : Lower 101475 case176_stock 2083 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x13c46108a210842, 0x884012c4250a02, 0x2]) 5 i.val)) case22_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case177_stock : List Nat := [5, 160, 33825, 135300, 163840]
def case177_fact : Nat × List Nat × Nat × Nat := (169125, case177_stock, 6, 4257)
theorem case177_lower : Lower 169125 case177_stock 4257 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xbc220840108421, 0x384250b02150621, 0x1]) 5 i.val)) case22_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case178_stock : List Nat := [23, 736, 33825, 67650, 135300, 753664]
def case178_fact : Nat × List Nat × Nat × Nat := (777975, case178_stock, 10, 6307)
def case178_bounds : BoundsList := [case167_fact, case169_fact, case170_fact, case171_fact, case175_fact, case176_fact, case177_fact]
def case178_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 6 then if Nat.blt j 3 then if Nat.blt j 1 then [34363997184, 171811282946, 223359300610, 180397854725, 223371882504, 3384442672130, 3470388917250, 3521929330702, 3470405695490, 3521953702914, 3478934319123, 3521882386454, 3423190405144, 3479024990232, 6751811039260, 6777560662040, 0x92c0624c020, 6734517949442, 6777468396546, 73021042690, 3470505572392, 3573585596458, 275047317545, 56027521070, 3384627210286, 3470548300846, 103302330414, 3470556688438, 3479117276206, 6734702473274, 6777652945966, 0x9360ba4b02e] else if Nat.blt j 2 then [3384605204526, 3406077677634, 3530631741508, 3577876381766, 6773332803624, 6872259678282, 3453478283304, 6820732641358, 6872289039400, 6769218213928, 232286388264, 6734866063446, 6777816523861, 6769251768405, 0x9361564b055, 6876413616213, 0x9350a24b028, 0xc380a24d828, 129272662017, 3522306035814, 6872376344678, 34808594533, 129297822827, 3423538532459, 3427833520240, 3475078160498, 155110385771, 3419285516406, 6773613822059, 6829448407147, 0xc381ae4b06b, 3522406666341] else [275419784293, 3573963073637, 6734933197925, 6820975912037, 6777883656327, 6825128284298, 6829423263884, 6769469079694, 6872372912270, 6769485076626, 6773777399954, 6829611985042, 0x92c2498a098, 0xc3824a4d892, 0x92c19590465, 0x9361964d465, 81611776101, 120942799010, 0x94c28c130a3, 327118018722, 172507594914, 224055533738, 3522598810794, 3522607204522, 35102183594, 163952758962, 6735251919025, 69489438897, 3385147315370, 172583063738, 3526882021546, 0x92c2a9880aa] else if Nat.blt j 4 then [275687450793, 3385143132329, 3406618755268, 3428094378182, 3574123266248, 0x93032cc50ca, 6735356807370, 0xc3832a4b0ca, 3578417410256, 3505579917481, 6872656564436, 0x92c2a5904a9, 284150522025, 275796500698, 327097856218, 172729858270, 3385365420254, 3531395065054, 0x92c379880de, 0xc383780d0e6, 0xf4437b108de, 0x94c3acca8a2, 3385429119138, 3406903967982, 3428379590896, 3574408478962, 0x9303d4c50f4, 6735532968180, 0xc383d24b0f4, 3578702622970, 3505756078317, 6872942563582] else if Nat.blt j 5 then [0x92c3b5904ed, 3531145797869, 3582683066628, 3385538195618, 3480027424007, 0x92c41d88107, 0xc3841e50907, 0xf4441c0d10e, 6924633931938, 0x94c44d894a2, 0x94c4558a8a2, 6881218713762, 6735688970402, 6864539545882, 0xc384664b119, 6770076225817, 0x92c289934a2, 3574634967330, 284699209890, 3583231709478, 0x94d28990925, 3574670090402, 276144394402, 276148812801, 276157211952, 280449581361, 3523170050352, 6873223594288, 3527439840559, 0x94c4e8d313a, 6821679805743, 6924759793982] else [180395258159, 70074245442, 125904671043, 3476000145734, 6826071228742, 327805873474, 3420182298956, 276283054402, 3471738696016, 3420215903554, 0x93554cca554, 3420145340738, 3476072190296, 3428735284546, 3574764196188, 3476097356126, 6735977556318, 0x92c5798a55e, 3579061526878, 6826055205186, 0x92c5098d942, 0xc3850a4d542, 276408871937, 276417246574, 3420329149806, 3476160315758, 3630779150708, 6821982544237, 0x9345e59316d, 227640672621, 35957834108, 173405130109] else if Nat.blt j 9 then if Nat.blt j 7 then [182003463549, 3386049091969, 0x92c60588181, 134745219457, 164857162109, 233526308221, 237821282700, 3424687772029, 6736107567485, 0x92c5f40a592, 3386031268221, 3433273545110, 6873663984024, 3476224815512, 276610197916, 3575141685660, 3386179115424, 0x92c681881a0, 6736239976864, 6877972332956, 0xc386724b19c, 3626744196476, 3515083446652, 3536352772525, 285284828540, 0x92c6c5881b1, 0xc386c6509b1, 6736106557873, 6873798976892, 6873543125372, 6830861877692, 0xc386f24b1bc] else if Nat.blt j 8 then [0x92c5f19057c, 0xc385f0cd5c2, 328317590529, 173707130310, 3480840348102, 3476528604614, 3626882617804, 3575355593157, 3528069798351, 6925388166597, 3386401424385, 3523849518549, 3532447851989, 6736493480409, 0xc387664b1d9, 0xf44767109d9, 3532431076821, 122284988898, 3429418967522, 3536726841826, 3566874724821, 0xc407acd0dd5, 6775132160469, 6779427148270, 6826671788528, 6770963044821, 3528271901141, 0x9367564d5d5, 0xc427570e1d5, 3384442425813, 3425220448764, 3506837430782] else [6856907739646, 3472494459388, 3524042466812, 3420971641340, 3386620301820, 3429569951241, 3420996807177, 0x930834c920e, 6779645231625, 3528301261321, 6775295738364, 0x92c7f18a9fc, 3524126342145, 3524134752794, 6874205061658, 6874226819609, 0x94c86593219, 182683739137, 113971888676, 3575712094756, 3627271892515, 3472662256163, 3575707927083, 217093036590, 3386774707758, 3481264760366, 0x92c8b98822e, 0xc388b80a636, 6826998923811, 6831293923898, 6874243572284, 6779867529790] else if Nat.blt j 10 then [0x9368fa4b23e, 6878540128830, 0x93688e4b223, 230081749539, 3627406896129, 3530468962889, 3472804077132, 3472800633420, 6736992565840, 3481390589516, 3575879856724, 3425597936214, 3481432521302, 0x92c95988256, 3580177211990, 6775631282764, 6831465867852, 0xc389324b24c, 6822980017153, 3577713603173, 3567410809448, 0x9409ac10e68, 6775748723304, 6780043711086, 6827288351344, 6771499915880, 0x9359a24b268, 0x9429a24da68, 230291464808, 6734516916840, 6775832609404, 0x92c9f18aa7c] else if Nat.blt j 11 then [6823098229761, 0x936a0d90281, 6777465791107, 6827414180486, 6926211001345, 0x940a258d28a, 6874688181249, 0xc38a398da8e, 6771625744385, 6833298778769, 6771642544788, 6871954281108, 3528957419160, 3537544729241, 6737296151196, 3477438765726, 0xc38a798829e, 6771701221016, 6831839159960, 0xc38a964b2a5, 6737366657688, 0x92caa58daa9, 6784541581993, 6771751574168, 0x92cabd8aaaf, 0x92ca618de98, 3464646141620, 0x92da630e2b4, 0x92cae64da98, 0xc38a624de98, 6876250039960, 0x935afa4b2be] else [0x942afa4dabe, 0xc38afa4d2c2, 0xf44afb10abe, 217732919297, 0x92cb1ccd6c7, 0x934b2e4b401, 0xc38b364d401, 0x936007102ce, 0xc38b424b2d0, 0x937007102d2, 230677340161, 0xc39004ccad5]) 32 2 22) i; (w &&& 1023, w >>> 10)
def case178_links : LinksFn := edgeLookup 564 1921 1395701 608730 10 (digitFields (fun j => if Nat.blt j 1 then [24189256466432, 24249388695828, 4411016478721, 0xb0315000304, 876349426368519, 0x4e2c0d00020001, 0x24070300200402, 5348123343257647, 847736350049024, 844502273563909, 848853091751683, 846624759352833, 84214273, 0xd000303170a00, 29841433362689, 846628282433792, 0x80e0212001100, 0xb02020e04080b, 844541095907076, 0x9000a01080036, 24300958647812, 4785130524443136, 0xf0b1201000300, 7044678591711515, 6618696581380, 0x90000040f1101, 6480658992531456, 21999325810176, 7882545291067918, 6473985449859353, 69299347718657, 0xa070002030602] else if Nat.blt j 2 then [8741152276087046, 281487962276366, 0xa1b0d04350902, 7611961948898305, 570985837233951, 0x4250701140805, 0xd1c000e0000, 6597136877582, 0x4270301040002, 572880823783438, 0x26011409040207, 849922488795148, 6193553311336448, 4824794461897238, 0x3c003604050c05, 283871787356160, 329871340339200, 0xc04139b0203, 0x610008011d1700, 0x5070d0d010302, 2199342509605, 0xf1609090500, 281694590862338, 565187634207502, 0x50100360a1100, 5641705931933184, 855450128416768, 0x5280014070190, 0x8091c01010803, 9592173867761665, 7329344779322126, 5129226041099324] else [0x708010c0f0a20, 0x2b0c10020d6029, 0xc11385c200d03, 0x518132a020200, 3368194939913, 0x681d05101f0000, 0x472e010c90300a, 7207565276504105, 0x284f080603069c, 82468003722505, 0x513a0600080001, 0x5301a2f055a2a, 0xd00092d099002, 5079795786193158, 321066003345933, 0x2901814d000000, 9568414]) 32 7 8) (digitFields (fun j => if Nat.blt j 5 then if Nat.blt j 2 then if Nat.blt j 1 then [0x2626d5157622074, 0x694410011f07292, 0x7ec72171802c400, 0x99cad8f8c37b05e, 0xad57f9d03ca74b0, 0x9a064b2201e8bf, 0xa0d3b9e9822f076, 0x601a76fd816d083, 0x326310004711233, 0x4fa7f001ac1609a, 0x4c510a81e664a3d, 0x2fc1353567a8878, 0x41640808e26d50b, 0x86d02118358d000, 0x3ce912e8d63904a, 343656565309617, 0x971cd54960e6, 0x8e2a31e8001b52a, 0xac93f0029350400, 0x7f0e60000038400, 0x37c809464c72170, 0x44e5007a7b2d616, 0x3621bb31ff002ae, 0xad24b1bc038f5d8, 0xaba5aa64e800, 664105566975220, 0x1792253df07d5c2, 0x78a8e5e15e7b599, 0x5450a40e1518875, 0x940b98ac008b868, 0x4bd44458006be10, 0x5c0318ddaa2eda1] else [0x32c223591b000e6, 666607200588837, 0x868c9acc2d1b098, 0x1c13f512a811400, 0x6e4d147527a5593, 0x51c492496245954, 0x4f29776c61770c5, 0x1cd5d3b17454a45, 0x888004e61e2acda, 0x35e568d80049c00, 0x41acdb3de587c00, 0x3828b4cc0469ad2, 0x8209c0006c00, 0x73ea2874b245097, 720380398403639, 0x7c64f5916f08169, 6947202072110525, 0x2bcb3875032be2d, 0x3d1ca2801f291a9, 0x35cc85e83b0fd9b, 0x1d25b64cdb92a05, 0x8a1c8308b1895a3, 89639539155700147, 0x9c9a258aa991, 5732202465352704, 0xa9da62d4074158d, 0x280f10000026c72, 0x768d5554e444a5a, 665204939983190, 403917579104380, 0x7a8271450100133, 0x3fdd15151937dbf] else if Nat.blt j 3 then [0xb0cae4d575428fc, 0xa368c02cd42c017, 0x37d895e64432886, 0x72c1d5e400001f6, 0x835839b0358cc00, 0x3811a7a48b0013d, 59693194671598, 0xa551d000908a4cf, 0x7c00000a654010, 0xbe5a1b1ce2c0f3, 8154329784675005, 0x58257001a700265, 0x57158919a017ea1, 0x630bd118001a9e7, 0xa6d004206a61dd8, 98140275574252995, 0x9c812a21487168f, 777468683287777, 75376002269, 0x7c40558537526ae, 0x318062648669626, 0x2ca0e31c0089dc0, 0x730c1164e800018, 507149738853618, 0x3024268a4e14ea1, 0x58c19610684adcd, 0x5019b00203101dc, 0x6c8006ecf596c83, 0x9fa7d0003a0cdad, 0x49041a6ab0705e3, 0x6dc950b6b136104, 0x49e807bddd6701c] else if Nat.blt j 4 then [449020227038599, 0x3ea4370f13a6b1, 0x3c40059e9062084, 0x814cb428ad45a06, 0xc008b6ab75dc7, 0x62eb915271a9600, 0x8051e084fc2f4eb, 0x1f5809503c65cfd, 0x1be3bb42896e800, 0x2c0002f9c4220a6, 0x2046a95c0032a5f, 0x74aa7164648d25b, 0x5e12d9554ea15a3, 0x882d185426000b2, 0x9354806d8e2a619, 0x24e13908604ca46, 0x4baba31240394b3, 0x2c0001f9a2580ae, 0x3e00036c94b2c00, 0x4161c6b2c18e400, 0x86c003ccbb294f2, 0x734232d19081d61, 0xb10c824ca53d151, 0x2358ab1a2f4668a, 0xaa4009d07900011, 85985609633941041, 0x6a9618f22a54531, 0x53400a91af8b084, 652502762193144, 0x2c0140dd598c964, 0x32d8a379df0ce85, 0x8b95b2be9c724a8] else [0xd36c5340a19a, 0x5f8317f4006890f, 675221531205938, 634691594086595, 0xad43a39c8962d21, 0x33259000509dc3e, 0x39424001f49253c, 0x329849e64f804f0, 0x64a1e00000b28a3, 0x1f654045490edac, 0x2d0801c27122216, 0x514dc78d6695ad3, 785159050229761, 0xadeb700138a8ced, 0x726d612cc30021d, 325724463544589, 0x9b0753097224572, 0x4800055d9733840, 0xe400aa6ab1659c, 0x8aa8b6361f4e9e7, 96884161249596693, 0x435c8821f336c15, 0x900dc0a96c0c4a7, 0x311e811cc725577, 0x22a9e30a5389408, 0x5edeb3caaf6799d, 0x608124ec4c4a06f, 0x95d6d00014981e5, 0x4cdd2645b83519a, 0x9490c3d5a445978, 0x6f8007c5a0a0c00, 0xa82172a9410017c] else if Nat.blt j 8 then if Nat.blt j 6 then [0x31e7641c00744ba, 0x60cacab01a25484, 0x980ca57e9b09638, 631794588644010, 0x9c20a9dcaf079ba, 0xe2874d0d95767e, 0x2250c9613083c9d, 0x22a3f0f9098f4c8, 0x39c69a842b00031, 0x4ca0b2e54a33e7c, 0xb00b65fcec428ea, 0x5fa267ca3ba7621, 592205343570524, 0x948198da1153c3c, 0x2c532799b361c3d, 0xf9ae84b474fa, 0x84c302582ba7df0, 0x695d6082157a, 0x2f5473360c3ecaf, 0x3cd68235cc0f4e5, 0x28005c1ff05d46, 0x65c00a68e382409, 0x5ecb694d7d3ca1c, 0x2a5d90e94077952, 0x9ce9063834252a4, 0x1c48952d6c4ccbe, 0x3cc6640a816ad55, 0x848182c8003d4eb, 0x8500067dbd06643, 92565731479355581, 0x620c27516e740dd, 0x6d8000c8ad890cb] else if Nat.blt j 7 then [0xa115c91cde54000, 0x7d800621e1ad8f9, 0x258efa7ec23cdcb, 0x3e49e7feb432451, 87133337346889138, 0xafdda7f86b76c00, 0x168385bdec6ac43, 0x8803877a4b29a0c, 0x4c4009bdc18d04d, 0x450e14d861244f6, 0x4d8ef7e084668f9, 750429191274833, 0x18a8a6dd3c0b53f, 0xa00008f0001684c, 0x69a0e068e30003f, 0x71da517d7a8c9c7, 0x98aa5001190b0d5, 0x32d6b348d366400, 0x23969889dc82c00, 0x4d01271e43a443, 0x625a85d42a568c2, 0x1f400460a558858, 0x619c072287b3115, 0x275298cd1c0000d, 0x27db6ad9cf2a1ce, 0x369f2986ce3b050, 0x99cee088b04b5fd, 0x3c15baecd30005d, 0x2f094074a868599, 0x494346910b3d4b7, 0xc90d0571e550, 0x6f5a88287061473] else [0x19a846800061467, 0x5fdf89fd7e19d17, 0x1ee0d58df72f2ac, 0x7bc004cc1435c77, 294962432311611, 0x80ab0a9ed7e52c, 402920583203, 24963708326355, 0x4c12e341d64e571, 0x63000c19645c, 0x3cd720249b00204, 0x22dc263d76001bb, 0x3f8f315d3520d36, 0x775d791cb50c055, 0x661042e0c024000, 0x19e92454b80da59, 0x99aa60021c6414c, 0x1dcc94a88d61a9e, 0x955da9ce0c550a7, 0x2a2b000a37a000, 0x860320022da0871, 0x4782b1a01648cb7, 0xa08993f47ba2077, 0x53a03aa1954f4b0, 0x1818f8c83b61178, 0x7f3592906c06, 0x1a153520b843e8c, 0x881b4474002f97a, 0x1b89282829525f9, 0xac3b0990756a, 0x1d11e4de559d517, 0x7786d002011521c] else if Nat.blt j 9 then [505119368225891, 0x9f57c6e11ca1, 0x5368b498004391a, 90699283896996078, 2630959542272, 0x91824138e8990c0, 0x78275886d44f908, 0x6689e7ddb5b5c00, 0x3e64a740001e19b, 0x50dba2b9c637236, 0x574563b4ce0014c, 0x7cc000d4f49a42d, 0x7bcbf17158651d5, 0x33d25781c9921f4, 0x391bc5982e39e44, 0x83e8e4584202144, 0x2dabf01d8390671, 0x3759bb22637981a, 0xb05e2604f78791e, 0x9200eac0fb529a9, 0x33e982e87334000, 0x2699a55ead97810, 0xb8a441d38579f4, 0x335a71c804499ca, 778658500442628, 0x40054794a4604a2, 0x85230ab5e103d09, 0x6d0d80004f2306e, 0x5c0532d0005f66b, 0x50c0088d0697ebc, 0x404dd0f4765c622, 0x678c90000d2a800] else if Nat.blt j 10 then [0xdd4684432b2580, 0x9bd9f8262c2dc00, 0x8dcce4ae172cc5a, 0x34487810b15a000, 0xa4d422d9859a8b2, 0x860000385b54d1a, 0x4e0c64dc878fc2b, 0x5041281e39b1d16, 0x98d740b1d0ae0ac, 0x7b9050b00000294, 0x2cf88e8ce4da78, 0xa59b35950e194c1, 0x238d93d90397518, 0x314692c95259643, 0x3973b56d86a00c, 0x2d4a6439be1d400, 0x67ab86b93600110, 0x70e00175df3f573, 0x4fdb87518c0ec09, 0x5b88fa65940002f, 0x658796120e7615f, 0x25c788a039001e4, 0x2ecea002309bda4, 0x5e1e9399600159, 0x6e4915680011dce, 0x16d909b8e43a068, 0x389d6154f71601f, 0x820b60010b46235, 634506368370065, 0x6c1952d517000b9, 82208373755400342, 0x9e672766c502829] else [0]) 32 6 10)
def case178_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 0, 0, 0, 0, 0, 0, 2, 4, 6, 9, 10, 14, 15, 16, 17, 19, 2, 2], rfl⟩
def case178_root := rootAt 777975 6307 case178_stock 9 728 case178_bounds case178_forest #[] case178_links case178_chart
def case178_node := nodeAt 777975 6307 case178_stock 9 728 case178_bounds case178_forest #[] case178_links case178_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_roots : treeBlock 0 64 case178_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_nodes_0 : treeBlock 0 91 case178_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_nodes_91 : treeBlock 91 91 case178_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_nodes_182 : treeBlock 182 91 case178_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_nodes_273 : treeBlock 273 91 case178_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_nodes_364 : treeBlock 364 91 case178_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_nodes_455 : treeBlock 455 91 case178_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_nodes_546 : treeBlock 546 91 case178_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case178_nodes_637 : treeBlock 637 91 case178_node = true := by decide +kernel
theorem case178_nodes : treeBlock 0 728 case178_node = true := (@treeBlock_merge 0 364 364 _ (@treeBlock_merge 0 182 182 _ (@treeBlock_merge 0 91 91 _ case178_nodes_0 case178_nodes_91) (@treeBlock_merge 182 91 91 _ case178_nodes_182 case178_nodes_273)) (@treeBlock_merge 364 182 182 _ (@treeBlock_merge 364 91 91 _ case178_nodes_364 case178_nodes_455) (@treeBlock_merge 546 91 91 _ case178_nodes_546 case178_nodes_637)))
theorem case178_lower : Lower 777975 case178_stock 6307 10 :=
  checkedBound (bounds := case178_bounds) (count := 728) (fuel := 9) (forest := case178_forest) (moves := #[]) (links := case178_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case177_lower) case176_lower) case175_lower) case171_lower) case170_lower) case169_lower) case167_lower) (by intro i v hv; simp at hv) (chart := case178_chart) (by decide +kernel) (by decide +kernel) case178_roots case178_nodes
def case179_stock : List Nat := [23, 23552, 33825, 67650, 135300, 753664]
def case179_fact : Nat × List Nat × Nat × Nat := (777975, case179_stock, 10, 6307)
theorem case179_lower : Lower 777975 case179_stock 6307 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x299c36296418801, 0x18c6398e2f82467, 0x3]) 5 i.val)) case178_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case180_stock : List Nat := [736, 23552, 33825, 67650, 135300, 753664]
def case180_fact : Nat × List Nat × Nat × Nat := (777975, case180_stock, 10, 6307)
theorem case180_lower : Lower 777975 case180_stock 6307 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9c35a989198a7, 0x18c6398e0f89061, 0x3]) 5 i.val)) case178_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case181_stock : List Nat := [320, 67648, 270592, 327680]
def case181_fact : Nat × List Nat × Nat × Nat := (338240, case181_stock, 5, 264192)
theorem case181_lower : Lower 338240 case181_stock 264192 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x20000000080012, 0x2c00680c0]) 5 i.val)) case4_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case182_stock : List Nat := [135168, 270336, 393216]
def case182_fact : Nat × List Nat × Nat × Nat := (405504, case182_stock, 4, 266240)
theorem case182_lower : Lower 405504 case182_stock 266240 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x900000000000000, 0x300d00220]) 5 i.val)) case1_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case183_stock : List Nat := [448, 67648, 135296, 270592, 458752]
def case183_fact : Nat × List Nat × Nat × Nat := (473536, case183_stock, 6, 268416)
def case183_bounds : BoundsList := [case181_fact, case182_fact]
def case183_root := rootAt 473536 268416 case183_stock 5 0 case183_bounds case2_forest #[] case2_links case102_chart
def case183_node := nodeAt 473536 268416 case183_stock 5 0 case183_bounds case2_forest #[] case2_links case102_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case183_roots : treeBlock 0 32 case183_root = true := by decide +kernel
theorem case183_nodes : treeBlock 0 0 case183_node = true := rfl
theorem case183_lower : Lower 473536 case183_stock 268416 6 :=
  checkedBound (bounds := case183_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case182_lower) case181_lower) (by intro i v hv; simp at hv) (chart := case102_chart) (by decide +kernel) (by decide +kernel) case183_roots case183_nodes
def case184_stock : List Nat := [14, 67586, 135172, 270344, 458752]
def case184_fact : Nat × List Nat × Nat × Nat := (473102, case184_stock, 6, 268290)
theorem case184_lower : Lower 473102 case184_stock 268290 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x600030880000000, 0x4a11001ab]) 5 i.val)) case183_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case185_stock : List Nat := [14, 448, 2114, 4228, 8456]
def case185_fact : Nat × List Nat × Nat × Nat := (14798, case185_stock, 5, 6274)
def case185_root := rootAt 14798 6274 case185_stock 4 1 case1_bounds case35_forest #[] case35_links case119_chart
def case185_node := nodeAt 14798 6274 case185_stock 4 1 case1_bounds case35_forest #[] case35_links case119_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case185_roots : treeBlock 0 32 case185_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case185_nodes : treeBlock 0 1 case185_node = true := by decide +kernel
theorem case185_lower : Lower 14798 case185_stock 6274 5 :=
  checkedBound (bounds := case1_bounds) (count := 1) (fuel := 4) (forest := case35_forest) (moves := #[]) (links := case35_links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (chart := case119_chart) (by decide +kernel) (by decide +kernel) case185_roots case185_nodes
def case186_stock : List Nat := [12, 135172, 270344, 393216]
def case186_fact : Nat × List Nat × Nat × Nat := (405516, case186_stock, 5, 266240)
theorem case186_lower : Lower 405516 case186_stock 266240 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xc000000088012, 0x300068040]) 5 i.val)) case4_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case187_stock : List Nat := [12, 384, 135300, 270600, 393216]
def case187_fact : Nat × List Nat × Nat × Nat := (405900, case187_stock, 5, 266368)
theorem case187_lower : Lower 405900 case187_stock 266368 5 :=
  inheritedLower (cut := 405516) (by decide +kernel) (by decide +kernel) (by decide +kernel) case186_lower
def case188_stock : List Nat := [10, 320, 67650, 270600, 327680]
def case188_fact : Nat × List Nat × Nat × Nat := (338250, case188_stock, 5, 264194)
theorem case188_lower : Lower 338250 case188_stock 264194 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x30800041800, 0x4a00001ab]) 5 i.val)) case187_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case189_stock : List Nat := [67584, 270336, 327680]
def case189_fact : Nat × List Nat × Nat × Nat := (337920, case189_stock, 4, 264192)
theorem case189_lower : Lower 337920 case189_stock 264192 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x900000000000000, 0x2c0d00200]) 5 i.val)) case1_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case190_stock : List Nat := [14, 448, 67650, 135300, 270600, 458752]
def case190_fact : Nat × List Nat × Nat × Nat := (473550, case190_stock, 8, 268418)
def case190_bounds : BoundsList := [case183_fact, case184_fact, case185_fact, case187_fact, case188_fact, case181_fact, case186_fact, case189_fact, case182_fact]
def case190_forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0x40a02036040bc0, 0xa06037030e01336, 0x1c240a8701e1c0, 0x340a8692c1cca87, 0xa860283c0d8601c, 0x63618ca1233618c, 0x5c0a9603b030e06, 0x71a01c640d9601c, 0x32858ca19028640, 0x5a4b1e32a78079e, 0xe1663658cd9632a, 0x1c9c072603f030, 0x9a4da70289d8aa8, 0xdae32898072c034, 0x634c590a63349a4, 0xc429a50a6]) i
def case190_links : LinksFn := edgeLookup 25 85 1876180 1994084 6 (digitFields (fun _ => [6764195634840344, 0x240c01f0a00208, 6834602706469632, 67]) 32 8 7) (digitFields (fun _ => [0x60a069c95d0a1e9, 0xa0002b01790e993, 0x64d8c001abe5080, 0x1892c080375624e, 0x6ca61f2d4c5a22c, 0xc11ba0b52a136cc, 0x85cae9c84a9c6e1, 0xb73bc03e2303410, 665442181]) 32 10 6)
def case190_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 11, 12, 18, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6, 8, 13, 16, 17, 2, 2, 2, 2, 2], rfl⟩
def case190_root := rootAt 473550 268418 case190_stock 7 52 case190_bounds case190_forest #[] case190_links case190_chart
def case190_node := nodeAt 473550 268418 case190_stock 7 52 case190_bounds case190_forest #[] case190_links case190_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case190_roots : treeBlock 0 64 case190_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case190_nodes : treeBlock 0 52 case190_node = true := by decide +kernel
theorem case190_lower : Lower 473550 case190_stock 268418 8 :=
  checkedBound (bounds := case190_bounds) (count := 52) (fuel := 7) (forest := case190_forest) (moves := #[]) (links := case190_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case182_lower) case189_lower) case186_lower) case181_lower) case188_lower) case187_lower) case185_lower) case184_lower) case183_lower) (by intro i v hv; simp at hv) (chart := case190_chart) (by decide +kernel) (by decide +kernel) case190_roots case190_nodes
def case191_stock : List Nat := [416, 33824, 135296, 270592, 425984]
def case191_fact : Nat × List Nat × Nat × Nat := (439712, case191_stock, 6, 266400)
def case191_bounds : BoundsList := [case182_fact]
def case191_forest : ForestFn := fun i => decodeNode 1 6 0x87a i
def case191_links : LinksFn := dagLookupLinks 0x119 0x181d 3 1 5 1 1 2
def case191_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 12, 18, 5, 5, 5, 5, 5, 5, 5, 5, 8, 10, 13, 15, 17, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def case191_root := rootAt 439712 266400 case191_stock 5 2 case191_bounds case191_forest #[] case191_links case191_chart
def case191_node := nodeAt 439712 266400 case191_stock 5 2 case191_bounds case191_forest #[] case191_links case191_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case191_roots : treeBlock 0 32 case191_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case191_nodes : treeBlock 0 2 case191_node = true := by decide +kernel
theorem case191_lower : Lower 439712 case191_stock 266400 6 :=
  checkedBound (bounds := case191_bounds) (count := 2) (fuel := 5) (forest := case191_forest) (moves := #[]) (links := case191_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case182_lower) (by intro i v hv; simp at hv) (chart := case191_chart) (by decide +kernel) (by decide +kernel) case191_roots case191_nodes
def case192_stock : List Nat := [480, 33824, 67648, 135296, 270592, 491520]
def case192_fact : Nat × List Nat × Nat × Nat := (507360, case192_stock, 7, 268448)
def case192_bounds : BoundsList := [case183_fact, case191_fact]
def case192_root := rootAt 507360 268448 case192_stock 6 0 case192_bounds case2_forest #[] case2_links case104_chart
def case192_node := nodeAt 507360 268448 case192_stock 6 0 case192_bounds case2_forest #[] case2_links case104_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case192_roots : treeBlock 0 64 case192_root = true := by decide +kernel
theorem case192_nodes : treeBlock 0 0 case192_node = true := rfl
theorem case192_lower : Lower 507360 case192_stock 268448 7 :=
  checkedBound (bounds := case192_bounds) (count := 0) (fuel := 6) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case191_lower) case183_lower) (by intro i v hv; simp at hv) (chart := case104_chart) (by decide +kernel) (by decide +kernel) case192_roots case192_nodes
def case193_stock : List Nat := [15, 33793, 67586, 135172, 270344, 491520]
def case193_fact : Nat × List Nat × Nat × Nat := (506895, case193_stock, 7, 268291)
theorem case193_lower : Lower 506895 case193_stock 268291 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880421084, 0x2108424a11791ab, 0x4]) 5 i.val)) case192_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case194_stock : List Nat := [7, 224, 1057, 2114, 4228]
def case194_fact : Nat × List Nat × Nat × Nat := (7399, case194_stock, 6, 6307)
def case194_root := rootAt 7399 6307 case194_stock 5 0 case174_bounds case2_forest #[] case2_links case86_chart
def case194_node := nodeAt 7399 6307 case194_stock 5 0 case174_bounds case2_forest #[] case2_links case86_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case194_roots : treeBlock 0 32 case194_root = true := by decide +kernel
theorem case194_nodes : treeBlock 0 0 case194_node = true := rfl
theorem case194_lower : Lower 7399 case194_stock 6307 6 :=
  checkedBound (bounds := case174_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case173_lower) (by intro i v hv; simp at hv) (chart := case86_chart) (by decide +kernel) (by decide +kernel) case194_roots case194_nodes
def case195_stock : List Nat := [15, 480, 1057, 2114, 4228, 8456]
def case195_fact : Nat × List Nat × Nat × Nat := (15855, case195_stock, 7, 6307)
def case195_bounds : BoundsList := [case194_fact]
def case195_root := rootAt 15855 6307 case195_stock 6 1 case195_bounds case120_forest #[] case120_links case87_chart
def case195_node := nodeAt 15855 6307 case195_stock 6 1 case195_bounds case120_forest #[] case120_links case87_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case195_roots : treeBlock 0 64 case195_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case195_nodes : treeBlock 0 1 case195_node = true := by decide +kernel
theorem case195_lower : Lower 15855 case195_stock 6307 7 :=
  checkedBound (bounds := case195_bounds) (count := 1) (fuel := 6) (forest := case120_forest) (moves := #[]) (links := case120_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case194_lower) (by intro i v hv; simp at hv) (chart := case87_chart) (by decide +kernel) (by decide +kernel) case195_roots case195_nodes
def case196_stock : List Nat := [13, 416, 33825, 135300, 270600, 425984]
def case196_fact : Nat × List Nat × Nat × Nat := (439725, case196_stock, 7, 266401)
def case196_bounds : BoundsList := [case191_fact]
def case196_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 7, 12, 18, 0, 0, 0, 0, 0, 0, 0, 2, 3, 8, 10, 13, 15, 17, 2, 2, 2, 2, 2], rfl⟩
def case196_root := rootAt 439725 266401 case196_stock 6 0 case196_bounds case2_forest #[] case2_links case196_chart
def case196_node := nodeAt 439725 266401 case196_stock 6 0 case196_bounds case2_forest #[] case2_links case196_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case196_roots : treeBlock 0 64 case196_root = true := by decide +kernel
theorem case196_nodes : treeBlock 0 0 case196_node = true := rfl
theorem case196_lower : Lower 439725 case196_stock 266401 7 :=
  checkedBound (bounds := case196_bounds) (count := 0) (fuel := 6) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case191_lower) (by intro i v hv; simp at hv) (chart := case196_chart) (by decide +kernel) (by decide +kernel) case196_roots case196_nodes
def case197_stock : List Nat := [11, 352, 33825, 67650, 270600, 360448]
def case197_fact : Nat × List Nat × Nat × Nat := (372075, case197_stock, 7, 264227)
theorem case197_lower : Lower 372075 case197_stock 264227 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x128430880241845, 0x1084214a02789ab, 0x2]) 5 i.val)) case196_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case198_stock : List Nat := [7, 33793, 67586, 135172, 229376]
def case198_fact : Nat × List Nat × Nat × Nat := (236551, case198_stock, 6, 6147)
theorem case198_lower : Lower 236551 case198_stock 6147 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628630880318c63, 0x18c6318e1178c6b, 0x3]) 5 i.val)) case174_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case199_stock : List Nat := [11, 33793, 67586, 270344, 360448]
def case199_fact : Nat × List Nat × Nat × Nat := (371723, case199_stock, 6, 264195)
theorem case199_lower : Lower 371723 case199_stock 264195 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x128430880210842, 0x1084214a02789ab, 0x2]) 5 i.val)) case191_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case200_stock : List Nat := [352, 33824, 67648, 270592, 360448]
def case200_fact : Nat × List Nat × Nat × Nat := (372064, case200_stock, 6, 264224)
theorem case200_lower : Lower 372064 case200_stock 264224 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x93c06020a000000, 0x2c0d50200]) 5 i.val)) case10_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case201_stock : List Nat := [13, 33793, 135172, 270344, 425984]
def case201_fact : Nat × List Nat × Nat × Nat := (439309, case201_stock, 6, 266241)
theorem case201_lower : Lower 439309 case201_stock 266241 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x93c2208c0108421, 0x84210b02d50621, 0x1]) 5 i.val)) case10_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case202_stock : List Nat := [15, 480, 33825, 67650, 135300, 270600, 491520]
def case202_fact : Nat × List Nat × Nat × Nat := (507375, case202_stock, 10, 268451)
def case202_bounds : BoundsList := [case190_fact, case192_fact, case193_fact, case106_fact, case195_fact, case196_fact, case197_fact, case175_fact, case176_fact, case177_fact, case194_fact, case198_fact, case174_fact, case199_fact, case200_fact, case201_fact, case191_fact, case184_fact, case183_fact]
def case202_forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 13 then if Nat.blt j 6 then if Nat.blt j 3 then if Nat.blt j 1 then [274894878720, 996465983490, 1821099794436, 0x61c00201b002, 2199174285313, 0x61c00a00400a, 27075624964105, 0x7a20091a0809, 2199308505089, 0x61c012004012, 27075759181841, 0x7a20111a0811, 2199442724865, 2199459545114, 1374876229657, 29000040292377, 1855979606017, 2268298035234, 1375010324516, 54563870187556, 28244394434593, 54632544059433, 81433136861217, 0x7a202161c021, 2199845447681, 997271289906, 0x61c03201b032, 1787629277233, 27797852037169, 28622485848122, 0x7a20311a1031, 27076530931713] else if Nat.blt j 2 then [28657080420415, 2267767513151, 997573279812, 1444249968710, 27763893395528, 80952754806856, 619767242820, 0xf04d00e04e, 27076765712464, 27420364695629, 80677960745037, 1822213390413, 27420212203588, 27832530583642, 54564809662556, 54186451468356, 54564895150148, 80987048992836, 2302127251524, 27075492315238, 27797051523176, 1857222738026, 28657806590059, 28243729719402, 54633881485424, 53877955215473, 81434462210160, 0x7a2070621070, 2269774481409, 28656046579833, 27421151727740, 28177101045886] else [27352517660796, 54187390992508, 54221750771844, 80678749317244, 28690406318204, 54565599793153, 55046639304844, 54632008786059, 0x61c091314090, 0x7a20904a1090, 80679170301953, 80985928114325, 0x7a20984a1098, 81435185229825, 81054647591067, 0x61c0014a1801, 0x6218017a20a0, 3813938962433, 277646164132, 586883874982, 1823836053672, 27765537616037, 27834292215973, 28246477988013, 54634753900720, 586873421989, 277914689716, 1824102891702, 27834493542581, 80679769546938, 27765841178805, 0x61c0b531b0b5] else if Nat.blt j 4 then [278116040884, 2270769037505, 54566554542276, 28178325741748, 54978602993844, 27766074486986, 28040989094090, 55047327170762, 81435603083472, 621234757812, 278451511508, 1377996718294, 1824641360086, 80680341577941, 27766378049749, 0x61c0d531b0d5, 278652911828, 28247481491682, 2271305908449, 54567124967654, 28178896167124, 54979492159722, 54979139864788, 54635977093358, 55047864041710, 81436139954418, 655594496212, 2203167359222, 2615470588151, 27766795854074, 29003749654780, 1445865349366] else if Nat.blt j 5 then [554067693824, 1378718114050, 54155261092097, 27354649960705, 80681113305352, 0x61c10819b108, 54155462443264, 0x61c10d49610e, 28179567350016, 55048599060753, 0x61c11549a100, 0x7a21004a1100, 279592411300, 0xf11b01411a, 53880819327259, 966887821594, 53880802595098, 588834758938, 27767584436516, 53881020719396, 28248608694567, 54636884607274, 0x61c124496124, 623558873369, 279995064623, 1448226115889, 417501077812, 27836506775860, 80681785950513, 1379674468655, 27080558985531, 1792059978031] else [27768055771439, 80681752441135, 1482189553967, 1825782235462, 80682170298696, 1860146676040, 1379976384844, 967693152588, 27768240251212, 27081144619346, 80682339598674, 53881641453900, 1894506414412, 54569071124826, 27837244961049, 80682522620253, 28179706265949, 27081413056866, 80682639991140, 27837328849250, 27390752891240, 27871690162536, 80682792583522, 80682608056674, 80716966185328, 27081699864857, 27081733390707, 80682926801269, 28249930942835, 54191534965107, 53880790565235, 0x61c17e31017e] else if Nat.blt j 9 then if Nat.blt j 7 then [54636701636889, 53882547450242, 0x61c182314982, 80681383344409, 81059343614344, 1823824003353, 1793367085452, 54569926762893, 28181714739596, 54982344239500, 28662667282828, 54982228418966, 27769530593688, 0x61c19831b198, 54570196799884, 0x7a218c4a118c, 1381385744548, 80683695448482, 54639048917409, 2236140863909, 27391826633128, 0x7a21a81a11a8, 282075467940, 1793937410477, 625739932077, 1862690464178, 27391977628081, 0x61c1b14961b1, 2274940266925, 27770102542765, 54192508043693, 2304861938093] else if Nat.blt j 8 then [54983099285952, 27078230147520, 27838989836740, 28251293049285, 54639568961992, 27387469349316, 54571000533452, 0x61c1cf3201cc, 54571069215180, 0x7a21cc4a11cc, 28595172520100, 80684569387478, 0x61c1d631b1d6, 28624416752085, 55052286955996, 28658781266396, 1794776371680, 27770738500066, 27770807185888, 28664076542437, 53884124479976, 54571320822240, 1382660813292, 80684921762284, 54605683737068, 28693141004768, 81372252340724, 54571706699940, 55052746211832, 54634743472631, 54978336080380, 54571837798910] else [53884627827198, 54193870193154, 54228229931524, 54640546791942, 54674904932872, 0x61c20b4961fe, 0x61c1fe49b9fe, 0x61c9fe312a0e, 53884948189348, 54572142905873, 80685591278100, 54606505820692, 0x7a2211321211, 0x7a221b4960a4, 0x7a221d49a8a4, 81435336224932, 28184129180192, 0x7a2220321220, 0x61c0a44a18a4, 4088816869540, 284155724328, 1383667417642, 0xf22d01422c, 53885416284717, 971484779052, 53885399552556, 1418031882796, 1830345613878, 28184263373353, 80686230360634, 27772283630121, 0x61c22931b229] else if Nat.blt j 11 then if Nat.blt j 10 then [971753163304, 1384103559746, 28184699552324, 28184682801730, 28253406978632, 54641682891338, 2208710115906, 28184900813390, 0x61c24e19b24e, 28184968041025, 27085157540435, 28185036694102, 28631345791574, 1865545810497, 0x61c25b31b25b, 54573451579969, 0x7a22414a1241, 1796957311528, 1384673985124, 28185253227108, 1247303783016, 28253977404008, 54642253316716, 2209280541284, 0x61c270004270, 28185504911971, 27085727965811, 28631914619510, 1866049127011, 54642605638266, 0x61c27919827c, 54573988450915] else [0x7a22634a1263, 1385177324072, 54986386047620, 1797561410179, 54986471506563, 81786966794883, 2278698314280, 27773657760398, 54574236934798, 28186043261581, 28186076881549, 80687775416982, 27773827134101, 80687758684821, 28220307128981, 28632620860062, 54986538619533, 55055262794402, 81443538707108, 1864694899341, 1798131761832, 28598715638442, 80688159711916, 0x61c2ac31b2ac, 2242647245480, 28186563355314, 80688277205684, 28220927886004, 55055878853298, 2277011759794, 27774429446844, 561550258876] else if Nat.blt j 12 then [1386200752832, 54162743730879, 1386136838847, 1386318172870, 974034940614, 27774582039238, 27087486407372, 80688681386700, 53887983241926, 1420499731142, 54575411339988, 630672433852, 1455306105560, 27396910129879, 0x61c2d74962d7, 2279486892732, 974437589728, 27430816924384, 28187402257124, 27775135781564, 54197054669500, 1867961705148, 28256237601516, 0x61c2eb4962eb, 0x7a22bc31aabc, 28187652397608, 54575949783796, 54988249891571, 27084739707635, 27844190774010, 28256493986555, 54644769899262] else [27840655508218, 27775605465858, 28256644981508, 28600227185411, 80689704813320, 28668946662152, 54164035576588, 80964465332994, 81445504795408, 28184254489346, 631712600852, 288148792085, 1456379843351, 425654805274, 27844660503322, 80689939677975, 1387828196117, 27088712712993, 1800213705493, 27776209498901, 80689906168597, 1490695602965, 27432293368620, 28257363252014, 0x61c32e49632e, 1491210969876, 27089249542963, 27467176305461, 27089316696883, 53889912597305, 53889811962675, 54267772232510] else if Nat.blt j 20 then if Nat.blt j 16 then if Nat.blt j 14 then [27261252756275, 28256930196275, 27776695968580, 53890130682694, 27811058901830, 53890097197892, 0x61c344314b44, 53890283275028, 54267253736271, 28257985606420, 54199588029267, 54679570596691, 0x61c359496314, 0x61c31449bb14, 28670468663848, 54577728168798, 28258220507997, 54646497952610, 55058752455521, 81447028368230, 28252973966173, 54646665773930, 28630929490795, 0x7a236e02136e, 2282525168168, 27777484518257, 54200091345777, 28699650564977, 81378761900920, 54578216260136, 55059255772028, 54641253032827] else if Nat.blt j 15 then [54984845640576, 28293130730370, 53891138954116, 54200379753350, 54234739491720, 54647056352138, 54681414493068, 0x61c38f496382, 0x61c38249bb82, 0x61cb82312b92, 53891457749544, 54578652466069, 80692102411160, 54613015380888, 0x7a2395321395, 0x7a239f496228, 0x7a23a149aa28, 81441845785128, 28190640313252, 0x7a23a43213a4, 0x61c2284a1a28, 4226255823400, 290665284524, 1458929984429, 27091294806960, 80692488262575, 1836853554093, 1390344778669, 27778658972589, 0x61c3ad31b3ad, 2215079087020, 28259777528766] else [2283804935102, 54579405890498, 28637719471037, 54579491378109, 0x7a23bd4a13bd, 2215313970092, 54648291476428, 2284039816140, 54579640771536, 28637954352075, 54579726259147, 0x7a23cb4a13cb, 1390915132332, 2215565673434, 1390982357977, 29016146420697, 291537740716, 1459785581538, 27848064689124, 669499614178, 2215800554472, 291705512929, 635319632876, 27092318245868, 669667386348, 291839734763, 601077351411, 27367380679659, 291940422635, 27092569875449, 0xebf93103fb, 1494301107193] else if Nat.blt j 18 then if Nat.blt j 17 then [27092303037440, 80693880726530, 27470260138987, 80693964657643, 53892898970603, 0xebe14963eb, 1391787619340, 28261087749132, 54649366856720, 0xf3e161c40c, 601630983188, 1391955391508, 28261222007831, 0x61c41431b414, 292544402401, 0xec1d00e41d, 27093207460833, 0x61c42131b421, 292678644705, 292712170533, 0xf427008c27, 80694503080999, 27093274545189, 28261507197989, 1906451792933, 54581284938802, 27093544510433, 27437141912629, 53894140507189, 27470097138741, 27848051106876, 27882409223230] else [28260367942720, 27403000259650, 1461448164418, 80695006397509, 0x61c442194c42, 54581704375265, 0x61c44d3103e1, 0x61c44f314be1, 54648647013345, 0x61c45201b452, 80693328722913, 0xebac61c3e1, 980745851992, 1805381092442, 27094133351513, 0xf45f194458, 27781477545055, 54650760922207, 27815691011167, 28674679770200, 55062958810216, 81451239449706, 0xf3ac7a2458, 0xf46f01446e, 27781744407663, 27781779534959, 54651029357679, 1462140781679, 2286768153720, 28194212258938, 54582543209582, 54582576813166] else if Nat.blt j 19 then [54582611940462, 81451610123374, 1871204459630, 27094918685830, 27404157904007, 54170375767174, 27095019424684, 0xf48f19448d, 53895650456719, 27816580203663, 28194666845325, 0x7a248d32148d, 294624826284, 981821113498, 1394203444380, 27782516108444, 981953787036, 27782467331228, 80696600233124, 0x61c49c194c9c, 1806721674393, 0xf49931a4a9, 54583331759276, 294993896601, 982222146735, 982255703215, 1463224954031, 27404828976303, 80696783254703, 1840819324079, 27783019500697, 28195371394201] else [27783088106649, 27783121663129, 27816776803523, 28675771835590, 53895818200264, 54583014542489, 28264307471564, 0x61c4cc4964cc, 0x7a249931ac99, 27783388601260, 54584002847956, 54996302955731, 27091249267923, 27783524365530, 0x61c4da31b4da, 0xfcdf1943ac, 27096430191839, 0x61c4e119b4e1, 28196008951007, 53897126825183, 0x61c4e731b4e7, 27096598009055, 27405835625707, 1876617180383, 27096663516400, 53897328149743, 27818222773491, 28298992272623, 53896994202872, 0x61c4fa3104fa, 54274951304415, 0x61c4ff31b4df] else if Nat.blt j 23 then if Nat.blt j 21 then [80697590136031, 27812805330143, 28196545893636, 54584860087556, 0x7a25044a1504, 27406372524972, 28231006266636, 28196713665803, 55065963504911, 0x7a250b4a150b, 27784497443756, 2289605151660, 81454443898136, 28671800386839, 1396351046940, 27406657692956, 28196998825248, 27784732275996, 28196931718428, 27097586316582, 27853502082342, 80698779743526, 28231296206118, 54207255217436, 0x7a251c32151c, 54997913574316, 53891845195059, 0x7a2536321536, 54585698896812, 55066738410810, 0x7a25394a1539, 54585799562156] else if Nat.blt j 22 then [55066839074112, 0x7a253f4a153f, 54998217087916, 54613399700805, 0x7a25484a1548, 54173684052908, 2290512696236, 53898838099278, 54586034441549, 80699517941074, 54620397356370, 0x7a254d32154d, 81386831748012, 0x7a255b4963ac, 0x7a255d49abac, 81448355345324, 55067388024160, 81482718258528, 0x7a23ac61c3ac, 298081056768, 1809926145384, 28610522097002, 985376263527, 2222328513902, 28610656290160, 1397793908077, 28610607555949, 55411203507574, 985577592167, 2222529840506, 28610857592188, 985678374265] else [28610808857977, 55411404834178, 1398095801703, 1810429461894, 28611010209157, 55411606160778, 298718414183, 1398263549325, 1467016627597, 27099381478801, 27374328042897, 27786678482321, 54243577890193, 80700576478609, 0x61c59149b591, 1466949520781, 1810551645600, 27786878236066, 27855582438818, 27786946917794, 54656179963298, 81044460627362, 1844912965026, 27787079562637, 2291583290765, 28267547043250, 28679865451956, 53899913438646, 54175529547149, 54587879986573, 81009748567437, 81456425186701] else if Nat.blt j 25 then if Nat.blt j 24 then [0x62158d61c58d, 1431960167821, 28612067173828, 55412663125446, 1811553539431, 2223873566154, 29024466372044, 81388710766030, 2224004640103, 2636323096018, 28612283704788, 55412881229270, 299993531751, 609231152602, 28612468229596, 2224239472089, 1399506732511, 1399672911330, 28268973041122, 53901337904614, 54657253725666, 81045534369250, 1433871173090, 1468226209262, 1880541496816, 2258498618866, 28200570852825, 27101094348249, 27444691660279, 54245289166327, 0x61c5f74965f7, 28200740197849] else [53901188507135, 54244785868249, 54589121500633, 81045383374297, 0x61c5d94a15d9, 0x7a25d96215d9, 28200973503847, 2290948924941, 54177002767888, 2225111934480, 54177071523344, 2668907570704, 28613476460056, 1400612484455, 1812932437532, 2225249297950, 27098681574939, 27407916074530, 55414273713700, 28613728095591, 29026045003304, 28198191654439, 27789195064876, 28201545504300, 54624135480876, 54177576367660, 54589926807084, 81046775883308, 0x61c62c4a162c, 0x7a262c62162c, 55414693145959, 29026447635815] else if Nat.blt j 26 then [0x62063f49a640, 1882321454439, 28614196332100, 27411657303622, 27858333922886, 80703613109830, 28682922083910, 54590344635982, 54212204496451, 54658881115715, 54590463678019, 81459478619715, 0x62164361c643, 28644872955459, 28679227991644, 27790033970782, 29057185064542, 55003013870951, 54590732113255, 55411105965669, 54212825253480, 54247185032810, 54625142154860, 54178583000680, 81013422777960, 0x61c66849b668, 55479828620904, 81391613249142, 81009111033191, 81043470812794, 81421427934844, 80979448960359] else [81391799399783, 0x620d6761c567, 0x627567621567, 0x7a75677a2567, 9602407]) 32 2 24) i; (w &&& 2047, w >>> 11)
def case202_links : LinksFn := edgeLookup 1230 4195 171281 246807 11 (digitFields (fun j => if Nat.blt j 3 then if Nat.blt j 1 then [30099112976, 0x90b0304010100, 0x4000204010b27, 562954382608674, 3320311908098, 0x5070503020000, 8590459904, 1215593185314, 2199309518852, 0x5110404000d03, 0x80c03000e0207, 281530879117317, 6648677146124, 295781546393604, 0x7020004240a07, 0xd000000040e07, 1129677062161, 5110547343868163, 0x81a0a01020202, 0xd000c00030100, 862038592520215, 0xb01001d060e02, 301266253976842, 0xa021908000300, 0xe0b0409070a01, 282597137711878, 4413784585, 68871071244, 6756499155584515, 7039210880503561, 6631430619394, 4785074604081920] else if Nat.blt j 2 then [0xd071007080008, 565269269711115, 291370598401280, 4516926927668762, 8449772646563840, 0x6060716040404, 4505807341748224, 281505059705861, 599259623719171, 0x50003000b0203, 315559871447072, 565149496771587, 73333278215, 1142480109850, 7038119993214976, 7883571470204936, 0xd0e0206010600, 292495879569408, 616869376691200, 5502121541888, 6631681781523, 28596177993985, 0x3a0404010a0011, 6476158166305030, 0x8020f0d010101, 5506200961048, 7637207766925584, 9289773894140674, 8590207281, 9896125989130, 943381127695880, 0x50d3417030002] else [0x60103030f0005, 4362142977, 0xe000008071a09, 285903256168198, 4791684625862993, 0x51000000c0014, 0x5010500000a00, 285933253428736, 1116993619209, 603631883977216, 5919822279607046, 584944799849984, 56156732730886, 2212803313928, 589432839211009, 566248489420033, 615730907582725, 84701066952960, 6606112692481, 0xd380203062805, 0x3e030006020511, 0x3a010003220a1a, 846625748877314, 5583696954143, 0xe014b00120004, 5629714350087942, 283699838849579, 2212295540773, 0x2e01040b698a04, 0x48101613070d5e, 281552353499648, 1181216931842] else if Nat.blt j 4 then [597035250090007, 0xf0003040f6c2a, 4792827156435465, 6192458463838211, 282587574647552, 890643258020865, 0xd164a0c28020b, 0x6f2e1105000200, 0x6010005050a37, 31886127139595, 7895593074491410, 0xb0e0e0013020a, 6192797447226648, 0x47001a241b0108, 4788373273248768, 0x6090400100b04, 0x62d0b03040100, 0x780200050d160a, 0x2f0f330f0a0204, 919191905697792, 886253901853014, 0x2409070f070401, 0x407400009150c, 0x50132c04330404, 295940796188236, 9627487357502208, 8730131267978056, 9908509479182, 562997198067215, 0x2b011613090013, 0x57090111006b07, 0x2d0602013b0e00] else if Nat.blt j 5 then [9873812526268674, 0xd011c117b1b00, 347871396900362, 8728077954253058, 0x509021b0c4717, 0x509030a009704, 0x392b0016125804, 614678628532994, 5631728924229948, 6484932684022018, 289184644530480, 33049896620067, 566390310446080, 7367827417837824, 8780755693997314, 0x8080000020623, 569590043510293, 0x55070000000700, 0x5d002700013f1e, 0xc02dc255d02, 0x6420f020b910d, 0x4460e05059504, 0x760a00001d3f1b, 859835441423914, 0x510909192f1c00, 0xa40800320b4606, 0xdd080305480200, 6003462422332417, 845564035994371, 0x4010004020726, 0xb9100100252d02, 0x451c1b0d240805] else [31903725407738, 0xf15440a2d0102, 51685636508929, 0xb03090f36186b, 844467879805712, 0xb0207290b090f, 9852736631734337, 0xc00c3300150206, 0x6120e04003510, 0xe00021810200a, 859835409894941, 0xf000226801504, 845069745665293, 8169414511886354, 0xf2752000000, 816396371201]) 32 7 8) (digitFields (fun j => if Nat.blt j 13 then if Nat.blt j 6 then if Nat.blt j 3 then if Nat.blt j 1 then [7803211069632078, 0x9302d626000, 0x3d70fd4f40063d, 0x4b97513b5cea8d, 0xad5014f80058c, 0x4ff5f620526bd1, 0x3f096200000253, 0x66ebf0939be8b8, 0x864f6c14e91fe, 0x66f9d2b66995ea, 0x4a30a25501eb03, 0x9211d4a5800, 0x60e000a6439046, 0x5bbc244f825612, 5233456802753047, 0x5977860d9d9a4b, 0x284560bcd22038, 6653018853278801, 0x45b7caf91ffad6, 0x6718a4a088ad23, 0x3f606ae85409fa, 8099768808885293, 0x5cf00000639322, 0x577a1c61725426, 0x3a69ac43d6aa51, 0x85caa00135000, 0x40e94ed9ef3d0d, 5684032483170759, 6293514284471691, 7441822924887681, 0x37d3762a6db912, 8894227186451375] else if Nat.blt j 2 then [9839827124950033, 0x4dc7e61bb24b48, 0x2675cc5f8f72a7, 0x3b3104ecc00009, 0x49107008e0e63a, 0x3be5c60003a000, 6020799492391097, 0x2c8056b2acd170, 0x5e6adebb207408, 0x4448b535017d4a, 0x5c644f345e5b0, 0x419b097dda232d, 0x3cabda62e06b61, 0x35b18854450800, 7057496090110, 0x4cf000a2c2a46e, 72869469273269, 0x41e0a800039598, 0x2df88d21426462, 0x3be47d11dddb1e, 5019328378987, 559709174439439, 0xc321f91615800, 0x475afee986282a, 0x3bc7eaad0954b2, 0x9ca346ae2cd47, 0x35d1ed37f19000, 9925634008593, 0x3ff9d2000d7851, 0x4187f39b6d8800, 5543750686482510, 8765873635341315] else [7574348224852989, 0x3b59f96d5622f2, 0x5e44ce88097920, 487016380205636, 0x72b005430e45b, 0xa412c0f9c41f1, 0x4b29e840684d0a, 5730389814767056, 6555356164322, 0x55a094fd64e862, 0x3a588498000e4, 0x25a0010fb36c42, 0xd77b4962be092, 0xa0b5c4848c0, 2573613242419, 4936549510676615, 0x4d13ea40f1f0f9, 0x49e58c4da922a2, 0x2e21f8000ee561, 7505397376791933, 0x3067ec4c009bb1, 6166531411018830, 0x4f7b819989a063, 8567976045474126, 0x58a4bf2d9830b2, 0x3860c913e601c2, 0x9260e00081dac, 0xd84be73471d73, 0x36f54c29a0dc9b, 0x4deb7d122a1a34, 0xdb7f73a564af8, 0x5c44c1286d62cd] else if Nat.blt j 4 then [0x52e000a406a8c0, 4832667306744716, 0x42e4964d8e230f, 4154540758215, 0x27529a808003fe, 0x415529599b693a, 0x2cf6791d0ae472, 5277659324564308, 0x5821327170aaf9, 0x4c438577241000, 0x4e6b310ce22904, 0x450416e2ec8000, 9605336526781769, 0x8e09b8020224a, 0x6799d95a6b4354, 7039508345977648, 0x4807e2b5c68000, 8721109559155308, 0x44324e854ae91d, 0x67d564c8c0059f, 7687791302165606, 5988252885298449, 0x42a80e2c1e8297, 0x34985ce11205a5, 0x55bdc9d8f622d, 0x2b387e0024fe73, 0x4a0b6abc343800, 0x670b78bb86fcdc, 0x35600084061ac1, 0x5d52c0cd9da5d7, 5849431753467155, 0x57a7d522800050] else if Nat.blt j 5 then [0x27c0016f614ac5, 0x35e39155644d04, 0x35cb0e23c0045c, 0x66032a184bd978, 0x599c620013c3f9, 0x5920012d723987, 351845006783744, 0x3a58e800013041, 0x2da9eb19c002b0, 645187166461, 5827358485382462, 9103066518024812, 7539088333891, 0xc5d800027800, 765904340481180, 6688198488145, 0x2a51758cd3139e, 0x830011dc30312, 0x5d80012118f90f, 4904503986946590, 1686989776325, 0x520ccf35615b2a, 0x462b5600268445, 5714911537653, 0x2ce20d74020407, 0x5a83306f72137f, 0x65041efbc2e8c1, 0x2776f404cbc2d9, 8751006734687, 0x50fb0e0020bb9a, 5039264140100141, 0x87ca10d7348ad] else [0x6668f0438001e9, 9892927894597203, 0x49e000fdb0fc66, 6413460030856790, 0x5f603ae816e800, 0x5cb81f47e83c8a, 4246947450, 0x2c5016c11349fb, 0x38e818c38004d4, 0x5c100065d9b800, 0x508bf12ce26800, 0x2c148cb2018b42, 0xc03b540ad030b, 0x2e6ca6f9d25de9, 0x44fc82a2a5643f, 0x4112e003afc800, 0x597b4f9507d283, 0x3c09109cecd994, 0x3144f400260c02, 750787334513173, 0x8b4b72bc005ec, 0x364a9d544005ea, 0x9f76dca89d8, 0x5dc8242480d61b, 2684858948241, 0x2822152c2940af, 0x490db85e474f3, 0x401c02e14cd65e, 0x30247ad98002ae, 0x3de001239615b2, 0x55c000d8ac4ab1, 0x299a543900467b] else if Nat.blt j 9 then if Nat.blt j 7 then [6808176321014051, 1729438846976, 0x506944724b0df3, 0x575b2a4ae9f800, 0x35000000173c7e, 8342244217220, 0x3aa000d306a000, 0x62f556b0afc26f, 5004873851020108, 0x39ca9186594528, 0x2d98b42bb274d6, 4507918047109686, 0x5a11a2f04ac000, 0x7b16e002f0c25, 0x2eb7f432c45069, 0x389152a028861f, 774082709607546, 0x3344f73fa349e6, 0x708252342daa6, 0x559596ff0ba255, 7151532971741885, 0x3075363ae5a000, 0x5346cf27ecda69, 0x23e4568522c4d6, 0x2e889a2ac770fd, 0x4bb2be9ea62df7, 0x4f8d5274dcc9e, 7098671148604719, 0x30091e8c11431b, 0x2aa44c000a1644, 0x5ec00068a3134a, 0x5c00214b0c725e] else if Nat.blt j 8 then [0x2c341b4d8eb546, 0xc22125366e942, 9104687306387805, 0x3cfcc1064e5081, 6713973528084563, 0x5aaa070e2df4bc, 0x32c001451f147c, 0x4771cf08987239, 0x5112b86619d032, 0x2d6bf56606824b, 0x57e8d0d28bbbe7, 0x43094cced9b271, 0x288289850d25ad, 8534109539540992, 7063621030520832, 5307840846810512, 0x3656eb39070d22, 0x6652225f1f3b39, 0xdd71e0010e4e0, 0x23db7e522c1e89, 0x418b7518dbf437, 0x520bc96b957547, 0x42886c0d029598, 0x448300eb920910, 0x3ddb8cad9cb292, 0x3d880cf78e71f4, 0x38094a002d7d1c, 6643646844416588, 799712565753, 0xf03f132b0038d, 3995733067041, 0x6506f4742d4518] else [0x3ac790271c404a, 0x3219d98a73c102, 0x554b28369f2000, 0x3b6222e0a68db4, 0x5ed610000d1414, 9548734847429762, 0x40d1ea2317b445, 0x3b418db00029a, 0x24ab675d67e4e1, 0x2e31bc001b6541, 5587369417833794, 0xe26c13c4d8258, 0x4762c2a22e1290, 0x4cac76d922bf8, 0xbd1bc15427a91, 0x5889e39c9f7252, 0x4a987578d404a0, 0xdf8815ed58d87, 0x3059422f94b16d, 0x9a0384845d000, 0x2b80300fd2ed2b, 0x40e03878270800, 330503629527339, 0x2c88b44b081c61, 0xcdc9e8c88e000, 6668065619334195, 9871988339426857, 5494416710452598, 0x304962a8800206, 369435933346177, 0x4b001b325a522f, 4595310264191799] else if Nat.blt j 11 then if Nat.blt j 10 then [0x479452cf3158c1, 0x30000000176c6b, 5321778587892310, 0x446c0f89640c45, 0x4204f320175964, 0x43fb753b711833, 0x3230012c8ecc27, 0xf812f2ae76aef, 8681513593131301, 0x492000f28000b6, 0x3aeca4a187cb32, 0x4442160006da6e, 0x3d56ab8e4002ac, 0x2c5ba579aa2d2d, 7605911894328512, 0x2f7324c492ae25, 0x47f31d768799e7, 0x2508f2c69500c6, 0x2814db4ddbe187, 0x5646131c5b1867, 0x63409549f1c465, 0xbcf8e475dad, 0x55b842fb8003c7, 5313742131777589, 0x56c30c8cd93c01, 0x911500016a480, 0xdd90b16df0a6e, 0x37e000055d5847, 0x49930c000dacef, 89839517257793, 0x34650b3600013d, 0x64da268aa8e8ed] else [0xe583aa9e00126, 9701307711488, 0x293a56000ea000, 301901808374, 0x4734609d442192, 0x29a4952e5c3d6d, 4582814046028388, 4685887174606894, 0xb7036a70005f5, 5219693272381647, 0x33276387aa9800, 0x24fcdeb0103e09, 0x448b2363dfc049, 6012078422754118, 0x3e21fe000005f6, 0x5a977f0a195c19, 0x2f40012f6e3ddd, 0x5e7814d4b2be28, 4717481984, 0x4182fe00188145, 0x5fd5145580050e, 0x577568ab42f0a0, 6527462352669595, 0x4aa000da710158, 0xc7000015d05, 0xb01450e30cf, 6334988908962917, 0x40e235672f2000, 0x2497fa0032663b, 9059982238548112, 0x40a00084d68dc3, 0x331cd6a683b105] else if Nat.blt j 12 then [3414755737, 0x24d1f80003cbfe, 0x5ec00007587800, 0x277800b62361d1, 0x45f52d38d80800, 0x899a12da3b90, 0x363b9ef4400000, 6160680718197581, 0x2708f517122800, 0x4c8b78da5e601e, 0x5086f241800427, 0x4ab13290c0fc34, 6626244460672183, 0x65649b546363d2, 0x5d572d4d5db000, 8201068349490472, 565205530833956, 7652605318164480, 0x4d97d152839a98, 0x5169a655c004b2, 0xaa04a91000660, 4584717102464509, 0x29480a2ca35995, 0x34f68383301599, 0x4ce8235e6ed9ea, 9443264835695255, 0xc92f6d48c81, 0x29b5740b992ddb, 9074466300034, 0x29c217929ba407, 0x2c101611c005e5, 0x6755bc4580b5c5] else [0x65d6bedf52a000, 0x3d068c000ec000, 0xf817d5be9d000, 8517126745222550, 0x789e8915eb026, 0x5963129ab093c4, 7735391491039970, 8686392539322368, 0x2863298a9a5e32, 0x2c31df4e72dc9e, 4925815402885369, 887978671632423, 0x4cc65377ea0d75, 915614563205203, 0x2c1a0365423800, 0x248c340a5cd800, 0x3d4000de552800, 0x5c3b598a000487, 0x32357f4b112231, 2217759211829, 0xfd95ab6c9f875, 0x272788754bbc19, 7715232005115904, 0x5e5c2cd3a43d06, 0x412000fcca53e6, 0x5e393c59e28000, 4576047727117468, 0x35a15617aecd4b, 0x4e8324478c70f5, 0x44c0000d1b2a32, 0x429000ee0005ca, 0xb17e91914f35c] else if Nat.blt j 20 then if Nat.blt j 16 then if Nat.blt j 14 then [0x2d57418510fadd, 0x5e86249417e800, 0x26f61200000000, 7260204377299168, 0x330078e1eda503, 0x538b8f0ec0018b, 0x27b97f87da3927, 9079753978556686, 5430298952633092, 0x26e6d07bb1a3cd, 5811531949500717, 0x5971fa608144e3, 0x24b3619f4dbe80, 0x2dbb5f440c4417, 6046658484206388, 0x434d10f72c5a27, 0x2748b6d44e1ca4, 0x3fc9050f45fe39, 0x5a38e51b72329f, 0x41f7726c9ad49a, 0x5cc63b5fd3ec57, 8559404305642076, 0x4c4ba180e41002, 0xb7936d43141, 0xb54f5696a33, 0x5f19d31826b907, 0x57b7266fb3560b, 0x3c107d332f2c77, 0x91ba600206bc8, 825850562031, 0x48b8397fc2bae2, 0x43e6bc00267cb3] else if Nat.blt j 15 then [0xc811200084800, 8215557871812835, 7343219973031207, 0x3512264a95fa74, 715636042728891, 0x586808d2472d78, 0x3489709946b62f, 0x577a4c45245876, 0x24e0010cf33e85, 0x3d8bd6fd5970f2, 0x54037090b13664, 0x32965762c9ce83, 0x442000cd605dd7, 0x4b423673a2766b, 0x4c58c41550d800, 7110813972663472, 0x4f3089745673e0, 7043521151440385, 94701187067397, 6847838720911360, 0x4bc2175f1fae35, 0x29e8daba42b3b1, 0x54f6f83982699e, 0x29f3ef23eea405, 0x59d0ef92dfdbdc, 0x287b14cbc001d3, 4884899770536744, 0x3113c6bb531086, 0x318a3c000005a5, 0x5e9cf6dada9a61, 9116291751557388, 7308757439276491] else [0x60ec68a5e73dde, 0x2e9b2b97e38107, 0x410001870e961d, 0x5cd05a04ad0448, 0x5cd1770c30d4f7, 4945779879823487, 0xd2866eddcabcf, 0x4a82b6b4e98da9, 0x52900196a9c571, 694057154759, 0x609a2a2f2de108, 0x41b0011851dbd9, 0x5d6821072dbcf2, 0x677a1ac1b2d2f8, 654522854671242, 0x2a40e200066bc0, 0x4a37612b4d71ac, 0x42fb9f07eabcac, 0x5dd8a857d1d000, 7024158545065281, 0x41d95765f175aa, 0x2cc9d4115a81f3, 0x4760700eda5b74, 2909453672448, 0xaa66ad808d90b, 4471242326021, 0x254c0b9b16cacc, 0x4173ae4c1ba135, 7841885547074720, 5414849397972184, 0x946ed00a08825, 0x49dc429b2af257] else if Nat.blt j 18 then if Nat.blt j 17 then [704779282759243, 8488955470228500, 0x2ee72e63d6093c, 0x3dc55ae365bd62, 0x2d7001341d991f, 6193844166588519, 0x3f7000002231f2, 0x36780af6db1583, 0x40112e6cd57b3a, 0x23fbbc099f2aa5, 0x45097000290e04, 0x4ae84e5d698000, 0xc2840e3dcfa, 0x92ae0c004a4, 0x5bb3a4082a0ea, 0x43d889066922d4, 0xe8049842a14ef, 0x30d33d10c7f247, 0xe88c35c9fed02, 0x4286315d08f452, 0x5439212e98559b, 0x55640676000607, 0x4340015ae10b3e, 0x2871017351bb31, 0x6418c8c99524e4, 0x4a0af4daea6884, 0x577c8449a2ca3c, 981282344397024, 0x54ca8131b20e70, 0x56f226a66bf43a, 0xc68ce000f8179, 9793994974653173] else [0x5f6a1014d66925, 1215870335382, 0x4ebb72d82d3000, 0x2df29a6901353d, 0x4f88babfe6a8bd, 8148645846144408, 7431080053653069, 0x3321a67e12f26d, 0x496878002084b4, 0x3552f380c8e28c, 5167409180707189, 0x596988e04004f9, 5901208732928000, 0x4c721eb45204e3, 0x5a11dc0e5f7a7e, 0x4d96e4b317e3f8, 0x3514a8360a83fb, 0x4c2a49a104c469, 70460008223914, 0x3c17509e8ddc2, 2239803220142, 0x4db150591e8c7e, 5255768690054201, 9311541806264435, 7243482344342565, 0x24aa24a404daf5, 0xb34c67b9ff0db, 0x3f883224cf5bfb, 2288411174321, 0x398823444400f4, 0x4232671768ca0e, 6311643420648152] else if Nat.blt j 19 then [0x459ed105335de, 6265218724767143, 0x676b2981ae5d29, 8060256935174824, 3195633528124, 0x6582b3251838f1, 0x5e1001956f24e4, 7882219195048407, 0x3b700175a28ccd, 0x43e4c0ec000512, 0x5c7cbe0020d247, 0xb501f9e1dde, 0x36350a0ead5bf6, 0x3ef126132d1abe, 0x5330c48014e966, 0x5f40015c9f4ac4, 0x5fb1a29a1d9000, 5970006413870, 0x5f205e5560d431, 590172505324886, 0x3f9b0248086da8, 8930173311450158, 0x2692cb1946f814, 7274420647929856, 0x59a43506031917, 0x2936f15da37862, 5119328550989342, 0x6427ac848c15df, 4717755597062902, 0x5c8bd403e35c28, 0x47103d959e7413, 0x6596e00211800] else [0x29fa2d58135aca, 722237077553152, 0x5d8bd045d6d486, 0x31746686147c9b, 0x42d870f7ced413, 9188237125879099, 5053090826814397, 0x3036786a44a162, 970488891702536, 416973083454, 0xdc42881f34bbb, 5015680116270187, 0x30e2e348a3a0d8, 0x5f000052542a55, 303016716534522, 4738800629142577, 0x63000065eff000, 0xce86823e800, 0x3f392f864005e7, 9614677100422171, 0x62ebf75d2b71ff, 697393240267, 0x5fb7282356708f, 0x52f0008af39a8f, 0x5cf4fe73ec1954, 0x3b53af9cae647c, 0x26f660c4c3bc7c, 7490846780355242, 0x4a47da70d3948c, 7139475200113, 0x47f4698c2f8624, 0x5a95708c400000] else if Nat.blt j 23 then if Nat.blt j 21 then [0x627595a01b9adc, 4795614456615866, 0x32f9e8b6000432, 0x4b40f8d7c76000, 9897916937667552, 0x4893ecc1873983, 5326427703693473, 0x74ae09828c9cb, 6422714710922495, 628792629517411, 0x3a9b7236400000, 0x49f39296c5fbc6, 5784356579761, 0x6c865689a1800, 9940360117733376, 0x617171c80021c, 0x59e71524554d23, 7225323867322, 0xea0006cce0beb, 0x34292cfc28fb4e, 0x5509dab9a52888, 0x4e877885a3cc22, 6362287011097764, 5069369853425831, 0xbb8933ab0b018, 0x4499aa0803d2fe, 0x96090000e2977, 5763967762825645, 0x636528fecede57, 5999797960586111, 0x333cbafe9f99ba, 0x24c6cc420b114f] else if Nat.blt j 22 then [0x5ff77e0002cab9, 7763039199158592, 0x462cd6d5a6085d, 0x3feb74c58004cb, 9756848268515328, 0x2f92b60000045e, 0xf7c786696384b, 0x3ee4e0f31613d2, 0x449000802a4e30, 4685190846892032, 0x4b65e2c598dcee, 8411779350454487, 0x61795cc071b9d2, 0x2dc0eb7aa7cb38, 5580171086628108, 0x444390e9e09ca5, 0x2923be002fe5bf, 0x3245dad900000c, 5096505684296714, 0x5918ac0027c60f, 0x56975ea396893a, 6592813714009, 0x49200000e01928, 0x2aeaa8736515e0, 0x39117305ed85a8, 0x25d9800b800319, 0x5706386f9c2b57, 5545707628921128, 0x65b7e8e6b2086d, 0x3ba7e30b0fe3b1, 0x437158001e4d80, 0x54478530ad9800] else [0x4f1e648954d81, 0x4c99f31c000513, 637300317024669, 0x33654953278807, 0x53ba44ff6e4c93, 0xa95de2006f488, 6106245685576106, 0x30ab38d12cd4f3, 0x5ce78a45944c26, 7410536573745853, 0x28b0a55611b800, 0x3e56500011adef, 0x3ee55f88c5b800, 0x29688d8ee389bc, 0x85b6d0568bc5f, 0x2b7c14524eb2ea, 470598933488, 0x6264f2002bd872, 0x49a14cdc02e3f1, 0x3c2518b42ba16c, 0x3df4fc59af7ad3, 0xdc2ea5bc000e8, 0x3816e241d884e7, 0x4c5680bd06bca2, 0x4721b28f203895, 0x59e7cb82cb7152, 0x4f4ca222011631, 9852571448312021, 0x30500007018453, 0x44aa4b92021115, 0x50a5b9608949eb, 4372278223624] else if Nat.blt j 25 then if Nat.blt j 24 then [0x37360a00000309, 0x6219630aae446a, 5694090530294301, 5961415351420, 7290657820417258, 0x4601062a6cacbe, 0x3204d05a4bf46f, 0x42949e474000b1, 4250451460, 0x6cb18002ae90e, 0x63f000a6c62ac0, 0x2c50005cb373c3, 0x2a399476400022, 0xffabd2899696a, 0xa86885bbc57, 0x4698ed648f4b58, 0x2bb45685a5515a, 0x2f76ea6e1f64af, 0x246c6c5da77677, 0xacc22b43293b4, 0x25c000120d1afd, 4569419945384218, 4591563650584576, 0x56b6aa3ae75b2, 0x5894ea3ce6b409, 0x56ec534e9ab800, 0x3e42d188a46586, 0x606332fb0003e4, 7410413708772865, 0xc69faa1961800, 0x28f2b8239294e5, 6990558803888747] else [0x580b42600138bd, 0x4ea4a41c89d30, 0x5a4c8c66d55e40, 0x3ba81639e39e78, 0x5a614f07884c47, 0x60b96b3f524dbb, 0x5e0cb4003289b2, 0x3c9b0398532800, 3375846094317, 0x61dae33d939ad0, 0x4c7318e26a9800, 7460119862165779, 0x66c904acd8906, 0x58d72107f24e48, 0x2de3cc7e846000, 9643614102229, 0x53c9e50614d204, 6592828974619891, 8000241997094205, 0x4a51a62f2d6a45, 0x5b0c307bcde3db, 0x3eabe2ba06b4c3, 6763547613984879, 0x986002b8e61, 0x5d3402fd5f5ca9, 0x638912b594ec42, 9834375596213521, 2731600146866, 6556301937715638, 8587146968373478, 0x6479b454e7ac39, 0x36195c332b383d] else if Nat.blt j 26 then [0x2e1066b823d8b9, 784126883515582, 7116200752448076, 0x3b8b36118e89a3, 0x27159a7047d8dd, 0xf842f5f51c5b0, 0x2cf0ff641d2141, 0x577901dc87223, 0x4c613ce18005db, 0x3d35b7800e4858, 0x2685fd61185ac6, 2873367419436, 0x2cf00179c57aac, 4162095940514, 0x5067de214a3e26, 6392775355232269, 0x5ac3358db0ab3b, 0x6330e70305f953, 0x50488f8c895a7, 0x5d23cec7c13d8b, 0x5bdbf2c3117453, 0x3201e2fe8004b8, 0x23e0010adcc800, 0x63a4da9fc70bfb, 0x2b3264cdcf187d, 9201658662260, 0x3fc34f3ad0645c, 0x59a82c5ea39cb3, 0x42a0005386baa1, 0x57d00c0006c67e, 0x2bcb42ba9eb0ce, 0x9a00076c95000] else [0x608612c28abcc2, 294920822059832, 0x3e373e30ad99e2, 0x54f2e458c9e0be, 0x29660864161376, 0x3220008eabf62b, 0x3c77bd5edf33b2]) 32 5 11)
def case202_root := rootAt 507375 268451 case202_stock 9 1673 case202_bounds case202_forest #[] case202_links case113_chart
def case202_node := nodeAt 507375 268451 case202_stock 9 1673 case202_bounds case202_forest #[] case202_links case113_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_roots : treeBlock 0 128 case202_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_0 : treeBlock 0 104 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_104 : treeBlock 104 105 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_209 : treeBlock 209 104 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_313 : treeBlock 313 105 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_418 : treeBlock 418 104 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_522 : treeBlock 522 105 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_627 : treeBlock 627 104 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_731 : treeBlock 731 105 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_836 : treeBlock 836 104 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_940 : treeBlock 940 105 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_1045 : treeBlock 1045 104 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_1149 : treeBlock 1149 105 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_1254 : treeBlock 1254 104 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_1358 : treeBlock 1358 105 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_1463 : treeBlock 1463 105 case202_node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case202_nodes_1568 : treeBlock 1568 105 case202_node = true := by decide +kernel
theorem case202_nodes : treeBlock 0 1673 case202_node = true := (@treeBlock_merge 0 836 837 _ (@treeBlock_merge 0 418 418 _ (@treeBlock_merge 0 209 209 _ (@treeBlock_merge 0 104 105 _ case202_nodes_0 case202_nodes_104) (@treeBlock_merge 209 104 105 _ case202_nodes_209 case202_nodes_313)) (@treeBlock_merge 418 209 209 _ (@treeBlock_merge 418 104 105 _ case202_nodes_418 case202_nodes_522) (@treeBlock_merge 627 104 105 _ case202_nodes_627 case202_nodes_731))) (@treeBlock_merge 836 418 419 _ (@treeBlock_merge 836 209 209 _ (@treeBlock_merge 836 104 105 _ case202_nodes_836 case202_nodes_940) (@treeBlock_merge 1045 104 105 _ case202_nodes_1045 case202_nodes_1149)) (@treeBlock_merge 1254 209 210 _ (@treeBlock_merge 1254 104 105 _ case202_nodes_1254 case202_nodes_1358) (@treeBlock_merge 1463 105 105 _ case202_nodes_1463 case202_nodes_1568))))
theorem case202_lower : Lower 507375 case202_stock 268451 10 :=
  checkedBound (bounds := case202_bounds) (count := 1673) (fuel := 9) (forest := case202_forest) (moves := #[]) (links := case202_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case183_lower) case184_lower) case191_lower) case201_lower) case200_lower) case199_lower) case174_lower) case198_lower) case194_lower) case177_lower) case176_lower) case175_lower) case197_lower) case196_lower) case195_lower) case106_lower) case193_lower) case192_lower) case190_lower) (by intro i v hv; simp at hv) (chart := case113_chart) (by decide +kernel) (by decide +kernel) case202_roots case202_nodes
def case203_stock : List Nat := [15, 15360, 33825, 67650, 135300, 270600, 491520]
def case203_fact : Nat × List Nat × Nat × Nat := (507375, case203_stock, 10, 268451)
theorem case203_lower : Lower 507375 case203_stock 268451 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2988d6296418801, 0x2108424a2f81107, 0x4]) 5 i.val)) case202_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case204_stock : List Nat := [480, 15360, 33825, 67650, 135300, 270600, 491520]
def case204_fact : Nat × List Nat × Nat × Nat := (507375, case204_stock, 10, 268451)
theorem case204_lower : Lower 507375 case204_stock 268451 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x88d5a984418a7, 0x2108424a0f89061, 0x4]) 5 i.val)) case202_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case205_stock : List Nat := [15, 480, 15360, 33825, 67650, 270600, 491520]
def case205_fact : Nat × List Nat × Nat × Nat := (507375, case205_stock, 10, 268451)
theorem case205_lower : Lower 507375 case205_stock 268451 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x38890598247a8a0, 0x21084249a81922c, 0x4]) 5 i.val)) case202_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case206_stock : List Nat := [15, 480, 15360, 33825, 135300, 270600, 491520]
def case206_fact : Nat × List Nat × Nat × Nat := (507375, case206_stock, 10, 268451)
theorem case206_lower : Lower 507375 case206_stock 268451 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9891608e47a805, 0x21084249a34120b, 0x4]) 5 i.val)) case202_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case207_stock : List Nat := [15, 480, 15360, 67650, 135300, 270600, 491520]
def case207_fact : Nat × List Nat × Nat × Nat := (507375, case207_stock, 10, 268451)
theorem case207_lower : Lower 507375 case207_stock 268451 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2891389848182b, 0x2108424903691e5, 0x4]) 5 i.val)) case202_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case208_stock : List Nat := [31, 992, 31744, 33825, 67650, 135300, 270600, 541200, 1015808]
def case208_fact : Nat × List Nat × Nat × Nat := (1048575, case208_stock, 9, 268451)
theorem case208_lower : Lower 1048575 case208_stock 268451 9 :=
  inheritedLower (cut := 507375) (by decide +kernel) (by decide +kernel) (by decide +kernel) case113_lower
def case209_stock : List Nat := [26624, 851968, 2164736, 8658944, 17317888, 27262976]
def case209_fact : Nat × List Nat × Nat × Nat := (28141568, case209_stock, 5, 10749952)
theorem case209_lower : Lower 28141568 case209_stock 10749952 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa80139400073560, 0x317]) 5 i.val)) case119_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case210_stock : List Nat := [27648, 884736, 1082368, 2164736, 8658944, 17317888, 28311552]
def case210_fact : Nat × List Nat × Nat × Nat := (29223936, case210_stock, 6, 11798528)
def case210_bounds : BoundsList := [case209_fact]
def case210_forest : ForestFn := fun i => decodeNode 1 11 0x19a434876 i
def case210_links : LinksFn := dagLookupLinks 0xcc61 0x2cd086803b 4 2 10 2 1 3
def case210_root := rootAt 29223936 11798528 case210_stock 5 3 case210_bounds case210_forest #[] case210_links case17_chart
def case210_node := nodeAt 29223936 11798528 case210_stock 5 3 case210_bounds case210_forest #[] case210_links case17_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case210_roots : treeBlock 0 128 case210_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case210_nodes : treeBlock 0 3 case210_node = true := by decide +kernel
theorem case210_lower : Lower 29223936 case210_stock 11798528 6 :=
  checkedBound (bounds := case210_bounds) (count := 3) (fuel := 5) (forest := case210_forest) (moves := #[]) (links := case210_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case209_lower) (by intro i v hv; simp at hv) (chart := case17_chart) (by decide +kernel) (by decide +kernel) case210_roots case210_nodes
def case211_stock : List Nat := [864, 884736, 1081376, 2162752, 8651008, 17302016, 28311552]
def case211_fact : Nat × List Nat × Nat × Nat := (29197152, case211_stock, 6, 11796512)
theorem case211_lower : Lower 29197152 case211_stock 11796512 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298000000000000, 0xb82959c80f82500, 0x18]) 5 i.val)) case210_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case212_stock : List Nat := [864, 27648, 1049632, 2099264, 8397056, 16794112, 28311552]
def case212_fact : Nat × List Nat × Nat × Nat := (28340064, case212_stock, 6, 11536416)
theorem case212_lower : Lower 28340064 case212_stock 11536416 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2a0000000000000, 0xa829772c0a6a4c0, 0x18]) 5 i.val)) case210_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case213_stock : List Nat := [608, 19456, 1049632, 2099264, 16794112, 19922944]
def case213_fact : Nat × List Nat × Nat × Nat := (19943008, case213_stock, 5, 3147808)
theorem case213_lower : Lower 19943008 case213_stock 3147808 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa000e5a800498a0, 0x315]) 5 i.val)) case119_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case214_stock : List Nat := [800, 819200, 1081376, 8651008, 17302016, 26214400]
def case214_fact : Nat × List Nat × Nat × Nat := (27034400, case214_stock, 5, 9699360)
theorem case214_lower : Lower 27034400 case214_stock 9699360 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa001393c004a0a0, 0x317]) 5 i.val)) case119_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case215_stock : List Nat := [864, 27648, 884736, 1082400, 2164800, 8659200, 17318400, 28311552]
def case215_fact : Nat × List Nat × Nat × Nat := (29224800, case215_stock, 8, 11798560)
def case215_bounds : BoundsList := [case210_fact, case211_fact, case212_fact, case213_fact, case214_fact, case209_fact]
def case215_forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0xf00200817c007e0, 0x14180a0a050407, 0x8280a12176004c2, 0x71a068c0bf000, 0x42205100db00273, 0xa06940dd001a400, 0x4a0518d2]) i
def case215_cert : MoveCertificate := [([([(17826336, 0), (2097216, 2), (8192, 3), (17408, 5), (2048, 7)], [(262144, 7), (557056, 5), (65536, 3), (8388864, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x93d263a0a418820, 0xadaf472e2d54e0c, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x93d263a0a418820, 0xadaf472e2d54e0c, 0x18]) 5 i.val))), ([([(25952256, 0), (1081344, 1), (64, 4), (768, 5), (32, 6)], [(2048, 6), (24576, 5), (1024, 4), (2162688, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x299cd3a96418820, 0xbda959ca2f8250c, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x299cd3a96418820, 0xbda959ca2f8250c, 0x18]) 5 i.val))), ([([(18892800, 0), (1049600, 3), (256, 7), (576, 10), (32, 13)], [(262144, 13), (589824, 10), (32768, 7), (8396800, 3)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5b66f3c24418820, 0xa5ab7496264394c, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5b66f3c24418820, 0xa5ab7496264394c, 0x18]) 5 i.val))), ([([(16777216, 0), (1048576, 1), (2105600, 2), (16896, 5), (1056, 6), (2112, 7)], [(262144, 13), (524288, 10), (32768, 9), (65536, 8), (8388608, 3)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2a2703be4418820, 0xada9772e2a6a4cc, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x941ca3b56418820, 0xa5af54962834dec, 0x18]) 5 i.val))), ([([(16777216, 0), (1048576, 3), (256, 8), (64, 9), (512, 10), (32, 13)], [(270336, 7), (67584, 6), (540672, 5), (8422400, 2), (2097152, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x941ca3b56418820, 0xa5af54962834dec, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2a2703be4418820, 0xada9772e2a6a4cc, 0x18]) 5 i.val)))]
def case215_links : LinksFn := edgeLookup 17 57 789602 826059 5 (digitFields (fun _ => [0x87748000001045, 1210308632896]) 32 10 6) (digitFields (fun _ => [0x6f5354060a4a70, 42555346023501, 0x7170c1643290d, 0x911341405ad69, 5174302040129538, 0xe6d0400030045, 318948709846806, 0x2d0b000f946568, 81]) 32 7 8)
def case215_root := rootAt 29224800 11798560 case215_stock 7 23 case215_bounds case215_forest (dagMoves case215_cert) case215_links case24_chart
def case215_node := nodeAt 29224800 11798560 case215_stock 7 23 case215_bounds case215_forest (dagMoves case215_cert) case215_links case24_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case215_roots : treeBlock 0 256 case215_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case215_nodes : treeBlock 0 23 case215_node = true := by decide +kernel
theorem case215_lower : Lower 29224800 case215_stock 11798560 8 :=
  checkedBound (bounds := case215_bounds) (count := 23) (fuel := 7) (forest := case215_forest) (moves := (dagMoves case215_cert)) (links := case215_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case209_lower) case214_lower) case213_lower) case212_lower) case211_lower) case210_lower) (dagMovesOfCheck (cert := case215_cert) (by decide +kernel)) (chart := case24_chart) (by decide +kernel) (by decide +kernel) case215_roots case215_nodes
def case216_stock : List Nat := [11, 11264, 360448, 1082369, 2164738, 8658952, 11534336]
def case216_fact : Nat × List Nat × Nat × Nat := (11906059, case216_stock, 7, 11798531)
theorem case216_lower : Lower 11906059 case216_stock 11798531 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x84d5a84210842, 0xbd68214a0f10861, 0x2]) 5 i.val)) case114_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case217_stock : List Nat := [26, 851968, 2162690, 8650760, 17301520, 27262976]
def case217_fact : Nat × List Nat × Nat × Nat := (28114970, case217_stock, 5, 10747906)
theorem case217_lower : Lower 28114970 case217_stock 10747906 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa80139400020c20, 0x317]) 5 i.val)) case119_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case218_stock : List Nat := [11, 32769, 65538, 262152, 360448]
def case218_fact : Nat × List Nat × Nat × Nat := (360459, case218_stock, 4, 262147)
theorem case218_lower : Lower 360459 case218_stock 262147 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8421084210842, 0x1084214a0f10861, 0x2]) 5 i.val)) case101_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case219_stock : List Nat := [11, 360448, 1081345, 2162690, 8650760, 11534336]
def case219_fact : Nat × List Nat × Nat × Nat := (11894795, case219_stock, 5, 11796483)
def case219_bounds : BoundsList := [case218_fact]
def case219_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 18, 20, 21, 23, 0, 0, 0, 0, 0, 0, 3, 15, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def case219_root := rootAt 11894795 11796483 case219_stock 4 3 case219_bounds case78_forest #[] case78_links case219_chart
def case219_node := nodeAt 11894795 11796483 case219_stock 4 3 case219_bounds case78_forest #[] case78_links case219_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case219_roots : treeBlock 0 64 case219_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case219_nodes : treeBlock 0 3 case219_node = true := by decide +kernel
theorem case219_lower : Lower 11894795 case219_stock 11796483 5 :=
  checkedBound (bounds := case219_bounds) (count := 3) (fuel := 4) (forest := case78_forest) (moves := #[]) (links := case78_links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case218_lower) (by intro i v hv; simp at hv) (chart := case219_chart) (by decide +kernel) (by decide +kernel) case219_roots case219_nodes
def case220_stock : List Nat := [27, 884736, 1081345, 2162690, 8650760, 17301520, 28311552]
def case220_fact : Nat × List Nat × Nat × Nat := (29196315, case220_stock, 6, 11796483)
def case220_bounds : BoundsList := [case217_fact, case219_fact]
def case220_root := rootAt 29196315 11796483 case220_stock 5 0 case220_bounds case2_forest #[] case2_links case51_chart
def case220_node := nodeAt 29196315 11796483 case220_stock 5 0 case220_bounds case2_forest #[] case2_links case51_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case220_roots : treeBlock 0 128 case220_root = true := by decide +kernel
theorem case220_nodes : treeBlock 0 0 case220_node = true := rfl
theorem case220_lower : Lower 29196315 case220_stock 11796483 6 :=
  checkedBound (bounds := case220_bounds) (count := 0) (fuel := 5) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case219_lower) case217_lower) (by intro i v hv; simp at hv) (chart := case51_chart) (by decide +kernel) (by decide +kernel) case220_roots case220_nodes
def case221_stock : List Nat := [25, 819200, 1081345, 8650760, 17301520, 26214400]
def case221_fact : Nat × List Nat × Nat × Nat := (27033625, case221_stock, 5, 9699329)
theorem case221_lower : Lower 27033625 case221_stock 9699329 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa043393c2120c01, 0x84210842108717, 0x1]) 5 i.val)) case119_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case222_stock : List Nat := [27, 27648, 884736, 1082369, 2164738, 8658952, 17317904, 28311552]
def case222_fact : Nat × List Nat × Nat × Nat := (29223963, case222_stock, 8, 11798531)
def case222_bounds : BoundsList := [case216_fact, case210_fact, case220_fact, case221_fact, case217_fact]
def case222_forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0x58a41620040fc0, 0x6f44059081635, 0xbd00c7080bb001, 0x2c044c0102c0d0a, 0x70a0352c074b011, 0x32928c74a31d44c, 0x580d160be00d04a, 0xf1a34158ca5631d, 0x31c74101c0bf030, 0x84d01c32870ca1d, 0x634718a1c328]) i
def case222_links : LinksFn := dagLookupLinks (packDigits [0x44a050281405a05, 0xa946194c0592c1, 0x64b0564b0582c16, 0x6010080391b2d1, 0x340a0502650d844, 0x152a4d228]) (packDigits [0xc242f4385d8003f, 0xa40b101b0bf2a17, 0xa20464206c6a098, 0x3410638181002f, 0x665248c74818e0a, 0x340445808143412, 0x60088f0351c03a, 0xa0c0282263a2c0a, 0x341e068380d0681, 0x68260ca4b98e960, 0xcca0e0201ac3c32, 0x1b1a22628406807, 0x213283c65074c71, 0x42668780d0e81a]) 9 3 12 6 1 4
def case222_root := rootAt 29223963 11798531 case222_stock 7 36 case222_bounds case222_forest #[] case222_links case29_chart
def case222_node := nodeAt 29223963 11798531 case222_stock 7 36 case222_bounds case222_forest #[] case222_links case29_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case222_roots : treeBlock 0 256 case222_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case222_nodes : treeBlock 0 36 case222_node = true := by decide +kernel
theorem case222_lower : Lower 29223963 case222_stock 11798531 8 :=
  checkedBound (bounds := case222_bounds) (count := 36) (fuel := 7) (forest := case222_forest) (moves := #[]) (links := case222_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case217_lower) case221_lower) case220_lower) case210_lower) case216_lower) (by intro i v hv; simp at hv) (chart := case29_chart) (by decide +kernel) (by decide +kernel) case222_roots case222_nodes
def case223_stock : List Nat := [27, 864, 27648, 884736, 1082401, 2164802, 8659208, 17318416, 28311552]
def case223_fact : Nat × List Nat × Nat × Nat := (29224827, case223_stock, 9, 11798563)
def case223_bounds : BoundsList := [case215_fact, case222_fact]
def case223_root := rootAt 29224827 11798563 case223_stock 8 0 case223_bounds case2_forest #[] case2_links case34_chart
def case223_node := nodeAt 29224827 11798563 case223_stock 8 0 case223_bounds case2_forest #[] case2_links case34_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case223_roots : treeBlock 0 512 case223_root = true := by decide +kernel
theorem case223_nodes : treeBlock 0 0 case223_node = true := rfl
theorem case223_lower : Lower 29224827 case223_stock 11798563 9 :=
  checkedBound (bounds := case223_bounds) (count := 0) (fuel := 8) (forest := case2_forest) (moves := #[]) (links := case2_links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case222_lower) case215_lower) (by intro i v hv; simp at hv) (chart := case34_chart) (by decide +kernel) (by decide +kernel) case223_roots case223_nodes
def case224_stock : List Nat := [29, 928, 29696, 950272, 1082401, 4329604, 8659208, 17318416, 30408704]
def case224_fact : Nat × List Nat × Nat × Nat := (31389629, case224_stock, 9, 13897889)
theorem case224_lower : Lower 31389629 case224_stock 13897889 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6288308809404e5, 0xb86d49c8317b9a1, 0x18]) 5 i.val)) case223_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case225_stock : List Nat := [30, 960, 30720, 983040, 2164802, 4329604, 8659208, 17318416, 31457280]
def case225_fact : Nat × List Nat × Nat × Nat := (32472030, case225_stock, 9, 14948482)
theorem case225_lower : Lower 32472030 case225_stock 14948482 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082e6818b, 0xb82d59c81182500, 0x18]) 5 i.val)) case223_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case226_stock : List Nat := [736, 23552, 753664, 1082400, 2164800, 4329600, 24117248]
def case226_fact : Nat × List Nat × Nat × Nat := (24895200, case226_stock, 7, 7346336)
theorem case226_lower : Lower 24895200 case226_stock 7346336 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x1c05a989018a7, 0x56969820f88000, 0x18]) 5 i.val)) case159_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case227_stock : List Nat := [23, 23552, 753664, 1082369, 2164738, 4329476, 24117248]
def case227_fact : Nat × List Nat × Nat × Nat := (24894487, case227_stock, 7, 7346179)
theorem case227_lower : Lower 24894487 case227_stock 7346179 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x18dc36296418801, 0x1da9598e2f80c63, 0x18]) 5 i.val)) case159_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case228_stock : List Nat := [23, 736, 23552, 33825, 67650, 135300, 753664]
def case228_fact : Nat × List Nat × Nat × Nat := (777975, case228_stock, 7, 6307)
theorem case228_lower : Lower 777975 case228_stock 6307 7 :=
  inheritedLower (cut := 24311) (by decide +kernel) (by decide +kernel) (by decide +kernel) case136_lower
def case229_stock : List Nat := [23, 736, 23552, 753664, 1082401, 2164802, 4329604, 24117248]
def case229_fact : Nat × List Nat × Nat × Nat := (24895223, case229_stock, 9, 7346339)
def case229_bounds : BoundsList := [case142_fact, case226_fact, case227_fact, case159_fact, case228_fact]
def case229_forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0xc0a02040043dc0, 0x804314100204010, 0x6200cc5030120d8, 0x8040c02a0a4b03, 0xb0e62038c50e31c, 0x92c09880231e0a4, 0x5c0a16042070e02, 0x71a33404c716010, 0x92c6d881b3146cc, 0x6a4b1a62068c79a, 0xa0131c8ccd81c38, 0xc38964b25620958, 0x70e0192c058a81, 0xf44]) i
def case229_links : LinksFn := edgeLookup 28 94 1150145 42372 6 (digitFields (fun _ => [0x4001030400002, 0x24741800e60008, 0xc3420f043c009, 11666071]) 32 8 7) (digitFields (fun _ => [0xa4c8cf583244914, 0xb0615c6d201d426, 0xa80ad031e10d352, 0x1c0a0010a2462c5, 0x8819ce15c619011, 0x39b7d47976001c0, 0x8072212e25533e8, 0x1990dd78021745f, 0x90a6932099e0080, 9765720]) 32 10 6)
def case229_chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 20, 21, 22, 0, 0, 0, 2, 4, 6, 9, 10, 14, 15, 16, 17, 19, 24, 2], rfl⟩
def case229_root := rootAt 24895223 7346339 case229_stock 8 44 case229_bounds case229_forest #[] case229_links case229_chart
def case229_node := nodeAt 24895223 7346339 case229_stock 8 44 case229_bounds case229_forest #[] case229_links case229_chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case229_roots : treeBlock 0 256 case229_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case229_nodes : treeBlock 0 44 case229_node = true := by decide +kernel
theorem case229_lower : Lower 24895223 case229_stock 7346339 9 :=
  checkedBound (bounds := case229_bounds) (count := 44) (fuel := 8) (forest := case229_forest) (moves := #[]) (links := case229_links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case228_lower) case159_lower) case227_lower) case226_lower) case142_lower) (by intro i v hv; simp at hv) (chart := case229_chart) (by decide +kernel) (by decide +kernel) case229_roots case229_nodes
def case230_stock : List Nat := [13, 416, 13312, 33825, 135300, 270600]
def case230_fact : Nat × List Nat × Nat × Nat := (439725, case230_stock, 9, 266401)
theorem case230_lower : Lower 439725 case230_stock 266401 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6282308801404e5, 0x84210c831785a1, 0x1]) 5 i.val)) case15_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case231_stock : List Nat := [15, 15360, 33793, 67586, 135172, 491520]
def case231_fact : Nat × List Nat × Nat × Nat := (506895, case231_stock, 9, 268291)
theorem case231_lower : Lower 506895 case231_stock 268291 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6088f2280481161, 0x210842488d19224, 0x4]) 5 i.val)) case15_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case232_stock : List Nat := [29, 29696, 950272, 1082369, 4329476, 8658952, 17317904, 30408704]
def case232_fact : Nat × List Nat × Nat × Nat := (31388701, case232_stock, 8, 13897729)
theorem case232_lower : Lower 31388701 case232_stock 13897729 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880108421, 0xb86d49c8317b9a1, 0x18]) 5 i.val)) case215_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case233_stock : List Nat := [30, 960, 983040, 2162754, 4325508, 8651016, 17302032, 31457280]
def case233_fact : Nat × List Nat × Nat × Nat := (32441310, case233_stock, 8, 14942338)
theorem case233_lower : Lower 32441310 case233_stock 14942338 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082000000, 0xb82d59c81182500, 0x18]) 5 i.val)) case215_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case234_stock : List Nat := [27, 864, 884736, 1081377, 2162754, 8651016, 17302032, 28311552]
def case234_fact : Nat × List Nat × Nat × Nat := (29197179, case234_stock, 8, 11796515)
theorem case234_lower : Lower 29197179 case234_stock 11796515 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298421084418801, 0xb8a959c84f82502, 0x18]) 5 i.val)) case222_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case235_stock : List Nat := [30, 30720, 983040, 2164738, 4329476, 8658952, 17317904, 31457280]
def case235_fact : Nat × List Nat × Nat × Nat := (32471070, case235_stock, 8, 14948354)
theorem case235_lower : Lower 32471070 case235_stock 14948354 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x88000000e6816c, 0xb82b69c81089060, 0x18]) 5 i.val)) case222_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def case236_stock : List Nat := [960, 30720, 983040, 2164800, 4329600, 8659200, 17318400, 31457280]
def case236_fact : Nat × List Nat × Nat × Nat := (32472000, case236_stock, 8, 14948480)
theorem case236_lower : Lower 32472000 case236_stock 14948480 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398000000e6818b, 0xb82d59c81182500, 0x18]) 5 i.val)) case222_lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33554431stock : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def m33554431fact : Nat × List Nat × Nat × Nat := (33554431, m33554431stock, 12, 15997091)
def m33554431bounds : BoundsList := [case34_fact, case75_fact, case100_fact, case130_fact, case149_fact, case161_fact, case162_fact, case163_fact, case178_fact, case179_fact, case180_fact, case202_fact, case203_fact, case204_fact, case205_fact, case206_fact, case207_fact, case208_fact, case223_fact, case224_fact, case225_fact, case113_fact, case229_fact, case230_fact, case231_fact, case215_fact, case232_fact, case233_fact, case123_fact, case234_fact, case222_fact, case235_fact, case236_fact]
def m33554431forest : ForestFn := fun i => let w := (digitFields (fun j => if Nat.blt j 14 then if Nat.blt j 7 then if Nat.blt j 3 then if Nat.blt j 1 then [1855444219904, 2611390529538, 3092426866692, 29480707530755, 54151101939715, 0x61c00332d003, 0xaae003928003, 55800466898946, 81364115365904, 0x7b2013027002, 28587654823938, 28999989936150, 55800570683413, 55800668303362, 29068377112603, 29411972874270, 29000174510112, 27763257507872, 54563803127843, 29893009260576, 55800906252290, 81776868458538, 54564022804482, 55868971466797, 56281288302640, 81364720943106, 81432618360883, 0x7b2036632036, 82257252085762, 3093371232258, 81364855140411, 0x61c03b4a603b] else if Nat.blt j 2 then [0x92803b7a203b, 82669575266363, 0x626002621002, 0x63300262c002, 0x7b28027a2002, 0x932802928002, 0xab2802aae002, 2611369689090, 963431735376, 1856801640530, 2269123313748, 654277886038, 80987350982742, 0x7a205649f056, 27077035728978, 0x7a205d49605d, 28245333964882, 29069967704162, 81846525886564, 28245082351698, 28691758954578, 0x61c05232086a, 0x6208527a206c, 0x7a2052621852, 551651700817, 27077386571890, 53877984071794, 0x61c072315872, 2681963421810, 54634049261681, 28657919328369, 55046198423665] else [80678564819057, 0x7a207149b871, 2269111287921, 2682307776646, 28177235222662, 28658271627398, 0x627086310086, 0x9280867a2086, 620908146769, 277344288913, 80679133552787, 0x61c09349f093, 27077914534035, 54256462790801, 55012380270748, 0x92809161c091, 28658724565073, 53878772625569, 80679370125473, 0x7a20a149b8a1, 27832756633761, 0x6260ab1a1051, 27078378025041, 54256932552877, 0x6208ad61c0ad, 1789715959981, 53877438316717, 0x61c0b63100b6, 54255395438774, 54566405148858, 55011304935610, 55045663121598] else if Nat.blt j 5 then if Nat.blt j 4 then [55080026005696, 55492339722321, 80679975608401, 0x9280c561c0c5, 82260590704721, 0x7ad0c94a60ca, 81433943738449, 81880620341329, 0x7a20516268d0, 0x7a68519280d2, 0x9280517a7851, 0xf0d701b050, 27353992429784, 28659647332568, 2683669946588, 3095983612126, 28591077253344, 2615101489377, 81779938713824, 54154824839383, 27079384580311, 28281975427305, 80680578085097, 0x61c0e94a70e9, 0x9280e97a20e9, 53879678619863, 55082270935255, 81436191883510, 81848508768471, 0x6270d74ad0d7, 0x7a20d762d0d7, 0xaae0d79280d7] else [2203335159888, 2615685599489, 27835701457153, 53880383262977, 80680980711681, 81402536788225, 0x61c1014a7101, 0x9281017ad101, 3093729829121, 623089180946, 80681281036563, 0x7a211361c113, 29004335214866, 27835988336921, 27080257069330, 80681450406173, 0x62511d61c11d, 0x7a211d01a122, 53880676319517, 80681265948946, 0x62691261c112, 0xaae1127a2112, 54568317702224, 55461670924589, 80681718960429, 81025317841197, 0x61c12d4ad12d, 0x7a212d62192d, 0xaae12d92812d, 55457963184208, 55870284808508, 0x61c13e31013e] else if Nat.blt j 6 then [0x7a693e7a213e, 2204450337086, 80678019064126, 0x61c146496146, 0xaae1467a2146, 81781735401552, 81055969886539, 81369485701454, 0x6209514a1850, 82194186528848, 81369586364496, 81880606753109, 82292920469584, 0x7a215b7a2050, 0x7a6850aae15b, 0x7a78507a7050, 0x9280507ad850, 0x92c850aae162, 0xaae05092d850, 1861449052161, 3029696835944, 54157037855082, 27356394791274, 27768711651694, 81369905078640, 3098600980839, 54981839372660, 2617586090357, 0x6261744a6174, 27425297195379, 54569641529724, 28181211468147] else [27459875021184, 53882513895808, 0x61c1804a7180, 27356918051200, 0x6271801a6187, 0x9281807a2180, 53882295865715, 54603851848051, 80992132489587, 0x7ad17362d173, 0xaae173928173, 2618168627559, 1381234672024, 27769498558871, 81370791125399, 3510724354455, 556752093600, 27357331145121, 28181966438816, 0x6261a64a61a6, 0x62c1a01ac1a0, 54156978733472, 80683849548204, 0x6261ac49a9ac, 0x62d1ac6271ac, 0x7a71ac7a61ac, 0xaae1ac9281ac, 54639352435047, 54981609259447, 54261445624250, 0x6271ba3211ba, 0x7a21ba62d1ba] else if Nat.blt j 10 then if Nat.blt j 8 then [0x9281ba7ad1ba, 56287285666234, 81060650639719, 0x7ac1674a0967, 0x7b31677ad167, 0x92d16792c167, 0xaae167933167, 3023686549863, 2206824821200, 2275544170962, 80959395365332, 81028166771153, 81028200350161, 3100167508433, 557758702044, 27083493360094, 80684688409054, 0x7a21de61c1de, 1451111780829, 80684670034397, 0x7a21dd61c1dd, 27083713077724, 53884309080555, 81406462616043, 0x9281eb61c1eb, 29007992648156, 27770657858035, 28630085837302, 80685091062262, 0x61c1f64a09f6, 27839383634422, 29007606821340] else if Nat.blt j 9 then [53884661309952, 0x61c200496200, 0x9282007a2200, 55430247154140, 0x61c1dc4961dc, 0x7a21dc6269dc, 54158743495132, 27805871567374, 53884896258575, 53884963389970, 0x61c212496212, 53919263916562, 54572277123598, 54228495215129, 54262854951452, 54572377838110, 54606453936670, 54160128061966, 80995117283854, 971320195598, 54572510405159, 55809462632999, 55499805563406, 80686048961038, 0x92822f61c22f, 81785627716110, 81785661272590, 81475769317902, 81888086223374, 0x61c23b61c20e, 0x62120e92823b, 0x626a0e621a0e] else [0x7a220e627a0e, 0x7a2a0e928242, 0x92820e7a7a0e, 54573048877520, 54641768376904, 54195158909511, 54229552206407, 80995788366414, 55878719009351, 80995689259591, 81030049038932, 81442365901383, 54573352505927, 82266998096473, 0x621a4761c247, 0x9282477a2247, 55052096692807, 54573501842018, 55054538222178, 0x62d26231a266, 0x9282627a2262, 55876730413666, 0x61c26c31026c, 0x7a6a6c7a226c, 80684461515372, 0x61c272496272, 0xaae2727a2272, 81374451706320, 81062412337783, 81374518866554, 82199186115024, 80962269090256] else if Nat.blt j 12 then if Nat.blt j 11 then [81474730771071, 81887047584386, 82299362920912, 0x7a22877a21d0, 0x7a71d0aae287, 0x7ac9d07a79d0, 0x9281d07ad9d0, 0xaae28e32728e, 55811247344080, 0xaae1d092d9d0, 2622430040065, 560879293078, 2622463468183, 27086665867926, 0x61c29b31029b, 0x92829b62729b, 27773776753302, 53887379219106, 0x61c2a24962a2, 0x7a22a26272a2, 0x9282a27a72a2, 29491763696278, 53887182725804, 81856008118934, 0x7ad2967a2296, 3515794252438, 561382605492, 27361961657013, 28186596950708, 54162039161524, 55021688390332, 81409969054396] else [0x6202bc61c2bc, 0x6272bc620abc, 0x9282bc7ad2bc, 0xaae2bc92d2bc, 55399863636629, 53888068747925, 0x61c2cb320acb, 0x9282cb7ad2cb, 0xaae2cb92d2cb, 56292344468117, 0x92c2d47ac2d4, 81821631603349, 0x7a62957a2295, 0x7ad2957a6a95, 0xaae295933295, 0xc34295ab3295, 3036021993473, 27087873827554, 0x61c2e33102e3, 27431460807395, 27087974515426, 80689167925993, 0x7a22e961c2e9, 27843779265257, 80689050485474, 0x9282e27a22e2, 53888773341921, 80689369344757, 0x61c2f54a6af5, 0xaae2f57a22f5, 55813052912353, 54987951096573] else if Nat.blt j 13 then [55435146101504, 0x7a230061c300, 55056676872960, 55812583224033, 0x61c308310308, 0x7ab3087a2308, 0x92830802030c, 80689041695496, 0x7a22e14acae1, 0xc342e19282e1, 54232909193217, 80689906166550, 80689956545304, 0xaae3187a2318, 80999145368341, 81411613262622, 81377303835413, 81858373729045, 0x6273234a0324, 0x7ac3274a7315, 82304815495957, 0x61c32b61c315, 0xaae32b7a232b, 0x62632f620b15, 0x621b1562c32f, 0x62c333626b15, 0x620335627315, 0x627b157ac335, 0x62db1562cb15, 0xaae33b928315, 0x92db1592cb15, 81020291048213] else [81412200465216, 81858910622528, 0x6273434a0344, 82683494060864, 0x620b4061c340, 0x62134062634a, 0x7a2340633340, 0xaae3407a7b40, 82257243226944, 0x7b2353496352, 82271479163730, 0x62c3574a6356, 82649439478614, 0x92835b932352, 0x933352aae35b, 0xab2b52aae352, 0xc34352ab3352, 80691216461825, 0x930365928363, 0x93136392cb63, 0xc34363026368, 0x61c0014ac36a, 0x632b6c61c36c, 0x932b6c92836c, 0x620801c3436c, 0x62c372626372, 3107230786418, 29495503512438, 0x62d379621801, 0x63837962637a, 0x62c801938379, 3107398558590] else if Nat.blt j 21 then if Nat.blt j 17 then if Nat.blt j 15 then [0x62d001026380, 0x932382626382, 0x62d8014ad384, 0xab8386638386, 0x632801c38386, 3038874121098, 0xc3438aaae38a, 0xaae001633801, 0xab2801c34390, 0xc343924b3392, 0xc34001ab3801, 290298263552, 1389841433496, 81791646016410, 0x62c3991a0399, 977625260952, 2214609388448, 28465415979936, 29015173391268, 28602989151128, 2626778481575, 565509776298, 28190724121514, 27778489697176, 0x7ac3af4ac3af, 54991019656088, 55816139981720, 55815653450648, 0x62c3b832c3b8, 0x7b23984b2398, 0xab2398932398, 565845263255] else if Nat.blt j 16 then [27778793210816, 29015728612289, 55404007629760, 82204603605958, 28603559551935, 55404173804490, 54579523380169, 55404259337161, 3452068086729, 27779095200722, 54579674375122, 55403990901714, 82205006210008, 81379953132479, 82205091742655, 1802131153855, 978732549088, 1803399807970, 2215684735970, 1803466916838, 2628001596390, 28191645320170, 55404559729644, 1803601159136, 2215934796784, 29016515544047, 3452969290720, 55404895273974, 1803768959968, 29016681743354, 0x6323f94ac3fc, 28604465621984] else [55405063046144, 28604534205408, 82205742859268, 28604601410563, 0x632403326403, 29016985285600, 82618178782220, 27092907066336, 28604737152016, 29051462394898, 55027426198546, 0x61c412326c12, 0x626c127a6418, 29429570604047, 28673458226203, 0x62041f32c41e, 0x7a641e62c41e, 55405667050511, 53893503044623, 55852009702438, 81827973391375, 0x61c42b4ac40f, 0x92842b620c2b, 0x7a240f4acc0f, 0x7a6c0f92c430, 28638313106447, 28605373162548, 0x632434326434, 29017757062112, 82618952107066, 0x7ac439632439, 28193224025056] else if Nat.blt j 19 then if Nat.blt j 18 then [29428583941183, 29875257345090, 53892716061764, 54992229286982, 53894477669344, 80695073623113, 82241263397961, 0x626c4961c449, 0x7a244962cc49, 0x7acc4992c452, 56231141207008, 55473267221589, 0x7a64594b2458, 0x92c4587b2458, 82207237653472, 80693312039904, 82651818697824, 0x62cbe061c3e0, 29499536384992, 0x626c6561c465, 0x7a6c657a2465, 0x632be0aae465, 0x7acbe07a23e0, 0x9283e07b2be0, 0x92cbe0ab2470, 1836494040032, 55407041184884, 0x7b24754b2475, 3867426366581, 82207623505018, 0x7b8474638474, 0xab8474938474] else [1393733776279, 29018980271234, 82207907169410, 0xab2482632482, 56232010523777, 0x932489632489, 56232079205505, 55819568882829, 56231879451792, 0x632492332492, 83032480097426, 0x7b2497632481, 0x7b8481932497, 0xab8481938481, 2489332237441, 55407745778846, 82208344925344, 55407812961438, 82208412034212, 82208476021918, 82208514294942, 2626764874910, 982155109548, 1669366564014, 1806855869616, 295061030064, 1875608947891, 0x61c4b30144b6, 27095606600888, 1738087705776, 2631674234044, 2219122468014] else if Nat.blt j 20 then [673236141248, 0x61c4c04964c0, 2253488524480, 2665799115974, 27473531675822, 0x61c4ae1a0cae, 0xecad620cae, 2631976223950, 2219709662416, 28470501074128, 29020256888020, 55820852815062, 570576401581, 2082406532314, 1807594185948, 2632162346204, 2253467051225, 2287825216738, 2665788630244, 1670323029222, 28470902129896, 29020724954346, 3078102369510, 29020810503406, 27095557891310, 29020877548717, 29020911105197, 28469948998901, 27440411872504, 27852730402042, 29020963079420, 28196443657470] else [28230788097278, 28196512339198, 54619068761342, 54584860087550, 28608936158462, 55031284958456, 81419565622520, 27372079936685, 29433664267535, 29019703215277, 28677833794836, 53897881871636, 0x61c514315d14, 0x7a6d147a2514, 29433899150509, 53896153844909, 55820300741805, 81074709947565, 0x7a24ad4a6cad, 1841139707053, 3045803058472, 29021817136426, 55272610121002, 55822364362030, 0x6325284ac530, 27784999187628, 28884515579188, 54997980726582, 29434271393078, 2665770304819, 2700125324604, 3078090310974] else if Nat.blt j 25 then if Nat.blt j 23 then if Nat.blt j 22 then [28472428930368, 55273009603906, 55822830855492, 3490405623104, 55822917977416, 53896138638664, 55822985022636, 55823018579116, 55270529746255, 54242517773650, 55067154736468, 55823072126294, 2221991425368, 81386830169433, 55032895571288, 54998653367640, 0x61c5584a055f, 0x627558620d58, 55411077186904, 81833392432466, 0x7a6d527a2552, 54174220965036, 56235805295979, 55820283962540, 55479974823280, 0x61c57032c570, 0x9285707a2570, 55854650019184, 56266960610680, 82242924274860, 0x7a24ac4b24ac, 0x9284ac7accac] else [2661127736492, 3047329809794, 54174625219972, 55823958197635, 3459634636163, 54174737917322, 55824058828170, 0x7b258a4b258a, 29435601560970, 29847910532498, 0x932594632594, 82074715923842, 82624471836056, 0x7b259a4b259a, 0x938582638582, 0xc38582ab8582, 3047833105303, 1398599239074, 81800422073762, 0x7ac5a262c5a2, 28199295853985, 0x62c5ab3145a1, 0x62c5ad3205a1, 0xab25ad7ac5ad, 56236979692961, 0x7ac5b16265b2, 0x7b25a13325a1, 0xc385a19325a1, 574334608279, 81800789648826, 55412545709498, 0x62c5ba4ac5ba] else if Nat.blt j 24 then [2636053112249, 82213211891138, 82213274305977, 0x62c5c71ac5b9, 3039081735609, 3082897507786, 27100356101580, 82213443530187, 27787550848459, 53901069428178, 0x61c5d24965d2, 0x7a6dd27a25d2, 82213611326923, 28543465117131, 27787836057052, 29471178147292, 80701549512139, 82213379667403, 0x7a25cb61c5cb, 0x92cdcb9285cb, 3461357948362, 27788070938090, 54588651685353, 54176432467402, 53900936848879, 53901624690122, 55447817709044, 81836093564403, 0x626df361c5f3, 0x7a65fb7a25f3, 54210179263987, 55001320891902] else [55826005018110, 82626552186369, 54244537476606, 55034808288774, 55069168027144, 55344049079818, 56238506329612, 56238556761546, 56271760467471, 82247722558922, 0x7a25ca4b25ca, 0x9285ca7acdca, 0x92cdca92c618, 3462196808599, 55001824183836, 0x7b261c4b261c, 29850485335580, 0x63262231a622, 80977776027170, 82627038701083, 0x7b26284b2628, 0x93861b63861b, 0xc3861bab861b, 2637898634135, 576347883056, 27789245343280, 29438519174708, 0xab26307ac630, 27789394912815, 0x7ac63b31462f, 0x7ac63d32062f, 56239099921981] else if Nat.blt j 27 then if Nat.blt j 26 then [0xab262f93262f, 3451404912175, 55002509028932, 0x62c647310644, 54212226106951, 0x7ac64b32064a, 0x93264a7b264a, 54865056323140, 0x626651314650, 0x626653326650, 55002500089424, 0x61c656310656, 0x7a76567a2656, 0x9286567ac656, 55036861402710, 0x93265e7b265e, 55277373232708, 0x92c663327662, 0x62166532c662, 0x92ce627a7662, 54178482378308, 56240066659945, 55483531683396, 0x7b266e63266e, 0x930671332e44, 0x632673496644, 82662089500275, 0x7b26777a2644, 0x7a66797ad644, 0xab26797b2679, 3120251479620, 0x7a267d02667e] else [0x92867d7a767d, 0x7b2e44aae67d, 0xab2685928644, 0xab268792d644, 55897012512324, 0xaae689928689, 0xaae644932e44, 3485763055172, 54179150399120, 55278665074321, 80979732645524, 82079245821584, 82629131060888, 0x938690638690, 0xc38690ab8690, 80979981208471, 82079497479839, 82216936482466, 80692088874655, 0x9326a64b26a6, 0xab26a69366a6, 54179591193495, 80980190348972, 82217140930222, 0x9326ab7ac6b0, 80705443439511, 82251636459188, 0x62ceb361c6b3, 0x92ceb39286b3, 81001331238579, 0x7b26bd4a06bc, 82629744600765] else if Nat.blt j 28 then [0x6326c04b26c0, 0x6386bc9326c0, 0xab86bc7b86bc, 81035694147260, 0x6326c84b26c8, 82066486298312, 81049455513292, 82630008293070, 2640616543952, 80705928455889, 82286477995728, 0xaae6d04a66d6, 0x61c6cc4ac6d8, 82135199436492, 0xab26dd49a6dc, 0xab26df4b26dc, 0xc386dc4b86dc, 80706248819607, 82664753909475, 0xab26e79286e3, 82238281821923, 0x6386ea4b86ea, 82272643155690, 0x92c6ef4b86ee, 0xab26ee9386ee, 82616242112238, 82630696068852, 81806095996660, 82630729713400, 82630685697783, 2641354741500, 0x9286fc7a26fc] else [82665045419772, 0xab27039286f4, 0xaae6f4932ef4, 0x930707ab2ef4, 83043348589463, 0xab8709638709, 83062918711049, 0x61c397ab670e, 0x938710638710, 0x632b97ab8710, 0xab87147b8714, 0x638397c38714, 3054141388568, 0x92cf18928718, 82631375144728, 0xaae397638b97, 0xab87204b2720, 0xab2b97c38720, 0xab8397c38724, 0xc347264b3726, 0xab8b974b2728, 12813207]) 32 2 24) i; (w &&& 2047, w >>> 11)
def m33554431cert : MoveCertificate := [([([(30277660, 0), (1081345, 1), (64, 4), (896, 5), (32, 6)], [(2048, 6), (28672, 5), (1024, 4), (2162690, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x299cd6296418801, 0xbda959ca2f82507, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x299cd6296418801, 0xbda959ca2f82507, 0x18]) 5 i.val))), ([([(27059200, 0), (2164736, 1), (4, 4), (25, 5), (2, 6)], [(128, 6), (800, 5), (64, 4), (4329472, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6288308809418e5, 0xbd6d49ca117b9ab, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6288308809418e5, 0xbd6d49ca117b9ab, 0x18]) 5 i.val))), ([([(28115776, 0), (1081376, 2), (4, 8), (26, 10), (1, 12)], [(4096, 12), (26624, 10), (1024, 8), (4325504, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8928298ee6a96c, 0xbd2b69c9f089060, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8928298ee6a96c, 0xbd2b69c9f089060, 0x18]) 5 i.val))), ([([(25952256, 0), (1081344, 2), (198, 4), (792, 5), (33, 7)], [(6144, 11), (24576, 10), (1024, 8), (6488064, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082e6a98b, 0xbd2d59c9f182505, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9cd5a989418a7, 0xbd6969ca0f89061, 0x18]) 5 i.val))), ([([(25952256, 0), (3244032, 1), (4, 8), (24, 10), (3, 11)], [(4224, 7), (25344, 5), (3168, 4), (4325376, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9cd5a989418a7, 0xbd6969ca0f89061, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x398830082e6a98b, 0xbd2d59c9f182505, 0x18]) 5 i.val)))]
def m33554431links : LinksFn := edgeLookup 2007 6844 1970617 845207 11 (digitFields (fun j => if Nat.blt j 4 then if Nat.blt j 2 then if Nat.blt j 1 then [845571736797444, 0x6040f01030412, 0xd0201020c020c, 0x700000000020a, 562950070866436, 0x9180800010007, 281517993754629, 564058088604175, 285881713819930, 0x408080f000006, 562993205154560, 0x90d030f010100, 5629499534413058, 7713778304037, 283798554021889, 284777808068867, 5352426899112748, 5632811105517824, 0x5140600080204, 0xc000005031e, 0xb010417030b0b, 571746064008966, 0xe131100050f04, 5934103111468288, 290310379014656, 286998304724480, 6192453983929357, 847736350966272, 5070062947926538, 1142511894528, 0xf130000010204, 41794427886085] else [5352435488915457, 1138166403073, 282600359011892, 5910974561649152, 0x70b2a0d1a0007, 0xe110000030401, 7696800023319, 0x70d011424000a, 292491669012488, 7881299498894110, 0x5040f2d03000c, 0x7010401000111, 1099511759896, 302449675, 0x8051400093a14, 0x42f0d000d0300, 67100274591744, 6644465535257, 0xc000a00000f07, 282643378608137, 568477695017984, 292470092989706, 858752942214936, 844424930135296, 0x2422061a010100, 9289773944606760, 281493649753088, 18700321161220, 5635198991138850, 0x404020007000a, 4540670216221, 0x4141f020c0c05] else if Nat.blt j 3 then [0x9020f06040900, 5351353274992128, 0x601070e110201, 612428631245568, 313399503359744, 311376925297169, 4541039008285184, 0xc041205440601, 9570149511136256, 0xd191605080505, 0x440d0300000902, 3324573712910, 0x602060b210a04, 0x605020000050a, 8800388120576, 81839849985, 0x410000b000113, 288085056553991, 0xf0704001d0503, 0x36002c03084006, 564049599987716, 86336012545, 291387895976455, 845588900741381, 569551402505217, 4419722741539, 849922791973403, 567348419822340, 0x4320a07040200, 5632798860182038, 0x4000600030000, 5348024560261632] else [4462739527428, 294669153076736, 0x2a040424000101, 0x40d00002e011d, 0x61e2124303c02, 0xc1e10000a01, 0x5000703121b01, 0x8070100004b00, 0xd011000150601, 4796151661398032, 850021356668677, 0x80e0628011901, 0x3e011d0100130e, 0x6150100140813, 5067670584035605, 846671399354624, 26414082557952, 0xb15050b000106, 572858442974221, 0x60d0016090206, 0x5060400000300, 8730212536685325, 844588223171585, 35214674299136, 1116692152352, 17600777355278, 281483566844416, 0xf0102041d077e, 283803151630596, 24249605035059, 2216303794432, 4514624858750977] else if Nat.blt j 6 then if Nat.blt j 5 then [0xd02250d000004, 583870823071791, 314477505939731, 5917610269212701, 0xc130f080301, 0x4000201020905, 0x50005004c020b, 562950408450051, 0x60f040400161e, 35412156418820, 0xc0118000b0202, 564053760411656, 0xd251610120103, 1108403817220, 4819159466514454, 0xe04000e1c5411, 43268716298, 928095491327761, 299089007218433, 6757658627473419, 0x6030200031b04, 305664249364736, 0x27030612020401, 7888523550263556, 0xd2a0004090f3b, 7087477923971875, 0x6460d02200004, 0x7000008001a00, 296915702914095, 0x4050e1b02151c, 851022101612803, 0x903001f183f05] else [0x7030702070100, 24257976736258, 50714990675206, 136975108, 7318349680607272, 0xb0100016c100c, 4583868455714821, 0x60005544e0002, 0x8290d0014060a, 0xe1b180400000e, 0xc12020809003a, 3375912924478, 9629553286713627, 0x500444e070800, 848878950624776, 867540461289472, 0x95050103440b15, 6005567592204836, 5349235773016841, 565149480586002, 603696543040257, 18777917358636, 0x600181b040001, 9051253036613888, 8466239908282393, 0x534250e000000, 0x9000a09004f18, 565188739137577, 5371324823113516, 1207708549127, 8727927713695496, 0x6561741001c14] else if Nat.blt j 7 then [0x8010001000b00, 0x260045170a0008, 8804685253898, 0x2905090001013f, 5361231667139587, 0x251c240f010416, 9007237909513247, 7042453714569739, 8200192080740356, 0xb010a3c010601, 6196942057439499, 849926783249152, 0xe02001d046205, 0xb100a0000202d, 26397456936195, 0x2a043501212801, 294683111043848, 5631917701464068, 0x5c37021b060c0f, 0xd3005003050005, 7061102378622208, 0x4f140201322f3a, 56584634383, 28591748425989, 2199711144960, 0x7640709000707, 0x8090117840c01, 604783254572566, 0xd341205080019, 0x50c491503080a, 0x521180c381f26, 0x8003108780104] else if Nat.blt j 8 then [0x91623000c166b, 919196472514841, 4503752822096701, 284773562388992, 3328666764805, 8635285504, 287028374484485, 21028226990342, 5911034979156260, 0xc000b071b1d1b, 0xb3a0209270001, 0x412b2a0a003501, 0x5003313050007, 0x30021d0403620c, 0x2b032604740d22, 0x417267d281800, 286012006603558, 2199023259650, 0x68082204311213, 564092968897036, 0x611230919130f, 6199089742222848, 0xe01010904104d, 0x701141c000a33, 7367350710699520, 20981284601856, 0xc060501030636, 0x3c060000610503, 0x7df0022200320c, 9970109985456134, 6597103854081, 0x4041406021303] else [9080871718976003, 9317296868427284, 0x9b3601130e0300, 587154821415680, 5913225156760320, 0x26070010000085, 0x27020500024d03, 59374164861385, 0xb00083300190e, 0x40b1b06554900, 0x28000000000e1c, 0x6d0b0101880010, 886207352930320, 7599858767167502, 0x7d0f2126330011, 0x2e10025606000b, 0x53002d77101810, 0x4411623020032, 0x52121800006b17, 4795112028373248, 0x273c1260051e03, 0x970711001f0451, 5910983289216779, 6246407363297559, 7891483068666892, 0x82e0132050e05, 563002517225486, 0x32102b35011f13, 7895672640580376, 0x62701020f486d, 188089858]) 32 7 8) (digitFields (fun j => if Nat.blt j 27 then if Nat.blt j 13 then if Nat.blt j 6 then if Nat.blt j 3 then if Nat.blt j 1 then [0xa9861912b0aa2, 6478657791885841, 5208130761790165, 7342807354606060, 7363228049199279, 7534228180436391, 0x4e94024aaec73, 1672928167428, 0x93d5501418b10, 0x4ac00000d7155b, 5401093978718529, 6070645021606318, 928064712376320, 347899921826940, 976569893654, 0xb1b04b70000181, 0x7fc1e40b646ed, 0x47c816f23e40ce, 0x835c0000f4c52c, 0xbb825f0e70038, 0x73292e501f036f, 0x9b43c30000351, 0x5434326050407a, 7296596995740003, 0x8ea000032c8e37, 0x7110290480521a, 0x6e4aa70000213, 0xac40000001c36, 7059246925582046, 7265751899523462, 5449317335565526, 0x9f464709d0650] else if Nat.blt j 2 then [0x581ea122b4430, 0xf4899d0c0c2e5, 62384375341, 0x442021a988c9a8, 0x84a25d514752e9, 0x2bf5e800d0c64d, 994541017923584, 5348727195656461, 0x7ae422e17683bf, 6694069455554081, 0x8eb0000088c1b1, 0xf43dc3bc0944, 0x3bede5401820e9, 0x61384cf5518505, 740051588882178, 5177909767148032, 5554873140659948, 0x6b063915d04f8, 0x8628ebb75bd34e, 0x3bd95ea1701573, 1287957841517, 598478788266124, 0xf240a52755a83, 0x25e52710c04479, 0x82c959003831c, 7147234676178944, 5999721695497006, 9632174222086654, 387608805164051, 0xa8bbb1634c5e, 0x357c3670b44000, 0x26bc34d165c454] else [477021257941, 0x5a952ad34e4cd1, 7817635090211318, 571746092204314, 6368450181825879, 0x8987013338508, 0x24e409f455500f, 0x4c2c0002915498, 0x455046372ca5e, 0x41032413100c8, 93569112527, 0x4302390000e76, 6181769289253402, 0x4f45d3387c498, 6544356304339505, 219352367281, 7212965396103168, 7015450332277853, 0x645c02bb018185, 80915580, 0x85f80cb2658000, 0x78a011f10d13bb, 6443138299053821, 0x524026ab1ade86, 0x2c345175400000, 0x7a7d56d2418395, 563221148680247, 0x45891319688000, 7588490498719974, 0xf605f08448000, 46756516594, 1231587657508] else if Nat.blt j 4 then [0x3fe0df000010b, 0x56c56370000999, 0x4443bd046d5a8, 0xc5c1af157559f, 0x4142a54e7417e, 0x36f421497b84b0, 0x72854320ac394, 0x4ac12b929fc000, 0x27e90b76edd9bc, 7873711511806464, 0x8ffc5820b7c167, 0x23f84867b68542, 76504107650, 0x874ee41118ab9, 0x6cd52a0348dc9, 0x4e651ad35f5e42, 0x9dc00019640ba, 7740754069676053, 0x2c043fe00003f6, 9290336399299854, 0xa691af030847b, 0x84439b15c5ec1, 7322907847512447, 378599756529664, 0xdd0e238441ed5, 805593071913086, 0xe96c3f0d90000, 0xc2569a2d38cdf, 0x32723a40000a24, 0x83e9a9475d807b, 0x42450b0000009, 0x5844c811a24000] else if Nat.blt j 5 then [0x7c00000187d5b8, 5919980818891189, 0x24380ac7bf0bab, 0xaccd5ce1204150, 6810628878566674, 7538738668194690, 0x2ad8657948e032, 0x494d34c0f2e541, 6620453183789785, 0x88817e0d70290, 0x4aa800000000be, 370327112646965, 0x978cb5354e8d3c, 0x976870a0000426, 0xc4062e08e0c54, 0xd7409528dc4ed, 0x5f28280030023, 0xf801c93be9ef5, 6932095272502981, 0x8818dc40000000, 0x98881b4070402d, 474867369335, 0x54b0273000113e, 0x8543a144782b3, 9992653876593415, 5300929462649337, 0x527054f0000514, 0x248d453090c0ea, 0x91c043a3478055, 6456356718477738, 0x24e811c3191db9, 6343184592651155] else [0x59112ff09d4611, 0x795a04c0001031, 0x25183d075d6c46, 478103521357, 0x356452b4cba04d, 7797905708126225, 0x43fc42c177064e, 0x94e03282aad66a, 0x9944bde410c633, 6883233505482374, 0x4a5046c2be06e3, 0x8d000032d0295, 5889471511384589, 291536979078, 0x361069a40c821e, 0x34c4043456441f, 0x4fb8a74086d945, 9218457748979712, 6082498342033445, 5040265537209683, 24159191887, 0x4c001118a9ed6, 5770237023371913, 0x4df148747b858f, 0x27fc0da85e8dcd, 0x57d10d002d82bd, 0x4b5c0a208f452e, 0x2874017454c6b7, 6233311540970391, 0x43a42ef3750042, 0x80ce920ae0c74, 0xed83b05511d7a] else if Nat.blt j 9 then if Nat.blt j 7 then [0x78f427f0c54274, 73337688471, 0x86700002680085, 348658000106963, 0x94b555f0002c03, 2014888412491, 0x481a0de24d548b, 595605198029237, 1267690751555, 234905423076, 783723355835803, 0x53ca63009c9f8, 0x6d441e533a9474, 0x952413e0c2861e, 0x4d5c2210e7ce35, 0xf965a70000115, 213306786477, 213147205724, 6766507576580171, 0xe00001209534, 0x4a8c52d00cec45, 0x7a09370b95a6b, 0x71600009149e49, 2114734530155, 0xbcab46724646, 6096020777476865, 0x9175669024898a, 387623896108, 0x91bc31e55ac522, 312385077592064, 0xc6110c41f0cba, 0x6555de39d4047] else if Nat.blt j 8 then [325885594170, 5392285049192569, 0x2afc06557663f5, 6650117176165073, 5845431789109264, 7600762410696704, 2553478399518, 387889233920, 0x9d400008086b4, 70689005568986, 0x4741d907c0a9a, 0xef85481544381, 7683717984420299, 0x3175685166c33c, 0xd065b1038ccf, 6136758530777501, 0x4bc01cc1a481b7, 0x6e186b812f467a, 9135246812, 418181700749838, 206426867222, 0x3e21e41c084e7, 0x54c0bac03181eb, 0xba93454738edd, 316373616880, 348176061790, 0x3928343701054b, 0x54ac27205942d8, 0x3e41f4968de44, 5585801194771790, 7648325308482489, 0x3c701408fbc4d2] else [0x24e03cb04b4081, 0x3f01e911a8000, 0x37b81f39240dc2, 0x27f844d069c4e4, 0x40030d0674292, 0x5e05128491698, 0x49e547550d8db, 0x826c00012d024c, 9667686118704337, 0x4cd51a5035168d, 0x73083252ca0696, 2384311779640, 6249685657142119, 0x42789d537559be, 0x71a138b8f701b4, 0x4aa068a672c02a, 0xe7820a10a816f, 6802365474802918, 0x71c55581d8000, 0x31a864d0f28a50, 0x43ac390041c000, 0x34c047a23e030b, 0x8c0edb0dd456d, 1465437980742, 0x4a16532acdd53f, 0x7af244991ccf02, 0x239800012bde2e, 0x48946d9114412b, 5277953001341303, 7957651276760638, 7811248758460820, 0xe94ce17b74493] else if Nat.blt j 11 then if Nat.blt j 10 then [5730744268062720, 0x70ed642184065a, 5529445327243538, 0x404ac5e219d338, 6535659306566122, 7424936261142050, 5779331265839843, 7437096758478392, 0x952af7a10602, 6843844363111830, 0x334c8ab43cc199, 5423134456676352, 0xf1c42f0000000, 0x5adb030711bdb, 303630573523062, 0x960000180119b, 0x6e2003d2358721, 0x24a50ca0fec000, 0x260901b2df801d, 1735436539233, 0x68025103d93bf, 0x58d1c3c00acab6, 0xf30e13080859c, 0x7d432801cd308, 6091294445683126, 0x9401c56197423d, 0xf0d1a905d0660, 0x6ad5d99000007b, 0x4d1185e0484c7c, 0x43854e4314657, 7793510576839514, 0x3b544be2788000] else [0x879416f89d0066, 6729409004799405, 0x710066f15d9b70, 0x71212a80fdc9b4, 6453197234340727, 0x58ac4b20a521b9, 0xe44b6c76c0662, 5195054578666588, 0x76680d659b440e, 0x25ac07c14405cf, 448984896237, 0x393857b8f84683, 7467970500907952, 0x89000009f10a6, 0x879c380769c7c, 5638295639786385, 4908898789410477, 0x99184670f7853f, 7661485187650684, 0xee88e3ace0540, 222323612502, 690598008415716, 6130876842476683, 0x87e42e41744b7c, 0x7c4000010f4b54, 41635971072, 0xf8df90000000, 0x4c5d6d10000a1d, 0xa34a810139c72, 0xacc01960c3d165, 0x34989b57a686ae, 262338382090] else if Nat.blt j 12 then [0x431c4c80224541, 0x525c07e14c81fc, 6262958921547776, 0x54bc3330f9c000, 54231171664, 0x6c2c19f0dfabdf, 0xa04000618415a, 0xbac4a5b11d2e7, 0x6281fc26c0377, 9996914076752969, 5880405239092729, 4622507254645946, 0x253de0e28f0035, 1476756964712, 0x6d10a4e12e42ee, 5916409614129792, 0xa640000edc4b7, 743635226821576, 0x73e84a0f30000, 0x2cec2501b6854f, 0xb0058802241d8, 0x871d53219d4107, 0x7c8537116d0aa, 1116435611958, 0x271dc6d926de2c, 79726765644, 0x84440000a612ca, 7609970157683138, 0xd5ccb50000513, 6729149952638976, 4538784027134008, 0xeb1b0a0060641] else [5314091899946087, 457961429703114, 0xd400008b1b4f, 0x847d11f6c9e84e, 4771978179839542, 7411020830084585, 0x4ec800027ddb6f, 6766217133673595, 0x974821809c4016, 0x5e4000100caa6, 0x27955473c5a039, 642116322233, 0x31180001b95106, 999840755106017, 0x5c54360267c09e, 4556720071280120, 6166353804017674, 475232513098619, 0x798f1f58002b5, 6434500422664192, 6999190392017654, 6523157674968180, 823417218465792, 1958828803299, 0x6f8070036434c, 0x4cad58104c4604, 6267865103944852, 0x84605d09120922, 1480424095989, 0xb762582ee426d, 1472172425419, 8028739] else if Nat.blt j 20 then if Nat.blt j 16 then if Nat.blt j 14 then [7934151613874852, 7850513028351717, 5203308394629299, 0x2a946a801cc9d3, 0x34d01cd6130585, 4649645455656643, 4639939069215829, 0x71445301184099, 0x4de449916d4000, 0x77c800a19992e5, 0x23a401245c029c, 0x6feec6310f81ce, 0xd740e5187109b, 9537225402963619, 6579731574484757, 0x592d67401d43b3, 0x94cc8606b59ea3, 6034697754773232, 5486701011681398, 6782252180602969, 6161980989640919, 0x2abc40814f6002, 4604786659462354, 0xb5c02112d01b3, 0xcb81621774cc9, 0x7ec9bd76e20e0, 1305160263205, 0x442e1851cac3d3, 385064847637, 5797381910633653, 286689068299, 0xfe018d8a8834d] else if Nat.blt j 15 then [0x8a046906a34206, 0x53f1ece37e9daf, 359182697292, 5345739646802572, 0xe58d3235cab46, 0xb5800075e48b2, 5924168724660224, 0x25680000d1c415, 0x3b10cee066d04f, 0x44f000016bd3ef, 0x9341d80a68000, 0x63819c1084c9a, 7020541221225251, 1517097829071, 0x783c4f67234ac3, 0xbd040019c01db, 0x86ac3e82b0886a, 5674352163325277, 607410239269665, 0x78201711b10000, 5972826086524662, 0x83fc4830c44871, 5929011776283776, 7165221200791293, 0x3af00006080d2f, 0x36f22a915512a3, 0x701462b0270655, 6535670645244097, 0xa293bd0ef529e, 0x6d000f1578c269, 0xacc5eeface80e7, 230061642316] else [0x48144d801dc067, 528079650827421, 0xc5c6121c344df, 0x2eb9e2718f041c, 0x4e603a44c79662, 580542179770666, 0x989012e86a6263, 0x28185e026b0556, 0x34dc0002bb8000, 5955070680680140, 0x6d643062828081, 7819770042504893, 373991663357010, 0xc1c4de0ba15f2, 0xfc59c167003a, 0x632c070cec487, 1475877700229, 0x6e3d1f5177850b, 332425416195, 0x86a01994a19047, 7674893002589806, 0x7162a8593a3f9, 0x2ecc2e70cc0f11, 523939606539347, 0x3158da9280856c, 0xfdde2f2984b39, 4935320906828036, 0xb540e249e0571, 0x2e94c58072c493, 5968238272316101, 280792044972, 5137217630504363] else if Nat.blt j 18 then if Nat.blt j 17 then [0x2f800ff548c0b2, 0x6f640120d21594, 0x4bbc40788159c0, 0x6446e80002530, 0xac813f169461c, 0x4ea80003b4c366, 0x4386c30001add, 0x371e3a655700a5, 0x4dd01b80075504, 0x4155969141e40, 334774669899, 0xb2464404d4dfc, 0x5be437c1051626, 0x94c1e119d4725, 387358038735, 7287580533801859, 651362950631724, 981782830929426, 0xece065220d, 0x32c44101718675, 5811030638337090, 0x72a43711130471, 0xeb831316cc0c5, 0xecd54d23b2106, 0x6cf12360a8c68e, 158671942, 0x31f82f302cc8d3, 0x73246bb5434671, 0x6cb05251931b55, 5361651444401293, 0xeba3748468, 198931251627] else [0x6c3c69e17f8591, 0x51f513f0b09009, 0xf90000006cb72, 0xd163fc1080359, 0x87a8e262a60018, 4741240463951106, 0xf065420b982ff, 756464027665775, 0x4e965050e84a66, 5115633598693376, 0x6dc4c723c40b7, 0x7979bb5af60504, 0x67400000900347, 9650477480714627, 235698913852, 7376147890209067, 6227633899260161, 0x4ed85c414a072a, 6289236058178548, 3054268416234, 1845244543140, 0x4cbd1ab06404fd, 0x6cf8879b249452, 0x49ec50912f05c9, 681756580141780, 7512275241681608, 2561418969088, 0xe34d330001158, 0x439c0005a2824a, 0x4988df34a113a, 0x3f468256c8658, 5981472128450787] else if Nat.blt j 19 then [5840652499358377, 0x8abd6fa000003b, 0x94345dc8644630, 6325876968789473, 0x40541fa212063f, 0x2e1832f4bf43df, 7641299149832794, 7253553952102436, 0x4ee045900009e0, 0x54b80000ffc000, 4591914641327609, 373833958295107, 413141204992, 0x407450a5554205, 163219309029, 0x3980000a98563, 0x8ea4dcc0000000, 0xb1646c167a0000, 31749718764, 0x53cac411d4000, 0x3be0ed16f84ff, 76787336409, 0x6e4e2249003e2, 0x3fa1fa1b5539b, 0xf00da579404b7, 0x6159c3000037d, 4743211871130949, 22577396, 5150112489521868, 0x581c58758d43fd, 0x592a04114b066e, 0x79e1d6e0bc451c] else [0x862400057a43c7, 0x26786947954000, 0x91500001a2c495, 0x3c4c312062c0dc, 0x83caf509201bb, 0xc504f2337554c, 0x64c21f00000a6, 0x7a704f12a11696, 9985656302060212, 6228066065656960, 0x2c9c00034e0978, 0x5a780003bb21e7, 6131176013992432, 0x4c1c64912ac000, 214063563995, 7116039254968398, 0x4e41e24bc1d5a, 0x69c400045c013f, 0xb12421a0ea85f1, 0x2bec3a90000233, 0xe100000e8c491, 6109366625026048, 0x3b2945b59940e7, 0x7c5dec708f054e, 8017638973670495, 0x512653f000045b, 0x49863502c0081, 0xe4807d8eaa456, 130999944816, 6834718488118663, 658328326393, 7927243955252340] else if Nat.blt j 23 then if Nat.blt j 21 then [5578806996928955, 0xb1c2970cf8b34, 0xbc446038e9c672, 0x35b043583165ec, 0xa79b98066a3af, 0x56740001114000, 0x8fc61d134da7c, 9521770708648280, 5629793204897022, 0x5599cc11434453, 678089654945, 0x48486c90684261, 0x2aa446f3934447, 0x25d41e71b4c2ac, 0x36a06d415ec0a5, 1458157715456, 6926984469824099, 7081221854642590, 0x33a44ed109c5b3, 0xdfc9254904579, 0xe9822e1431ed4, 0x5834a3005f4a4a, 0x48ddb11080656, 157068331579, 7275272948580790, 0x704e18285acd5e, 0xd8a2aa15f8596, 0x91450cf2180163, 0x7fc5664fa4000, 0x882c6241628953, 0x64f804900005d4, 0x920419f52581c6] else if Nat.blt j 22 then [0x76b82dc00004c5, 0x32ec4b11a0437a, 0x8dd817bdd11d, 4908367566930669, 0xb9c13c103600f, 7208539176419856, 0x277a0ce0cdc2d4, 0x6de617613965a8, 0xa746bf0cd11b2, 0x5ae02a223701f5, 0x42dc68b17988e6, 449058813364317, 887984490824, 0xafc05904b0182, 0x4b200002480079, 0xa00842d2e10430, 6658731394420795, 0x591380000139e, 0x81c05c4af4536, 0x8600e300000456, 0x86222e943f40df, 0x7b40cc7a40868, 5375005273621475, 0x5728c4d29d411f, 223087394816, 0x4bc80b0464429e, 6902474712421863, 914718493309, 6891902116203117, 156512241318, 0x274d5a18ff9643, 0xba400801b507b] else [0x55b8527197c636, 651207047103282, 0x575c06d975c4bd, 5988296388723318, 1323390262811, 0x8fa85cc38f2c94, 0x9940000e88508, 0x3ae517a8454327, 0x57b0ec717cc03f, 2405721522276, 5608794126614545, 7432723890734348, 0x2be8461950e0cf, 6399646016030948, 7483323273674775, 4919323759284983, 7248021237861686, 937067382279717, 9519606637478776, 7978056393770709, 638478387476, 0x4ac400d0aa4259, 3044705797759, 6167020967562991, 0x6a1e63a8e951b5, 75173512483, 695547423768835, 0x8fb8ac507f434e, 64980714841, 416101894660, 0xf0c000000087d, 0x7bc026f02ac6fc] else if Nat.blt j 25 then if Nat.blt j 24 then [4521191813416704, 1734366200864, 0x56000010465df, 0x5770c531b1925f, 0xbd80cc00005bc, 0x767c5fc0af4469, 607215903000170, 0x732937d1794004, 7962027290936707, 0x2aec70dbae01ab, 5524081786063697, 797214675108542, 655578451001743, 6509242099761570, 0x72d8a2f18244f0, 9945011539886759, 5235936113550327, 0x4844684edc25b, 0xd400009e00bf, 0xd795250d94631, 7127442146771609, 0x2e3c59014b513d, 0x65081c3252e2ed, 0x277052a0eb409d, 5862616748246557, 6452094766140818, 7037252390684940, 0x97a59671604000, 0x2c260fb09b0543, 850146758082790, 9637582614528000, 0xb006bb073e48b] else [456199854852, 0x32006d60000000, 435882876625300, 6822029812762267, 0x4c306f00e3c1be, 7791247351960073, 0x31a453418ec3ae, 4653307226817049, 6052580235432299, 0x6e140007175db5, 5476145856692224, 356603886830420, 0x990d958a950a6, 959237731344643, 0x2d186280578000, 0x46430859c0131, 651242101197, 0xcc3ce1a88d3b, 0x48901710000000, 0x699c64008a4c77, 4583741586948454, 47548818742, 5764466737727717, 0x54f9135521dea2, 0xbfc5790f50000, 0xc406c70110000, 188561474724, 4656195028770168, 0x36904dc1131341, 5053825481932833, 0x93208d243c04c, 0x56ac44555bc633] else if Nat.blt j 26 then [5864705746068139, 0x7982309495507, 0x553c602060e529, 0x24551b60f78da3, 134824757537, 291817259083, 0xf5858d06a8598, 4947891736495117, 5453952738706665, 0xfec3882d34208, 537029032641517, 0x78612b02612bb, 0x6b2c5491a7a0fc, 0x33792110002553, 0x33c85a00000417, 0x2d5518f00004ad, 0x4f8154b00d09df, 0xaba83071b9012, 5598860590113916, 6936064842942601, 828592072281544, 0x7ae800085c1b72, 5893420181307949, 0x5ea19e24d830b, 0xdd25dc0310272, 6580930084866761, 950060385716, 0x26ac07506f015b, 0x43d440a41ac3a6, 4692825708373323, 0x593491803d0005, 673702750864090] else [0xef9c452611d82, 0x4a7c1d5199005b, 222305223022, 0x70506c10e045d5, 0x69c34b0514000, 392542299411215, 0x581845a0b8064f, 0x5925c550a602a7, 6258774931292160, 0x4faa196000096c, 0x8de4891bd8c4e, 0x609eb223dc361, 0x8eca5076ed0546, 7353776723592871, 0x86306951880287, 0x39d16f8193969d, 0x28d4d4e55f15da, 0x877841c17fd250, 371570574953, 0x9712a72229505, 6262998352003678, 0x4a7536e431569f, 5291178793337645, 4742258368168967, 7393427599001235, 639133566290223, 0x7048f24ba8425, 0x380a0f30e3024f, 6267595869537089, 0x38ec443315c073, 2211927411987, 6276094792778569] else if Nat.blt j 40 then if Nat.blt j 33 then if Nat.blt j 30 then if Nat.blt j 28 then [0xe2411300005cd, 5753031274529527, 0xf645ae193e820, 0x485c6a304dc090, 0x93f6c690f09473, 0x3a586fe18342f3, 0x28007170000494, 7372972835521667, 4604881130234336, 0x3cc104099093f, 646606532794473, 0x71fc2ea1c100e2, 0x6f7038206ad5e8, 0x24740f6161c04d, 0xc7c02b76da1e3, 7173215749867807, 0x583c47b000092a, 129145788, 0x5501f7108c450, 44383277027580, 6765107962872920, 0x40e45731474ac6, 5275350006595726, 1349519928, 1413399872664, 4842376751598058, 9460198066389868, 0x9e844a12444cf, 0x548e111ca4254, 0x370d11200011d0, 0x4e80000000000, 472449534056] else if Nat.blt j 29 then [7807463222940331, 7877914955761141, 7507908592829590, 0x79ba144075061f, 0x35106c433fe10b, 0x23a800047cd528, 0x9483ed1c8c000, 0x43a84f6168082c, 5321884737230338, 0x352550507c05d6, 0x2b223f61bcc44b, 0x80c42a18441f4, 0x87fc02414592fb, 0xb151eb4ffd141, 0x79dd20e000006a, 0xb041a658bc496, 6245660147074268, 6412351831376699, 0x340024e5460a43, 6896507373479387, 0x354c71517b40d0, 0xac89d9b13468d, 0xee1e48795166c, 0x66e858b182c470, 0x4c2645517d84b9, 0xcb83e9082007c, 0x8f84352ab23f4, 6154169525011793, 0x69885150881b4d, 8004792816697344, 5771679349359892, 9605421373852779] else [0x84741a33544000, 0x5c8aed141d455, 355198274929, 0x4b6c5c0d8c401, 0x4a9c4f4129e1df, 0xb5919e43201bf, 125436989753, 7771568859660886, 6828322348599070, 4692854193674456, 5168192667124075, 0x609c8d90418005, 0x28fca764b583e9, 0x94e8cb44112c71, 0x51591a770f9676, 106621211059, 0x6cec55c136829d, 0x49d800016fe55c, 0x9112dd617d154, 6760129542734394, 0x25dc0006e892a9, 0x550024091c3d0, 1287461334116, 6808314533348381, 0x43eec5a11c84fd, 0x965800014841b1, 0x2af0568577c583, 0x4ddc232166c424, 0x7042e118402bb, 0x3130957152445c, 4728774839502075, 0x31955800ab40dc] else if Nat.blt j 31 then [6403657486664351, 173963427840, 0x94f029b4bb40b1, 1290380388402, 0x9e41b917b83fb, 5211685170434463, 7860812894309231, 7168975268086018, 430033607430, 0xd9066d27686d4, 0x574400033c4000, 9600935609861356, 0x76785d5022c5fb, 0x8a6405d0ac1592, 819761773, 0xb404ec00006de, 0xba1c71157c000, 0xfd85af87842ab, 7340666581419618, 862382196232866, 5107686938076063, 678283092214292, 0xf3601704f2eb7, 6456930644476766, 0x55e00007858096, 0x9e96400110b2d, 0x588967325d02f2, 0x51c90822900b21, 4508439836837539, 977468021093, 0x393c4eb0be857f, 0xf5c00017ac0d3] else if Nat.blt j 32 then [0x3b19e9e0558aa3, 0x806017718fc18a, 4855507781386240, 0x36b25cc1264243, 4637507066581133, 5480222326531370, 0xec000183431b, 96844595676184, 5396549015554530, 6624719704802428, 6698224897675946, 0x3240000147d5f5, 0x4949b3bb145e0, 7895498528394643, 0xd680c01758722, 0x4da44c104f8e7e, 0xd6c2d500e84fa, 0x55d8cb606a0000, 0x3799e9748090c7, 2085481580179, 0x443427c0000457, 0x96245b6b545e6, 295818617858, 192828589686, 7921119610126336, 0x392c3ba16b81f4, 7024267391877120, 7767700165223827, 1155365240832, 0xf9d54a237050d, 0x6dc56d300008fa, 0x86ec4120874566] else [6487243206246400, 6118354056168095, 0x8eb889102bc020, 0x85e00001a58d4a, 0x98d400603b0dab, 0x25cc0ab169a5c7, 0x38192c30974129, 5053810735307106, 6768917338726785, 1300054432762, 0x81ec000000163a, 0x2e205be1784506, 7063262697652224, 0x6988991030473, 479436128256, 6493043782434936, 7666901568454719, 0x93ceb80000d7c, 0x59ca0d90b891dc, 5735429546132910, 0x44843a8573e1fb, 0x75812201c99c2, 971843883932, 5132941461496524, 7618943158013018, 5304497527151443, 0x588c0d618c825d, 0x23ac5a81664096, 0x7184ae4108000, 5744749091438664, 7736163821011651, 0x55ec62e08d4058] else if Nat.blt j 36 then if Nat.blt j 34 then [7223151192858237, 0x5f925e40443f8, 0x76606801349375, 0x80254458a421d, 0x84100e0020dc5c, 0x23f41593688143, 0x717d4892a15cba, 0x94380f1030c261, 0xbec09a0ab441a, 0x9e610c135d10a, 0x49de5300d548a, 0xfc42194040497, 0xd003d013dc6cf, 0x784048633a0000, 6951928022663168, 4635630429145510, 0x6e9c9b00011c5, 0x2ec809513d50ba, 0x79c40131530de4, 0x76950713a15fa, 0x2bcc387493c000, 0x48055e136c072, 6139810722973441, 0x4c4000008e8149, 0x9aec5f7a280b3, 0xace423d7aec00b, 5242530247921083, 0x7c499c1165c82b, 5138132803896997, 0x67202de0ed0a3d, 0xb02c4c6107dec4, 0x7bd2220458872] else if Nat.blt j 35 then [0x6f870401f84d5, 0x6cf453daf80881, 7749433425698371, 1203944671364, 0x6db150416784f5, 0x45f41410000000, 4578510031033893, 0x97c48ce1be11f8, 0x9c48fb07c45bd, 7916906242393108, 7085315216015360, 0x7b349e100004b6, 0x568808600006ba, 7157088698571560, 0x81df130038665, 0x61843f3260227f, 0x444056a13a6545, 0x5a6c0f00000000, 6786542526323795, 0xd34278098abdd, 0x9ec0403adc1b3, 7575935519933196, 7296359167353132, 17720777654272, 0x838c49800002fb, 6753570054063861, 0x924a12161a23fa, 0x81906130fbc000, 6862696071464145, 0xdc055b16ec9e4, 9203739411153007, 0xb58691403245c] else [5559150001756476, 0x44655a63c60cf9, 0x8bde095660221, 7569138172039368, 0x3dc4e018ca197, 186567165092, 4684380465906631, 431008578915717, 0x83845df8c3461b, 0x86d2b80000722, 5790796237185860, 5871392643228669, 0x2efca1c01b00ce, 479716021820, 0x23b80db4a66c42, 380376760320, 0x583a3f82e9c6b6, 367271904455, 0x7bfc40a2b6054d, 0x98d1c5b092dc46, 0x43c24607bd49d, 0x5a911070078cd8, 0x29181d100e4f10, 0xbc970367533a, 0x5840b220ed855e, 5410391028843057, 0x9c067c8f8814a, 0x55615b50114000, 0x8721a0709de3e, 2596334994477, 0x8ae808003e92f5, 5537625635668437] else if Nat.blt j 38 then if Nat.blt j 37 then [0x4ecc6e4175ce2b, 0x4d180000000664, 5292872088818183, 4049535410, 0x760df87148642, 0x359c58e3630713, 5651737264260408, 0xbf209e09200fe, 0x25c80000000718, 7584631756811227, 0xbe030c0001719, 41533877, 0x6f6032076c8017, 0x31244020c10296, 0x4b1585346c04ea, 7350037483677000, 6145004061982868, 0x7ac00004ec000, 0x2cf44aa06a43a3, 0x73007555009f6, 0x2aaa187759819f, 0xd861934d60000, 7448030320902596, 638115480582, 0x482055228d182d, 0x7560ba6149852d, 0x7a609e00088f15, 0xa7132600006d2, 0x72d000013a816c, 0x3410ced279c1f1, 6989102052286228, 49684513801] else [0x78002e059450f, 0xfc88d9134e67e, 0xa404605384f3, 0x5200ec808700ca, 7613018567726249, 0x978056110f0441, 5028744581972726, 409818733936, 5499457343995904, 0x673856b0000458, 0x32d43041675e3f, 5576810849983456, 0x3ec00034e9582, 0xa8060e2b00cc1, 0xc6c00031546b3, 0x26e43e80f8c45c, 0xe3959a00fc180, 0xacad6be185c5e7, 6665307415773504, 665940877429348, 0x4d41b00220707, 7525244221559773, 6777684153637853, 5922134534753762, 0x38a45c681383d1, 0x43c17c000105e, 0x6684e0417e44f2, 0xac8a471123c000, 101925497, 5642946003080485, 0xde42fc3bd423c, 6404219561051609] else if Nat.blt j 39 then [0x376de62124447d, 0x8f755dd2deac8d, 7230673122134647, 8022036981549439, 5287773064137278, 0x749902566d3be, 0x57b561b91d1bbf, 0x54c405f3368688, 739210990502501, 5838170046660633, 75986342212, 0x242c46310ec515, 505861014128400, 6627856104030759, 0xdc01c38994ec1, 0x812e5a90abc900, 0x869ac0e1925db3, 0x9739b5011fc1b6, 5744736482820103, 745305829999290, 0x2be400016d1690, 0xf7403e94ee53d, 0x2bd02930d6ccaa, 7891341815840794, 0x5204230b80000, 0x614145f0d40000, 0x2d91dca0cf545d, 0x3585ee405255ee, 6329644512313344, 0x4c013428d88fc, 0x61acdf116a8672, 0x578007f009469d] else [0x6df869f97944cc, 1970341282489, 0xed4a4124b43a2, 0x5a886c194bd1f4, 6311679945576742, 135833233447, 0xfb45f501d9b82, 0x85fec9a0240705, 49867075995188, 0x4f410017bc85f, 4670822639977529, 0x9242b3101040a, 0x550841c1124000, 0x4a940610000a33, 0x35006534db41ef, 0x276ec652790663, 143906522317, 5438455920541716, 0x363c68938eac70, 102823550667, 4719335603683488, 7533919480668359, 0x33940009650ecb, 0xd4000000020f2, 46736785408, 0x62845d0000000, 7421585168909948, 0x45980f70a0a3b0, 325762298536928, 5299913729917585, 350069523311, 0x31dce3211544c3] else if Nat.blt j 47 then if Nat.blt j 43 then if Nat.blt j 41 then [0xd14ec547e4857, 0x4a901f218bc2c6, 668699318288564, 393526379690, 4589248541852091, 0x8428712027c112, 5097905281467760, 9416649236339796, 0x459c0bc00004e5, 0x6ee02830ff0175, 0x58c56e45cc0b9, 6544770489630847, 0xf144f7acd0000, 22730103, 0x5895efb59b8267, 7177671498793700, 87960997421532, 5634172486681472, 716881726980096, 4873978826638039, 959070785848773, 0x33555720679d4c, 52884470334157, 2019981394391, 835672342728006, 6761, 62561321249, 7067949065587803, 0xd441dd11ec000, 0xdf017d00d8684, 0x85cd1d55a06db, 7983121768612820] else if Nat.blt j 42 then [5691214993818417, 0x2b053783b5845a, 870560170760, 9447003921825792, 755651790314, 25871584, 0x82a865c14cc278, 0xbb090af1c945b8, 945994604529021, 57441969455860, 0x29ec1a701e49aa, 0x401c07185d4154, 800444473722959, 0x43385192e7864c, 878257551180283, 0x23cc09d487e48c, 0xd8586700881e3, 0x90a2ec46d03fe, 0x85d8b2b44a1d77, 0xeda57d9554, 0x50816206fec5b, 5247237538207779, 5937703998817707, 0x7248d1c19cc480, 0x848ca724c846f2, 4531517185540178, 0x449e17908bc4a5, 0x9c05cf37580a3, 0xfc80e12b5c51a, 0x7601f1c00002a0, 0xa740000914244, 81200921940470] else [0x8254d481215858, 0x5742dd1775e60, 4976049388654259, 91564081152, 0xf4d8607f9157, 0x32986139656592, 6782017044430848, 4525885675798557, 0xcac6d03b086af, 7903327702859776, 7635292768752559, 91640725504, 0x4ba413d0cb028b, 0x61a81e100020f1, 0x41204410f1a540, 7227326693359720, 0x29709fb4f84a5d, 0x8bc058554f12af, 6061079591387515, 0x362426a72002f5, 528232126071347, 0xf08686090496a, 0xb1f8f1b1c70101, 0xcd42ff58a0006, 0x86a802800004fb, 0x6fcca585dc000, 696606884677, 0x40d02f902a5536, 809516780027904, 0xd94fc15142fd, 2969190777016, 35433480457] else if Nat.blt j 45 then if Nat.blt j 44 then [4899727962555790, 0x9b4d6848554ab, 0x8ac2801994008, 0x57603af000019e, 9764963157542445, 44028447123, 7881987364146709, 2271845765656, 0x87f900909a05a6, 0x2649a6c76703d5, 4541810932303426, 167306362880, 7076469764877322, 0x529e5f06e029e, 0x3b46291ca1adf, 9374373879140559, 0x660695265d552, 2503170164797, 0x370253e145c064, 0x4b0a12208d84bf, 5739450774519868, 0xd10d3558b922e, 5146985212313683, 0x3c483ee979c000, 4728586141499910, 4830175324920529, 0x6b8444b15a5634, 0x43d00e446dc3a8, 5176692686078312, 141026392, 22561719307, 0x913c12f710c5c2] else [5828261770543104, 985576162163, 4710883197094114, 0xafc2162bc9255, 0x335d04e0044000, 0x42a83051aa870d, 6104704959782934, 0x78cafc0566826, 6504829997813084, 0xed4a600c84dd9, 5005072581478035, 0x407022006c8000, 0x5a40000fd1535, 0x5584a24471471, 814764983517450, 0x6304d755212d4, 0x31dc0700bc06f7, 5831809718511065, 7020649402369638, 0x86640000b3c9a2, 404946633014, 4602228997898306, 0xf383b7046c567, 0x2ae8565ad38419, 0xd4823414bc000, 0x8494d733876518, 0x8c8132166002c, 0x339d00b17ac539, 0x8400001685eab, 0x782c3b879b441d, 6667475839192330, 0x6da400037f4452] else if Nat.blt j 46 then [0x9281e20f59ec8, 0x33c00001b8602f, 0x4fd00a618b63bf, 0x3dc29416c562d, 7807776911590216, 0xc2431315c4176, 408046310370, 4776397984284672, 0xaefd16405f9e83, 77362911325, 0x8050cba002458f, 0x433802548d4b6e, 5647296542810320, 0x4b844943bf1832, 6589791187976270, 488953307070875, 0x8fec3ea1b19866, 972273508270080, 7301372756057819, 0xb1040004f980c0, 9474302188061742, 6351521205814930, 7098502110527656, 0x44b451325d9220, 5365616743550208, 6848789261893983, 0x71cc3dd04794b7, 0x4ab5149154984f, 0x65c3393782174, 375004332868, 5200987298939362, 0x3b438d17c86de] else [0x6d92821869c625, 412585297246, 6636842252340785, 6847823834272009, 0x43341f800001de, 0x376a186a124000, 6227633875889240, 0x7c41450d4c3b9, 0x8e56012b88a42, 4723848820539392, 0x7bb03f00b2a013, 0x650c24910946ca, 5453603465936896, 0x55c43ec269d24e, 0x241c39b94d43bc, 0xa3826c40f0405, 0x6ed816d0090138, 306555684436, 0x8ad035448c0ca8, 6157365518107333, 0x2a640a12ce0380, 0x64c5951bcc419, 875235473638656, 0x84840d183020f, 0x57cc45212706e0, 0x79043e1acbc322, 0x6302ff39a8189, 1474562376533, 0xb4800059d5454, 0xd184a51b6d6c2, 0x52b0026709806b, 0x2bc0b3e4a542f5] else if Nat.blt j 50 then if Nat.blt j 48 then [7604222475469301, 5846129490399562, 0x7a9c0000ca0000, 0x659a1142ea0190, 0x28705852250584, 0xc0890331f52c1, 0x69008019f85a9, 0x585002c440427c, 0xdf43251b905b5, 0xddd6fd7b94000, 7876901488497756, 74766810995915, 0x4bccd02a19190, 4679887959524635, 52402552832, 0x24468220e700ac, 0xb7c1500c9c8b4, 0x402c185615c000, 0x6a4a0c04c0ce3, 5908299643945886, 0x727801c0c38620, 320894992620, 444530207829, 0xe610076c5439d, 0x2e24c591b1c1ee, 932608932893625, 0xe103cb0a24570, 0x7a908297274589, 976150069248, 0x41400001b2c375, 0x7b0d2a24ed5c4f, 0x52183a90aa818b] else if Nat.blt j 49 then [4750304434209450, 0x28c425e09340c2, 0x61d6371a311ed, 0x659098d0ad8509, 0x450c4fc137531a, 0xda430a1630000, 0x52a91f70f35b08, 0x5d821557c0000, 352067552798, 0x326436a161014c, 0xf303050920246, 6900966642697913, 1842124726351, 0xc2437f54a4177, 0x55e41351906506, 4601709841846504, 0x448828f40c0327, 0x6a14704634ed4, 6557761237550125, 712530023923912, 0x451a64b57486c0, 0xb513f31438234, 7151712448022743, 0xb1485aa060401c, 0xbe848400dc893, 0x3534c980ad8c97, 0x491c5f780b90ef, 4851376836268237, 510209103598330, 0x593d17b0da111b, 7784827711474495, 6363990492021314] else [5941760849543758, 217490900199, 5902840399954801, 0x26446be369dd64, 0xb0343624c4c5a6, 140802954386, 0x4ad058406c0311, 0x39195cb52301ee, 0xac61a2247043c, 7965054039264539, 146572309, 0x8ae445d4254188, 0xa1400022425ea, 0xb29a951214000, 5550468656988161, 0x352cb5647bc0aa, 0xab805626dc2bc, 0x7241c677a951c4, 0x59c4d14094950e, 646947242463759, 0x4e98000658e2b0, 7085676319366020, 0x57be2ad463ab22, 0x27e45860b1008f, 461795039582930, 0x46c8e200003d9, 0x97054a24aca97, 19433255, 0x4681a30fde49c, 7498810506133957, 0x80410d14d6c44, 4895415544126398] else if Nat.blt j 52 then if Nat.blt j 51 then [0x4cdc0cf0f14510, 0x7b5f1f33803d0, 6434754385674240, 0xb13049d15b8000, 0x3a034249f4594, 0x54c302136c1f5, 5031469491863552, 0x57505160cf40f2, 0x327425400010ed, 0x55c4b827955d0, 9322047755637199, 0x6e3471908d8139, 0x4b804bc83885e9, 4719109543559772, 6414956710864937, 0x3b0c00020a99c4, 286067019584157, 0xd4c263b10c6a0, 0x9560ee7c58157, 6469858028097942, 0xf3084a0fac5b1, 0x91fc70b176c17a, 0xc80650530b5a, 9675960569054400, 1457886332653, 0x59142f900023e6, 7828590729679476, 6918127178629950, 0x60a0e0d0000230, 1323943857647, 294205263051, 6271670505947136] else [0x4bc173183c951, 0xae16470d562a7, 0x23a2639579033a, 863963436684, 0x42f483200000c1, 0x4c345d736202df, 94240981606, 0x54f4385015d058, 0x784868214a802e, 7943513306743384, 0x7b01a879846a4, 0x68826e2938000, 0x94066976dc139, 6760101947319757, 0xbbd926c21fcccb, 0x54ec9b80d94034, 0x86341446a259bf, 4952559538148827, 0x3bfc0000000000, 0x5574c6c0801551, 6805078255124930, 0x83915184ac8018, 5636454982190756, 5515456079256633, 0x5b344a60001e89, 0xd284220529c34, 0xf288b10cd04c1, 6236502980837719, 0x5dc53280b450f, 4578557566196534, 7518564663691519, 0x8c95411b68c71] else if Nat.blt j 53 then [5462814006460416, 6733671488274860, 0xb0898f402c3ee, 479722424388505, 0xd684c802584a8, 0xe15e700f0418a, 0x600866108a8000, 5560945413718798, 0x32da53979a4217, 6482720644432510, 6047604540620800, 0x45144f80fcc2c6, 6795409238704662, 0xd523440674273, 0xb1c0190508488, 4509575546394295, 0x45f84bb1008692, 0xfc40c923b4478, 5466952210465406, 0xb0153337b7823b, 112640000, 0x3285c284c8c2d8, 0xf906b20f102fd, 0x5b0082118065f, 0x3914212419ab2e, 0xb1a803433f9130, 0x71c00001285e8d, 0x4900001530d09, 0xb980ad4670338, 0x44c8cef00c4000, 0x2d0051b18f9bbd, 0xfacdfb054cb37] else [0xf8a0b0000576, 0x57f80008991c35, 0x5b5d39a19703bb, 750277731442, 0xec41340f98000, 0x54e5b0758ec3cf, 0x4c44000048a652, 5214273379239242, 0x26c42401638163, 0x3f043805096ae, 5629910777333468, 6673925301076397, 9438420820575627, 0x806c0000a8c204, 0x5e06ff48ecaa4]) 32 4 14)
def m33554431chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 11, 12, 18, 20, 21, 22, 23, 0, 2, 3, 4, 6, 8, 9, 10, 13, 14, 15, 16, 17], rfl⟩
def m33554431root := rootAt 33554431 15997091 m33554431stock 11 1835 m33554431bounds m33554431forest (dagMoves m33554431cert) m33554431links m33554431chart
def m33554431node := nodeAt 33554431 15997091 m33554431stock 11 1835 m33554431bounds m33554431forest (dagMoves m33554431cert) m33554431links m33554431chart
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_0 : treeBlock 0 512 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_512 : treeBlock 512 512 m33554431root = true := by decide +kernel
theorem m33554431roots : treeBlock 0 1024 m33554431root = true := (@treeBlock_merge 0 512 512 _ m33554431roots_0 m33554431roots_512)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_0 : treeBlock 0 114 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_114 : treeBlock 114 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_229 : treeBlock 229 114 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_343 : treeBlock 343 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_458 : treeBlock 458 114 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_572 : treeBlock 572 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_687 : treeBlock 687 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_802 : treeBlock 802 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_917 : treeBlock 917 114 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1031 : treeBlock 1031 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1146 : treeBlock 1146 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1261 : treeBlock 1261 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1376 : treeBlock 1376 114 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1490 : treeBlock 1490 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1605 : treeBlock 1605 115 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_1720 : treeBlock 1720 115 m33554431node = true := by decide +kernel
theorem m33554431nodes : treeBlock 0 1835 m33554431node = true := (@treeBlock_merge 0 917 918 _ (@treeBlock_merge 0 458 459 _ (@treeBlock_merge 0 229 229 _ (@treeBlock_merge 0 114 115 _ m33554431nodes_0 m33554431nodes_114) (@treeBlock_merge 229 114 115 _ m33554431nodes_229 m33554431nodes_343)) (@treeBlock_merge 458 229 230 _ (@treeBlock_merge 458 114 115 _ m33554431nodes_458 m33554431nodes_572) (@treeBlock_merge 687 115 115 _ m33554431nodes_687 m33554431nodes_802))) (@treeBlock_merge 917 459 459 _ (@treeBlock_merge 917 229 230 _ (@treeBlock_merge 917 114 115 _ m33554431nodes_917 m33554431nodes_1031) (@treeBlock_merge 1146 115 115 _ m33554431nodes_1146 m33554431nodes_1261)) (@treeBlock_merge 1376 229 230 _ (@treeBlock_merge 1376 114 115 _ m33554431nodes_1376 m33554431nodes_1490) (@treeBlock_merge 1605 115 115 _ m33554431nodes_1605 m33554431nodes_1720))))
theorem m33554431lower : Lower 33554431 m33554431stock 15997091 12 :=
  checkedBound (bounds := m33554431bounds) (count := 1835) (fuel := 11) (forest := m33554431forest) (moves := (dagMoves m33554431cert)) (links := m33554431links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) case236_lower) case235_lower) case222_lower) case234_lower) case123_lower) case233_lower) case232_lower) case215_lower) case231_lower) case230_lower) case229_lower) case113_lower) case225_lower) case224_lower) case223_lower) case208_lower) case207_lower) case206_lower) case205_lower) case204_lower) case203_lower) case202_lower) case180_lower) case179_lower) case178_lower) case163_lower) case162_lower) case161_lower) case149_lower) case130_lower) case100_lower) case75_lower) case34_lower) (dagMovesOfCheck (cert := m33554431cert) (by decide +kernel)) (chart := m33554431chart) (by decide +kernel) (by decide +kernel) m33554431roots m33554431nodes

end PEqualNP.Outside.V_meta_123838__k12

open PEqualNP.Outside.V_meta_123838__k12 in
theorem PEqualNP.Outside.V_meta_123838__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997091 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997091 (5 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  constructor
  ·
    refine ⟨{ gates := [
      ⟨.or, [1, 6]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.or, [10, 11]⟩,
      ⟨.or, [0, 7]⟩,
      ⟨.and, [12, 13]⟩,
      ⟨.not, [9]⟩,
      ⟨.and, [4, 15]⟩,
      ⟨.or, [14, 16]⟩,
      ⟨.and, [3, 8]⟩,
      ⟨.and, [10, 11]⟩,
      ⟨.or, [18, 19]⟩,
      ⟨.or, [17, 20]⟩], output := 21 }, ?_, by decide, by decide, by decide +kernel⟩
    simp [PEqualNP.MetaComplexity.FanInTwo]
  ·
    intro C hfan _ hrep
    by_contra! hsmall
    let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000,
      0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
    let goal : BitVec 25 := 15997091
    have checked : Lower (fullMask 25) (raw.map BitVec.toNat) goal.toNat 12 := by
      apply promiseLowerStock (stock := m33554431stock) (by decide +kernel)
      exact m33554431lower
    exact promiseLower raw goal (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997091 (5*i.val+j.val))
      (by decide +kernel) (by decide +kernel) checked (by decide : 11 < 12)
      ⟨C, hfan, (by omega), hrep⟩
