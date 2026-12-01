import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123689__k11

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
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal)) || cut state ||
        (ws.length == fuel && !unateCheck mask goal ws)))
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
                      reference token child || dagLocal mask goal chart cut child)))))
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
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,openChild,Bool.or_false] using atKeep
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
def lookupIndexed (index data : Nat → Nat) (sizeBits tokenBits trials : Nat) :
    Nat → Nat → Option (Nat × Nat) := fun parent token =>
  let entry := index parent
  let offset := entry >>> sizeBits
  let size := entry &&& ((1 <<< sizeBits) - 1)
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := data mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then some (code >>> tokenBits, 0)
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)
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

def m473088stock : List Nat := [14336, 67584, 135168, 270336, 458752]
def m473088fact : Nat × List Nat × Nat × Nat := (473088, m473088stock, 4, 268288)
def m473088bounds : BoundsList := []
def m473088forest : ForestFn := fun i => decodeNode 1 6 0xc12 i
def m473088links : LinksFn := dagLookupLinks 0x882 0x1c09 4 2 5 1 1 3
def m473088root := rootAt 473088 268288 m473088stock 3 2 m473088bounds m473088forest m473088links
def m473088node := nodeAt 473088 268288 m473088stock 3 2 m473088bounds m473088forest m473088links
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
theorem m473088lower : Lower 473088 m473088stock 268288 4 :=
  checkedBound (bounds := m473088bounds) (count := 2) (fuel := 3) (forest := m473088forest) (links := m473088links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m473088roots m473088nodes
def m15153152stock : List Nat := [14336, 458752, 2164736, 4329472, 8658944, 14680064]
def m15153152fact : Nat × List Nat × Nat × Nat := (15153152, m15153152stock, 6, 10754048)
def m15153152bounds : BoundsList := [m473088fact]
def m15153152forest : ForestFn := fun i => decodeNode 4 16 (packDigits [0x1b001c2017000f0, 0x8702e002d031c40, 0xb03900360035032, 0x34e03f003a0628, 0x1ce634f01cf010f, 0x940e328e3]) i
def m15153152links : LinksFn := dagLookupLinks (packDigits [0x180b158285400a, 0xe068b41a0d060b, 0xa8d42a15091b91c, 0x2e361]) (packDigits [0xb4301b0405c000f, 0x36200d4602e140, 0x340fcc03a280e49, 0xa0732810c70201c, 0x32848c70e0342d8, 0x40070f010525013, 0xa100283c0a11634, 0x440]) 9 4 12 5 1 5
def m15153152root := rootAt 15153152 10754048 m15153152stock 5 21 m15153152bounds m15153152forest m15153152links
def m15153152node := nodeAt 15153152 10754048 m15153152stock 5 21 m15153152bounds m15153152forest m15153152links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152roots_0 : treeBlock 0 64 m15153152root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152roots : treeBlock 0 64 m15153152root = true := m15153152roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152nodes_0 : treeBlock 0 10 m15153152node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152nodes_10 : treeBlock 10 11 m15153152node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152nodes : treeBlock 0 21 m15153152node = true := (@treeBlock_merge 0 10 11 m15153152node m15153152nodes_0 m15153152nodes_10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152lower : Lower 15153152 m15153152stock 10754048 6 :=
  checkedBound (bounds := m15153152bounds) (count := 21) (fuel := 5) (forest := m15153152forest) (links := m15153152links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m473088lower) (by decide +kernel) m15153152roots m15153152nodes
def m14680078stock : List Nat := [14, 2097154, 4194308, 8388616, 14680064]
def m14680078fact : Nat × List Nat × Nat × Nat := (14680078, m14680078stock, 4, 10485764)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14680078lower : Lower 14680078 m14680078stock 10485764 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa80000000000000, 0x861002d7]) 5 i.val)) m473088lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15138830stock : List Nat := [14, 458752, 2162690, 4325380, 8650760, 14680064]
def m15138830fact : Nat × List Nat × Nat × Nat := (15138830, m15138830stock, 6, 10747908)
def m15138830bounds : BoundsList := [m14680078fact]
def m15138830forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0xc180d8005c001e0, 0x1700040a05a031, 0xc80041206c00350, 0x80fc00740628581, 0x722048e634780e3, 0xcc69301c981a38c, 0x940719438c71]) i
def m15138830links : LinksFn := dagLookupLinks (packDigits [0x162b050a81400a, 0xe068b4182c0603, 0xb1582a350a0b99c, 0x1a2c8e070180]) (packDigits [0xb4201b0405c000f, 0x361c0d4602e100, 0x340fcc03a280e48, 0xa0901014040331c, 0x3440090e01c2d8, 0x5e501632854c712, 0xd1301c44c70f634, 0x1c4c0a11018518, 0x500a0f]) 9 4 12 5 1 5
def m15138830root := rootAt 15138830 10747908 m15138830stock 5 24 m15138830bounds m15138830forest m15138830links
def m15138830node := nodeAt 15138830 10747908 m15138830stock 5 24 m15138830bounds m15138830forest m15138830links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830roots_0 : treeBlock 0 64 m15138830root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830roots : treeBlock 0 64 m15138830root = true := m15138830roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830nodes_0 : treeBlock 0 12 m15138830node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830nodes_12 : treeBlock 12 12 m15138830node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830nodes : treeBlock 0 24 m15138830node = true := (@treeBlock_merge 0 12 12 m15138830node m15138830nodes_0 m15138830nodes_12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15138830lower : Lower 15138830 m15138830stock 10747908 6 :=
  checkedBound (bounds := m15138830bounds) (count := 24) (fuel := 5) (forest := m15138830forest) (links := m15138830links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14680078lower) (by decide +kernel) m15138830roots m15138830nodes
def m14694414stock : List Nat := [14, 14336, 2099202, 4198404, 8396808, 14680064]
def m14694414fact : Nat × List Nat × Nat × Nat := (14694414, m14694414stock, 6, 10491908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694414lower : Lower 14694414 m14694414stock 10491908 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa80000000000000, 0x6356000861002d7]) 5 i.val)) m15153152lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m473102stock : List Nat := [14, 14336, 67586, 135172, 270344, 458752]
def m473102fact : Nat × List Nat × Nat × Nat := (473102, m473102stock, 6, 268292)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473102lower : Lower 473102 m473102stock 268292 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8ca00, 0x635600086100000]) 5 i.val)) m15138830lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m12988416stock : List Nat := [12288, 393216, 4329472, 8658944, 12582912]
def m12988416fact : Nat × List Nat × Nat × Nat := (12988416, m12988416stock, 4, 8654848)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988416lower : Lower 12988416 m12988416stock 8654848 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x900000000000000, 0x32d1001b7]) 5 i.val)) m473088lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m12595212stock : List Nat := [12, 12288, 4198404, 8396808, 12582912]
def m12595212fact : Nat × List Nat × Nat × Nat := (12595212, m12595212stock, 4, 8392708)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12595212lower : Lower 12595212 m12595212stock 8392708 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x100000000000000, 0x5da3002cc]) 5 i.val)) m473088lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m12988428stock : List Nat := [12, 12288, 393216, 4329476, 8658952, 12582912]
def m12988428fact : Nat × List Nat × Nat × Nat := (12988428, m12988428stock, 5, 8654852)
def m12988428bounds : BoundsList := [m12988416fact, m12595212fact]
def m12988428forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m12988428links : LinksFn := fun _ _ => none
def m12988428root := rootAt 12988428 8654852 m12988428stock 4 0 m12988428bounds m12988428forest m12988428links
def m12988428node := nodeAt 12988428 8654852 m12988428stock 4 0 m12988428bounds m12988428forest m12988428links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988428roots_0 : treeBlock 0 64 m12988428root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988428roots : treeBlock 0 64 m12988428root = true := m12988428roots_0
theorem m12988428nodes : treeBlock 0 0 m12988428node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988428lower : Lower 12988428 m12988428stock 8654852 5 :=
  checkedBound (bounds := m12988428bounds) (count := 0) (fuel := 4) (forest := m12988428forest) (links := m12988428links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12595212lower) m12988416lower) (by decide +kernel) m12988428roots m12988428nodes
def m405516stock : List Nat := [12, 12288, 135172, 270344, 393216]
def m405516fact : Nat × List Nat × Nat × Nat := (405516, m405516stock, 4, 266244)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405516lower : Lower 405516 m405516stock 266244 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x100000000000000, 0x49a30022c]) 5 i.val)) m473088lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15153166stock : List Nat := [14, 14336, 458752, 2164738, 4329476, 8658952, 14680064]
def m15153166fact : Nat × List Nat × Nat × Nat := (15153166, m15153166stock, 8, 10754052)
def m15153166bounds : BoundsList := [m15153152fact, m15138830fact, m14694414fact, m473102fact, m12988428fact, m405516fact, m473088fact, m12988416fact]
def m15153166forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 98 then (if Nat.blt i 49 then (if Nat.blt i 24 then (unpack (packDigits [0x6340232a0101f00, 0x92c016280463601, 0xc38019360193501, 0x32a0b3280a02f00, 0x6360a32a0a6200b, 0x37009360a92c0a, 0x62a126201362812, 0x3281703f0063612]) 20 i) else (unpack (packDigits [0x640176341733418, 0x3141d01c1c05b00, 0x1e1c6291d6201d, 0x62a1c6291c6201c, 0x5d009351c92c1c, 0x620273342802a27, 0x6342762a2762927, 0x6352792c2d6202d, 0x92c27]) 20 (i - 24))) else (if Nat.blt i 73 then (unpack (packDigits [0x31c3302a3205e00, 0x620323283531e32, 0x92c3262a3262932, 0x9403b0283b05f00, 0x6203e01e3e06b00, 0x9353e6344162a3e, 0x31c4502a4406d00, 0x6354462a4462044]) 20 (i - 49)) else (unpack (packDigits [0x104b02a4a06e00, 0x31e4a3144d31c4a, 0x6f0062a4a6204a, 0x73006285232852, 0x92c579345563555, 0x1e5a0750093555, 0x2a5a6205c0285a, 0x3146001c5f07600, 0x1e5f]) 20 (i - 73)))) else (if Nat.blt i 147 then (if Nat.blt i 122 then (unpack (packDigits [0x34640770002a5f, 0x934673286431c65, 0x7b00c406462864, 0x9406b6346c01c6b, 0x287007d00c406b, 0x640700347033471, 0x34750287507e00, 0x7f0031c7501077]) 20 (i - 98)) else (unpack (packDigits [0x6407c32a7b0287a, 0x6307f3367e9407b, 0x408202a7a9417b, 0x940836348401083, 0xc4c829408731c82, 0x6408a3348a0347a, 0x3288e0407ac408a, 0x9408e6409032a8e, 0x33692]) 20 (i - 122))) else (if Nat.blt i 171 then (unpack (packDigits [0x427a9418e63093, 0x1c970109703496, 0x3289631c9664097, 0x3349e3287a94c96, 0xc40a0334a03347a, 0x10a4036a33407a, 0x324a701ca4324a5, 0x31ca3640a4630a4]) 20 (i - 147)) else (unpack (packDigits [0x328a3940ac31ea3, 0x940a3640af32aa3, 0x3427a941a3336b1, 0x94cb4328b431cb4, 0xc4cb962a7a6287a, 0x94cbc6367a6347a, 0xc4c7a94c7a6407a, 0xc4d7a93cc1642c0, 0xf4c7a]) 20 (i - 171))))) i; (w &&& 255, w >>> 8)
def m15153166links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 98 then (if Nat.blt i 49 then (if Nat.blt i 24 then (unpack (packDigits [0x10d803410a18014, 0xa10e043800e0036, 0x500128c3c70f003, 0x52014045001400, 0x6401808527148, 0x190c64019]) 14 i) else (unpack (packDigits [0x71b046c01b006a1, 0x2020808201f0c6e, 0x820208082020808, 0x941219c8412084, 0x8c9602580960258, 0x9c027009c025]) 14 (i - 24))) else (if Nat.blt i 73 then (unpack (packDigits [0x12b00aa127989c1, 0x12b84ae02b80ac, 0xb602d80b222c80b, 0xc413100c212d98, 0x80d413218c61318, 0x3584d6035]) 14 (i - 49)) else (unpack (packDigits [0x33a80e81369cd81, 0x3c00f003c00ea, 0xf473d00f403c08f, 0xd06041810224080, 0x11804509140419, 0x12a0498918746]) 14 (i - 73)))) else (if Nat.blt i 147 then (if Nat.blt i 122 then (unpack (packDigits [0x4c852a44a812a0, 0x814d853604d0534, 0x42150814014e8d3, 0x14c052854435101, 0x5540538d4c1530, 0x558556055]) 14 (i - 98)) else (unpack (packDigits [0x161018215f0d592, 0xa36205880618584, 0x961658194164098, 0x1a2367899c16609, 0x1a846a01a806a0, 0x1b216c81b016c]) 14 (i - 122))) else (if Nat.blt i 172 then (unpack (packDigits [0x36e11b616d81b41, 0x617181c607181c0, 0xce07305ca17205c, 0x1d287481d207389, 0x81ec17b01ea1789, 0x1f017c01ee17b]) 14 (i - 147)) else (unpack (packDigits [0x7e85f817d85f22, 0x6481060407f11fc, 0x143848610183860, 0xe2c48912202868e, 0x9242890063a38d0, 0x264297125a194]) 14 (i - 172))))) (fun i : Nat => if Nat.blt i 154 then (if Nat.blt i 77 then (if Nat.blt i 38 then (unpack (packDigits [0x110370902f0001f, 0x2605d1b05b1603f, 0x3d06b3a05f3105e, 0x5106f4906e4306d, 0x5e0765907554073, 0x6f07d6a07b63077, 0x132a7907f7407e, 0x69350592c03636, 0x263408c3807936, 0x46280232804628, 0xe6360d32a0a328, 0x10936089350f92c, 0xb32a06c38]) 20 i) else (unpack (packDigits [0xb31c0292c0c620, 0x156361462a12628, 0xf936059351092c, 0x492c1362007c38, 0x1a6401963417328, 0x1c01c1831c18334, 0x22629216202001e, 0x259352492c2362a, 0x1f6291e6201d314, 0x2702a1f01c1e01c, 0x2b62a2a62929620, 0x3092c2f6352c634, 0x2d6202801e28334]) 20 (i - 38))) else (if Nat.blt i 115 then (unpack (packDigits [0x3202a2d6342e92c, 0x37629366203431e, 0x3331c3992c3862a, 0x3301c3531c35328, 0x3e01e3c9403b028, 0x4062a246293f620, 0x1e328429352292c, 0x4402a4162841634, 0x4762a3062946620, 0x4531c2a92c48635, 0x4a02a2d6284501c, 0x4f6204e31e4c31c, 0x5062a39629]) 20 (i - 77)) else (unpack (packDigits [0x4b01e4b0103792c, 0x52328356204d314, 0x216294062053628, 0x2392c556353f62a, 0x416205893556934, 0x5b0285a01e5792c, 0x29629476205d02a, 0x453142b92c4662a, 0x6101e5f01c5c620, 0x36629506206202a, 0x603143892c4f62a, 0x663286403433620, 0x6531c69c4068628]) 20 (i - 115)))) else (if Nat.blt i 231 then (if Nat.blt i 192 then (unpack (packDigits [0x673286502867934, 0x6ec406d9406b01c, 0x700286c01c6c634, 0x713347364072034, 0x76034750287101c, 0x77028770107831c, 0x890348102a7a028, 0x9d328950428d040, 0xb3342a23409f334, 0xba634b862ab7628, 0xbe94cbd640bb636, 0xc3f4cc2c4dbfc4c, 0x7d9407b32a]) 20 (i - 154)) else (unpack (packDigits [0x7e3367c64080941, 0x820407c3287f630, 0x8301088c4c8631c, 0x840108463485940, 0x840288794083034, 0x8a3348731c85034, 0x8e3288cc408b640, 0x94941919408f32a, 0x936309233690640, 0x9a31c9603490328, 0x970109c94c9b328, 0x97028996409801c, 0x9e3349902898028]) 20 (i - 192))) else (if Nat.blt i 269 then (unpack (packDigits [0x8201ea1c40a0334, 0xab31eaa31ca3036, 0xb0940ae32aad328, 0xa601ca4010b2941, 0xa5324a9640a8630, 0xa402aa531ca7324, 0x84010ac94083010, 0x8501eaf640a602a, 0xb1336ac31ea902a, 0xb431c96034af328, 0x97028b694cb5328, 0x9a0369902898028, 0xb4336aa334]) 20 (i - 231)) else (unpack (packDigits [0xb9c4cab3408601c, 0x8e034ac3348701c, 0xb5336ad3349b036, 0xae3408f0407b01c, 0x900347c01cbc94c, 0x9e31c8a028af334, 0x7d0288b028a0328, 0x9c036910348802a, 0xb962ab6336b0334, 0x920287e01cc0642, 0x7f01cc193cb1328, 0xb23409404080028, 0xa13348c034bc634]) 20 (i - 269))))) 5 12 6
def m15153166root := rootAt 15153166 10754052 m15153166stock 7 196 m15153166bounds m15153166forest m15153166links
def m15153166node := nodeAt 15153166 10754052 m15153166stock 7 196 m15153166bounds m15153166forest m15153166links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166roots_0 : treeBlock 0 128 m15153166root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166roots : treeBlock 0 128 m15153166root = true := m15153166roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_0 : treeBlock 0 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_12 : treeBlock 12 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_24 : treeBlock 24 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_36 : treeBlock 36 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_42 : treeBlock 42 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_49 : treeBlock 49 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_61 : treeBlock 61 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_73 : treeBlock 73 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_85 : treeBlock 85 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_91 : treeBlock 91 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_98 : treeBlock 98 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_110 : treeBlock 110 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_122 : treeBlock 122 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_134 : treeBlock 134 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_140 : treeBlock 140 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_147 : treeBlock 147 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_159 : treeBlock 159 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_171 : treeBlock 171 12 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_183 : treeBlock 183 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_189 : treeBlock 189 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes : treeBlock 0 196 m15153166node = true := (@treeBlock_merge 0 98 98 m15153166node (@treeBlock_merge 0 49 49 m15153166node (@treeBlock_merge 0 24 25 m15153166node (@treeBlock_merge 0 12 12 m15153166node m15153166nodes_0 m15153166nodes_12) (@treeBlock_merge 24 12 13 m15153166node m15153166nodes_24 (@treeBlock_merge 36 6 7 m15153166node m15153166nodes_36 m15153166nodes_42))) (@treeBlock_merge 49 24 25 m15153166node (@treeBlock_merge 49 12 12 m15153166node m15153166nodes_49 m15153166nodes_61) (@treeBlock_merge 73 12 13 m15153166node m15153166nodes_73 (@treeBlock_merge 85 6 7 m15153166node m15153166nodes_85 m15153166nodes_91)))) (@treeBlock_merge 98 49 49 m15153166node (@treeBlock_merge 98 24 25 m15153166node (@treeBlock_merge 98 12 12 m15153166node m15153166nodes_98 m15153166nodes_110) (@treeBlock_merge 122 12 13 m15153166node m15153166nodes_122 (@treeBlock_merge 134 6 7 m15153166node m15153166nodes_134 m15153166nodes_140))) (@treeBlock_merge 147 24 25 m15153166node (@treeBlock_merge 147 12 12 m15153166node m15153166nodes_147 m15153166nodes_159) (@treeBlock_merge 171 12 13 m15153166node m15153166nodes_171 (@treeBlock_merge 183 6 7 m15153166node m15153166nodes_183 m15153166nodes_189)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166lower : Lower 15153166 m15153166stock 10754052 8 :=
  checkedBound (bounds := m15153166bounds) (count := 196) (fuel := 7) (forest := m15153166forest) (links := m15153166links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12988416lower) m473088lower) m405516lower) m12988428lower) m473102lower) m14694414lower) m15138830lower) m15153152lower) (by decide +kernel) m15153166roots m15153166nodes
def m14070797stock : List Nat := [13, 13312, 425984, 1082369, 4329476, 8658952, 13631488]
def m14070797fact : Nat × List Nat × Nat × Nat := (14070797, m14070797stock, 8, 8688644)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070797lower : Lower 14070797 m14070797stock 8688644 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x504210842118801, 0x945e10ded4085ac, 0x1]) 5 i.val)) m15153166lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16235535stock : List Nat := [15, 15360, 491520, 1082369, 2164738, 4329476, 8658952, 15728640]
def m16235535fact : Nat × List Nat × Nat × Nat := (16235535, m16235535stock, 9, 10787844)
def m16235535bounds : BoundsList := [m15153166fact, m14070797fact]
def m16235535forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16235535links : LinksFn := fun _ _ => none
def m16235535root := rootAt 16235535 10787844 m16235535stock 8 0 m16235535bounds m16235535forest m16235535links
def m16235535node := nodeAt 16235535 10787844 m16235535stock 8 0 m16235535bounds m16235535forest m16235535links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235535roots_0 : treeBlock 0 256 m16235535root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235535roots : treeBlock 0 256 m16235535root = true := m16235535roots_0
theorem m16235535nodes : treeBlock 0 0 m16235535node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235535lower : Lower 16235535 m16235535stock 10787844 9 :=
  checkedBound (bounds := m16235535bounds) (count := 0) (fuel := 8) (forest := m16235535forest) (links := m16235535links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14070797lower) m15153166lower) (by decide +kernel) m16235535roots m16235535nodes
def m28141568stock : List Nat := [26624, 851968, 2164736, 8658944, 17317888, 27262976]
def m28141568fact : Nat × List Nat × Nat × Nat := (28141568, m28141568stock, 5, 10749952)
def m28141568bounds : BoundsList := []
def m28141568forest : ForestFn := fun i => decodeNode 2 12 0xc720430a20bc03c i
def m28141568links : LinksFn := dagLookupLinks 0x2b48a902 (packDigits [0x4c7082810bc00f, 0x3070c1]) 5 2 10 3 1 3
def m28141568root := rootAt 28141568 10749952 m28141568stock 4 5 m28141568bounds m28141568forest m28141568links
def m28141568node := nodeAt 28141568 10749952 m28141568stock 4 5 m28141568bounds m28141568forest m28141568links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568roots_0 : treeBlock 0 64 m28141568root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568roots : treeBlock 0 64 m28141568root = true := m28141568roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568nodes_0 : treeBlock 0 5 m28141568node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568nodes : treeBlock 0 5 m28141568node = true := m28141568nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28141568lower : Lower 28141568 m28141568stock 10749952 5 :=
  checkedBound (bounds := m28141568bounds) (count := 5) (fuel := 4) (forest := m28141568forest) (links := m28141568links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m28141568roots m28141568nodes
def m23812096stock : List Nat := [22528, 720896, 2164736, 4329472, 17317888, 23068672]
def m23812096fact : Nat × List Nat × Nat × Nat := (23812096, m23812096stock, 4, 2103296)
def m23812096bounds : BoundsList := []
def m23812096forest : ForestFn := fun i => decodeNode 1 12 0xc5105a i
def m23812096links : LinksFn := dagLookupLinks 0x119 0x1c5002d 3 1 11 1 1 2
def m23812096root := rootAt 23812096 2103296 m23812096stock 3 2 m23812096bounds m23812096forest m23812096links
def m23812096node := nodeAt 23812096 2103296 m23812096stock 3 2 m23812096bounds m23812096forest m23812096links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096roots_0 : treeBlock 0 64 m23812096root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096roots : treeBlock 0 64 m23812096root = true := m23812096roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096nodes_0 : treeBlock 0 2 m23812096node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096nodes : treeBlock 0 2 m23812096node = true := m23812096nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812096lower : Lower 23812096 m23812096stock 2103296 4 :=
  checkedBound (bounds := m23812096bounds) (count := 2) (fuel := 3) (forest := m23812096forest) (links := m23812096links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m23812096roots m23812096nodes
def m32471040stock : List Nat := [30720, 983040, 2164736, 4329472, 8658944, 17317888, 31457280]
def m32471040fact : Nat × List Nat × Nat × Nat := (32471040, m32471040stock, 7, 10754048)
def m32471040bounds : BoundsList := [m15153152fact, m28141568fact, m23812096fact]
def m32471040forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0xca010350407c0, 0xa0602814024405d, 0x640158d0533418c, 0x18d046342c0a44, 0x4100343c17c005e, 0x1140ca91011440, 0x580716012400714, 0x69a01c418d1631c, 0x1d400a1b0106cc, 0x400aa063440c750, 0xa2331c8c0d4f636, 0x109c0d8f9408cc, 0xacc70f6409c0727, 0x74f636ac062c31d, 0x328c4c78f328bcc, 0x3cca0f940c58a31, 0xf024dd8a4f329, 0x2508f336e65]) i
def m32471040links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 30 then (unpack (packDigits [0x98630c018021004, 0x3c4708e01c03084, 0x92b854099121204, 0x682c1580b015121, 0x4c0d80300600b4d, 0x1a835066]) 11 i) else (unpack (packDigits [0x9ba3740e09b1351, 0xc201c00801001e, 0x194120a1ac30861, 0xa0d229c9346594a, 0xb846ea5b2acb546, 0x342671c4]) 11 (i - 30))) (fun i : Nat => if Nat.blt i 54 then (if Nat.blt i 27 then (unpack (packDigits [0x7cd05e0c174001f, 0x908ca01035381, 0x140a0c634280a44, 0xd06328259008634, 0x81c070601c1cc, 0x2002460082d8d05, 0xda20353c0d0b01d, 0x31eb8c76a31c980, 0x30]) 18 i) else (unpack (packDigits [0xa44342d4ca74328, 0x10ea50b8940d98, 0x6407150124c0450, 0xd1e31d140d9d01d, 0x32a4404616367d8, 0x5cc71601c500712, 0xa9a31a5c0458634, 0x10700a1b0101cc, 0x14]) 18 (i - 27))) else (if Nat.blt i 81 then (unpack (packDigits [0xa980125c0716010, 0x34180a12010800, 0x9650243288cc707, 0xa29640a00727010, 0x31d9c0aa3029400, 0x440a2c018b58dab, 0xa2f3284c0d1201c, 0x628c4ca15034500, 0x32]) 18 (i - 54)) else (unpack (packDigits [0xa16028b00633940, 0x29640a180285c0, 0x258db231da00aa4, 0xd37024bcc71d034, 0x31cc8ca3131c780, 0xa40aa50297c0a2c, 0xa2001ce4cdb331e, 0x34020cd2d31c840, 0x9]) 18 (i - 81)))) 4 12 5
def m32471040root := rootAt 32471040 10754048 m32471040stock 6 59 m32471040bounds m32471040forest m32471040links
def m32471040node := nodeAt 32471040 10754048 m32471040stock 6 59 m32471040bounds m32471040forest m32471040links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040roots_0 : treeBlock 0 128 m32471040root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040roots : treeBlock 0 128 m32471040root = true := m32471040roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes_0 : treeBlock 0 7 m32471040node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes_7 : treeBlock 7 7 m32471040node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes_14 : treeBlock 14 7 m32471040node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes_21 : treeBlock 21 8 m32471040node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes_29 : treeBlock 29 7 m32471040node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes_36 : treeBlock 36 8 m32471040node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes_44 : treeBlock 44 7 m32471040node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes_51 : treeBlock 51 8 m32471040node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040nodes : treeBlock 0 59 m32471040node = true := (@treeBlock_merge 0 29 30 m32471040node (@treeBlock_merge 0 14 15 m32471040node (@treeBlock_merge 0 7 7 m32471040node m32471040nodes_0 m32471040nodes_7) (@treeBlock_merge 14 7 8 m32471040node m32471040nodes_14 m32471040nodes_21)) (@treeBlock_merge 29 15 15 m32471040node (@treeBlock_merge 29 7 8 m32471040node m32471040nodes_29 m32471040nodes_36) (@treeBlock_merge 44 7 8 m32471040node m32471040nodes_44 m32471040nodes_51)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471040lower : Lower 32471040 m32471040stock 10754048 7 :=
  checkedBound (bounds := m32471040bounds) (count := 59) (fuel := 6) (forest := m32471040forest) (links := m32471040links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23812096lower) m28141568lower) m15153152lower) (by decide +kernel) m32471040roots m32471040nodes
def m31388672stock : List Nat := [29696, 950272, 1082368, 4329472, 8658944, 17317888, 30408704]
def m31388672fact : Nat × List Nat × Nat × Nat := (31388672, m31388672stock, 7, 8688640)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31388672lower : Lower 31388672 m31388672stock 8688640 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x500000000000000, 0x945e0c5ed4039ac, 0x13]) 5 i.val)) m32471040lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33553408stock : List Nat := [31744, 1015808, 1082368, 2164736, 4329472, 8658944, 17317888, 32505856]
def m33553408fact : Nat × List Nat × Nat × Nat := (33553408, m33553408stock, 8, 10787840)
def m33553408bounds : BoundsList := [m32471040fact, m31388672fact]
def m33553408forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33553408links : LinksFn := fun _ _ => none
def m33553408root := rootAt 33553408 10787840 m33553408stock 7 0 m33553408bounds m33553408forest m33553408links
def m33553408node := nodeAt 33553408 10787840 m33553408stock 7 0 m33553408bounds m33553408forest m33553408links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408roots_0 : treeBlock 0 256 m33553408root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408roots : treeBlock 0 256 m33553408root = true := m33553408roots_0
theorem m33553408nodes : treeBlock 0 0 m33553408node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553408lower : Lower 33553408 m33553408stock 10787840 8 :=
  checkedBound (bounds := m33553408bounds) (count := 0) (fuel := 7) (forest := m33553408forest) (links := m33553408links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m31388672lower) m32471040lower) (by decide +kernel) m33553408roots m33553408nodes
def m31488030stock : List Nat := [30, 30720, 2099202, 4198404, 8396808, 16793616, 31457280]
def m31488030fact : Nat × List Nat × Nat × Nat := (31488030, m31488030stock, 7, 10491908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31488030lower : Lower 31488030 m31488030stock 10491908 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa80000000000000, 0x6356020861062d7, 0xe]) 5 i.val)) m32471040lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m13644813stock : List Nat := [13, 13312, 1049601, 4198404, 8396808, 13631488]
def m13644813fact : Nat × List Nat × Nat × Nat := (13644813, m13644813stock, 6, 8393732)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644813lower : Lower 13644813 m13644813stock 8393732 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x842108421b5e81, 0x635410886008421, 0x1]) 5 i.val)) m15138830lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15744015stock : List Nat := [15, 15360, 1049601, 2099202, 4198404, 8396808, 15728640]
def m15744015fact : Nat × List Nat × Nat × Nat := (15744015, m15744015stock, 7, 10492932)
def m15744015bounds : BoundsList := [m14694414fact, m13644813fact]
def m15744015forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15744015links : LinksFn := fun _ _ => none
def m15744015root := rootAt 15744015 10492932 m15744015stock 6 0 m15744015bounds m15744015forest m15744015links
def m15744015node := nodeAt 15744015 10492932 m15744015stock 6 0 m15744015bounds m15744015forest m15744015links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015roots_0 : treeBlock 0 128 m15744015root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015roots : treeBlock 0 128 m15744015root = true := m15744015roots_0
theorem m15744015nodes : treeBlock 0 0 m15744015node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015lower : Lower 15744015 m15744015stock 10492932 7 :=
  checkedBound (bounds := m15744015bounds) (count := 0) (fuel := 6) (forest := m15744015forest) (links := m15744015links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m13644813lower) m14694414lower) (by decide +kernel) m15744015roots m15744015nodes
def m32537631stock : List Nat := [31, 31744, 1049601, 2099202, 4198404, 8396808, 16793616, 32505856]
def m32537631fact : Nat × List Nat × Nat × Nat := (32537631, m32537631stock, 8, 10492932)
def m32537631bounds : BoundsList := [m31488030fact, m15744015fact]
def m32537631forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32537631links : LinksFn := fun _ _ => none
def m32537631root := rootAt 32537631 10492932 m32537631stock 7 0 m32537631bounds m32537631forest m32537631links
def m32537631node := nodeAt 32537631 10492932 m32537631stock 7 0 m32537631bounds m32537631forest m32537631links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32537631roots_0 : treeBlock 0 256 m32537631root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32537631roots : treeBlock 0 256 m32537631root = true := m32537631roots_0
theorem m32537631nodes : treeBlock 0 0 m32537631node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32537631lower : Lower 32537631 m32537631stock 10492932 8 :=
  checkedBound (bounds := m32537631bounds) (count := 0) (fuel := 7) (forest := m32537631forest) (links := m32537631links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744015lower) m31488030lower) (by decide +kernel) m32537631roots m32537631nodes
def m1047583stock : List Nat := [31, 31744, 33793, 67586, 135172, 270344, 540688, 1015808]
def m1047583fact : Nat × List Nat × Nat × Nat := (1047583, m1047583stock, 8, 302084)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1047583lower : Lower 1047583 m1047583stock 302084 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52ca5294a418801, 0x945f0294a52b9ac, 0x13]) 5 i.val)) m32537631lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m32471070stock : List Nat := [30, 30720, 983040, 2164738, 4329476, 8658952, 17317904, 31457280]
def m32471070fact : Nat × List Nat × Nat × Nat := (32471070, m32471070stock, 8, 10754052)
def m32471070bounds : BoundsList := [m15153166fact]
def m32471070forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32471070links : LinksFn := fun _ _ => none
def m32471070root := rootAt 32471070 10754052 m32471070stock 7 0 m32471070bounds m32471070forest m32471070links
def m32471070node := nodeAt 32471070 10754052 m32471070stock 7 0 m32471070bounds m32471070forest m32471070links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471070roots_0 : treeBlock 0 256 m32471070root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471070roots : treeBlock 0 256 m32471070root = true := m32471070roots_0
theorem m32471070nodes : treeBlock 0 0 m32471070node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471070lower : Lower 32471070 m32471070stock 10754052 8 :=
  checkedBound (bounds := m32471070bounds) (count := 0) (fuel := 7) (forest := m32471070forest) (links := m32471070links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15153166lower) (by decide +kernel) m32471070roots m32471070nodes
def m31388701stock : List Nat := [29, 29696, 950272, 1082369, 4329476, 8658952, 17317904, 30408704]
def m31388701fact : Nat × List Nat × Nat × Nat := (31388701, m31388701stock, 8, 8688644)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31388701lower : Lower 31388701 m31388701stock 8688644 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x504210842418801, 0x945e1c5ed40b9ac, 0x13]) 5 i.val)) m32471070lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m20564992stock : List Nat := [19456, 622592, 1082368, 2164736, 17317888, 19922944]
def m20564992fact : Nat × List Nat × Nat × Nat := (20564992, m20564992stock, 5, 2132992)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20564992lower : Lower 20564992 m20564992stock 2132992 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x780000000000000, 0x58140c541404e00, 0xe]) 5 i.val)) m28141568lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m24894464stock : List Nat := [23552, 753664, 1082368, 2164736, 4329472, 17317888, 24117248]
def m24894464fact : Nat × List Nat × Nat × Nat := (24894464, m24894464stock, 6, 2137088)
def m24894464bounds : BoundsList := [m20564992fact]
def m24894464forest : ForestFn := fun i => decodeNode 1 13 0x49a40a20dc i
def m24894464links : LinksFn := dagLookupLinks 0xcc61 0xa4d0814006e 4 2 12 2 1 3
def m24894464root := rootAt 24894464 2137088 m24894464stock 5 3 m24894464bounds m24894464forest m24894464links
def m24894464node := nodeAt 24894464 2137088 m24894464stock 5 3 m24894464bounds m24894464forest m24894464links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894464roots_0 : treeBlock 0 128 m24894464root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894464roots : treeBlock 0 128 m24894464root = true := m24894464roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894464nodes_0 : treeBlock 0 3 m24894464node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894464nodes : treeBlock 0 3 m24894464node = true := m24894464nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894464lower : Lower 24894464 m24894464stock 2137088 6 :=
  checkedBound (bounds := m24894464bounds) (count := 3) (fuel := 5) (forest := m24894464forest) (links := m24894464links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20564992lower) (by decide +kernel) m24894464roots m24894464nodes
def m24140823stock : List Nat := [23, 23552, 1049601, 2099202, 4198404, 16793616, 24117248]
def m24140823fact : Nat × List Nat × Nat × Nat := (24140823, m24140823stock, 6, 2104324)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24140823lower : Lower 24140823 m24140823stock 2104324 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5b06318c6318c63, 0x1d2b620c011386a, 0x18]) 5 i.val)) m24894464lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m777239stock : List Nat := [23, 23552, 33793, 67586, 135172, 540688, 753664]
def m777239fact : Nat × List Nat × Nat × Nat := (777239, m777239stock, 6, 39940)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m777239lower : Lower 777239 m777239stock 39940 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5306318c6318c63, 0x1c1f120c201386b, 0x13]) 5 i.val)) m24894464lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m23091222stock : List Nat := [22, 22528, 2099202, 4198404, 16793616, 23068672]
def m23091222fact : Nat × List Nat × Nat × Nat := (23091222, m23091222stock, 5, 2103300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091222lower : Lower 23091222 m23091222stock 2103300 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x100000000000000, 0x58180c541601020, 0xe]) 5 i.val)) m28141568lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m23812118stock : List Nat := [22, 22528, 720896, 2164738, 4329476, 17317904, 23068672]
def m23812118fact : Nat × List Nat × Nat × Nat := (23812118, m23812118stock, 5, 2103300)
def m23812118bounds : BoundsList := [m23091222fact]
def m23812118forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m23812118links : LinksFn := fun _ _ => none
def m23812118root := rootAt 23812118 2103300 m23812118stock 4 0 m23812118bounds m23812118forest m23812118links
def m23812118node := nodeAt 23812118 2103300 m23812118stock 4 0 m23812118bounds m23812118forest m23812118links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812118roots_0 : treeBlock 0 128 m23812118root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812118roots : treeBlock 0 128 m23812118root = true := m23812118roots_0
theorem m23812118nodes : treeBlock 0 0 m23812118node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812118lower : Lower 23812118 m23812118stock 2103300 5 :=
  checkedBound (bounds := m23812118bounds) (count := 0) (fuel := 4) (forest := m23812118forest) (links := m23812118links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23091222lower) (by decide +kernel) m23812118roots m23812118nodes
def m22729749stock : List Nat := [21, 21504, 688128, 1082369, 4329476, 17317904, 22020096]
def m22729749fact : Nat × List Nat × Nat × Nat := (22729749, m22729749stock, 5, 37892)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22729749lower : Lower 22729749 m22729749stock 37892 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x504210842408801, 0xc5e1c06d40b82c, 0x13]) 5 i.val)) m23812118lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m20565011stock : List Nat := [19, 19456, 622592, 1082369, 2164738, 17317904, 19922944]
def m20565011fact : Nat × List Nat × Nat × Nat := (20565011, m20565011stock, 5, 2132992)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20565011lower : Lower 20565011 m20565011stock 2132992 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x508421085815682, 0x141e2208201384b, 0x13]) 5 i.val)) m23812118lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m709653stock : List Nat := [21, 21504, 33793, 135172, 540688, 688128]
def m709653fact : Nat × List Nat × Nat × Nat := (709653, m709653stock, 5, 37892)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m709653lower : Lower 709653 m709653stock 37892 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x104210842108421, 0x505819bc3109001, 0xe]) 5 i.val)) m28141568lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m24894487stock : List Nat := [23, 23552, 753664, 1082369, 2164738, 4329476, 17317904, 24117248]
def m24894487fact : Nat × List Nat × Nat × Nat := (24894487, m24894487stock, 8, 2137092)
def m24894487bounds : BoundsList := [m24894464fact, m24140823fact, m777239fact, m23812118fact, m22729749fact, m20565011fact, m709653fact, m20564992fact, m23091222fact]
def m24894487forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 67 then (if Nat.blt i 33 then (unpack (packDigits [0xcd0080500203f00, 0x680a05f00320008, 0xf00320028cd0186, 0x48ca0280501206, 0xc801263409020, 0xe01c100200781dc, 0x140982ec006501, 0x2f4018802693414, 0x68323281805f000, 0x21c05f801900606, 0xf1900780383a01, 0x4c1d620]) 21 i) else (unpack (packDigits [0x8d0746684232821, 0x983a6401d320121, 0x1290140e3d30752, 0x160104a40805401, 0xbc068383342919a, 0xec4030020180044, 0x18e8e3100bc0825, 0xd30d52986a34c35, 0x8072634391a68e3, 0x1c3201e18d070c, 0x803d30712983864, 0x12688431c4106d]) 21 (i - 33))) else (if Nat.blt i 101 then (unpack (packDigits [0xcd1141ba00c4041, 0x50900de00620228, 0x4819a240cd1246, 0x2703ac018809064, 0x6389c0104f01a, 0x3345201a2903b4, 0x142b00a1541dc0, 0x71641e60033455, 0x80b20345931a2d0, 0x45f07a803101652, 0x3103d801880be03, 0x1880c493463014]) 21 (i - 67)) else (unpack (packDigits [0x419c068cc0fd00, 0x80cc6406719a340, 0x66320360c71980, 0x803d3199298cc34, 0xcc668e40287107f, 0xc034717a6393101, 0x6263b2501dc680e, 0xd01ec650f404c71, 0x68e234c713263d0, 0xc81320389931fcc, 0x38b1320cc98e2f4, 0x24b0e2f58714ac]) 21 (i - 101)))) i; (w &&& 255, w >>> 8)
def m24894487links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 68 then (if Nat.blt i 34 then (unpack (packDigits [0xc11600a844c4013, 0x83411a00c845c42, 0x8024002000f846c, 0x49004612111080, 0x1404a004e125112, 0xc09600ac2522290, 0x3e01e08d8c5a92, 0xf847c]) 13 i) else (unpack (packDigits [0x414202009000800, 0x921461a2850c48, 0x3469814c0250928, 0x85482a405202809, 0x2e89702b4254329, 0xb0b40d984ca15f3, 0x1751390dbc6d836, 0x1e00ee]) 13 (i - 34))) else (if Nat.blt i 102 then (unpack (packDigits [0x647b03d81e44f01, 0x10018004001fc2f, 0x103080830c08a04, 0x861c50e0870428a, 0x47862c91418a044, 0x114882403200900, 0x950c98a4c12609, 0x25832c]) 13 (i - 68)) else (unpack (packDigits [0x1a004f867452e6, 0x5480a30d08a8414, 0xc83602a65530290, 0x82d83682b30d982, 0xdd82e83702b70db, 0xf15f06f05780bb0, 0x2c516207085821b, 0x32458e]) 13 (i - 102)))) (fun i : Nat => if Nat.blt i 101 then (if Nat.blt i 50 then (if Nat.blt i 25 then (unpack (packDigits [0x401bc100be0003f, 0x817a240bb0e03b8, 0xdb1b05f8b82f85, 0x75a38379101ba80, 0xcd501dca20ed4d0, 0xac20f65e07aac03, 0x10143803fd941f, 0x100700866806640, 0xe6400519a0]) 21 i) else (unpack (packDigits [0x480a0186500c334, 0x4c80186340b0200, 0x400a00e050ca03, 0x1a080070446501e, 0xd05588026028100, 0x30328140140a24, 0x1918e0c8cd068c8, 0x700d0a005038012, 0x7034d3418e9]) 21 (i - 25))) else (if Nat.blt i 75 then (unpack (packDigits [0xf2530f4c8076634, 0x983a01c3f7a61, 0x94c253201198d08, 0x200f19009de984c, 0x88668423281f6, 0x844040243201081, 0x1f00e1218a07803, 0x68cd0ac08252011, 0x540102a0201]) 21 (i - 50)) else (unpack (packDigits [0x78044b006a58334, 0x8066c40320209, 0x113000818b100c, 0x1a1480a07402062, 0x30d92986a34c2f0, 0x600282a00e1bbd, 0x3101a0f80407802, 0x900d0ac05040010, 0x8c80726343518e1, 0xe]) 21 (i - 75)))) else (if Nat.blt i 152 then (if Nat.blt i 126 then (unpack (packDigits [0x600708802042010, 0xc8072341230091, 0x1c25009120048f, 0x8e930048e86825a, 0xd09c02478628361, 0x8231c3718e9980, 0x4218e2124d10d88, 0x40ca1198808a334, 0x966404a19a2]) 21 (i - 101)) else (unpack (packDigits [0x48c712466898c40, 0xc020a031c4e01a2, 0x3345201a2780a13, 0x142b8cd154050a6, 0xd164038ac01c560, 0x8bac405c4a02d80, 0x5f01a2d007168c6, 0x2310188050c0c40, 0x8068c60286349a3, 0x19]) 21 (i - 126))) else (if Nat.blt i 177 then (unpack (packDigits [0x68d01ac638d4040, 0xc020def4c6e4a63, 0x106819a3499019, 0xe3619019c050d0, 0xa1b0638d2028680, 0x8f204c7501a3880, 0x803203f18d1f469, 0x2bd62112b10464c, 0xe43348692c4]) 21 (i - 152)) else (unpack (packDigits [0x98cd1cd880e8f4c, 0xd280f0c4c761a03, 0x64c7a1943b8cd1d, 0x203d8c71ec680f8, 0x71ec068fe64c7a0, 0xe601c817a63900, 0x7701441b131d805, 0xc00d1fcc50f8040, 0x4c80e8028833203, 0x20]) 21 (i - 177))))) 5 13 6
def m24894487root := rootAt 24894487 2137092 m24894487stock 7 135 m24894487bounds m24894487forest m24894487links
def m24894487node := nodeAt 24894487 2137092 m24894487stock 7 135 m24894487bounds m24894487forest m24894487links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487roots_0 : treeBlock 0 256 m24894487root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487roots : treeBlock 0 256 m24894487root = true := m24894487roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_0 : treeBlock 0 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_8 : treeBlock 8 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_16 : treeBlock 16 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_24 : treeBlock 24 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_33 : treeBlock 33 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_41 : treeBlock 41 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_50 : treeBlock 50 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_58 : treeBlock 58 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_67 : treeBlock 67 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_75 : treeBlock 75 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_84 : treeBlock 84 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_92 : treeBlock 92 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_101 : treeBlock 101 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_109 : treeBlock 109 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_118 : treeBlock 118 8 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_126 : treeBlock 126 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes : treeBlock 0 135 m24894487node = true := (@treeBlock_merge 0 67 68 m24894487node (@treeBlock_merge 0 33 34 m24894487node (@treeBlock_merge 0 16 17 m24894487node (@treeBlock_merge 0 8 8 m24894487node m24894487nodes_0 m24894487nodes_8) (@treeBlock_merge 16 8 9 m24894487node m24894487nodes_16 m24894487nodes_24)) (@treeBlock_merge 33 17 17 m24894487node (@treeBlock_merge 33 8 9 m24894487node m24894487nodes_33 m24894487nodes_41) (@treeBlock_merge 50 8 9 m24894487node m24894487nodes_50 m24894487nodes_58))) (@treeBlock_merge 67 34 34 m24894487node (@treeBlock_merge 67 17 17 m24894487node (@treeBlock_merge 67 8 9 m24894487node m24894487nodes_67 m24894487nodes_75) (@treeBlock_merge 84 8 9 m24894487node m24894487nodes_84 m24894487nodes_92)) (@treeBlock_merge 101 17 17 m24894487node (@treeBlock_merge 101 8 9 m24894487node m24894487nodes_101 m24894487nodes_109) (@treeBlock_merge 118 8 9 m24894487node m24894487nodes_118 m24894487nodes_126))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487lower : Lower 24894487 m24894487stock 2137092 8 :=
  checkedBound (bounds := m24894487bounds) (count := 135) (fuel := 7) (forest := m24894487forest) (links := m24894487links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23091222lower) m20564992lower) m709653lower) m20565011lower) m22729749lower) m23812118lower) m777239lower) m24140823lower) m24894464lower) (by decide +kernel) m24894487roots m24894487nodes
def m14057485stock : List Nat := [13, 425984, 1081345, 4325380, 8650760, 13631488]
def m14057485fact : Nat × List Nat × Nat × Nat := (14057485, m14057485stock, 6, 8683524)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057485lower : Lower 14057485 m14057485stock 8683524 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x84210842118801, 0x945e10ded408421, 0x1]) 5 i.val)) m15138830lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16220175stock : List Nat := [15, 491520, 1081345, 2162690, 4325380, 8650760, 15728640]
def m16220175fact : Nat × List Nat × Nat × Nat := (16220175, m16220175stock, 7, 10780676)
def m16220175bounds : BoundsList := [m15138830fact, m14057485fact]
def m16220175forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16220175links : LinksFn := fun _ _ => none
def m16220175root := rootAt 16220175 10780676 m16220175stock 6 0 m16220175bounds m16220175forest m16220175links
def m16220175node := nodeAt 16220175 10780676 m16220175stock 6 0 m16220175bounds m16220175forest m16220175links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175roots_0 : treeBlock 0 128 m16220175root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175roots : treeBlock 0 128 m16220175root = true := m16220175roots_0
theorem m16220175nodes : treeBlock 0 0 m16220175node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175lower : Lower 16220175 m16220175stock 10780676 7 :=
  checkedBound (bounds := m16220175bounds) (count := 0) (fuel := 6) (forest := m16220175forest) (links := m16220175links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14057485lower) m15138830lower) (by decide +kernel) m16220175roots m16220175nodes
def m33521695stock : List Nat := [31, 1015808, 1081345, 2162690, 4325380, 8650760, 17301520, 32505856]
def m33521695fact : Nat × List Nat × Nat × Nat := (33521695, m33521695stock, 7, 10780676)
def m33521695bounds : BoundsList := [m16220175fact]
def m33521695forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33521695links : LinksFn := fun _ _ => none
def m33521695root := rootAt 33521695 10780676 m33521695stock 6 0 m33521695bounds m33521695forest m33521695links
def m33521695node := nodeAt 33521695 10780676 m33521695stock 6 0 m33521695bounds m33521695forest m33521695links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695roots_0 : treeBlock 0 256 m33521695root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695roots : treeBlock 0 256 m33521695root = true := m33521695roots_0
theorem m33521695nodes : treeBlock 0 0 m33521695node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695lower : Lower 33521695 m33521695stock 10780676 7 :=
  checkedBound (bounds := m33521695bounds) (count := 0) (fuel := 6) (forest := m33521695forest) (links := m33521695links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16220175lower) (by decide +kernel) m33521695roots m33521695nodes
def m11906048stock : List Nat := [11264, 360448, 1082368, 2164736, 8658944, 11534336]
def m11906048fact : Nat × List Nat × Nat × Nat := (11906048, m11906048stock, 6, 10783744)
def m11906048bounds : BoundsList := []
def m11906048forest : ForestFn := fun i => decodeNode 5 16 (packDigits [0x383036002e001e0, 0xc005a0650303840, 0xc5086389020805, 0xc50c638d020c06a, 0x7e00740072006c0, 0x940515039406930, 0xc8136698651366]) i
def m11906048links : LinksFn := dagLookupLinks (packDigits [0x340c1288a02800a, 0x44510404e2380d1, 0x581605455050522, 0x705c06c59258d60, 0x2027c5d2]) (packDigits [0x168406c102e000f, 0x9e0d8b06a382e18, 0x71207e883a401c, 0x4020201c159406, 0x204b1c2b141004, 0x6b1c3b14180409, 0xe405d94260d0d02, 0x54142ccd14038c, 0x40e30cd14050a81, 0x18638b0285]) 10 4 11 5 1 5
def m11906048root := rootAt 11906048 10783744 m11906048stock 5 26 m11906048bounds m11906048forest m11906048links
def m11906048node := nodeAt 11906048 10783744 m11906048stock 5 26 m11906048bounds m11906048forest m11906048links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048roots_0 : treeBlock 0 64 m11906048root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048roots : treeBlock 0 64 m11906048root = true := m11906048roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048nodes_0 : treeBlock 0 6 m11906048node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048nodes_6 : treeBlock 6 7 m11906048node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048nodes_13 : treeBlock 13 6 m11906048node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048nodes_19 : treeBlock 19 7 m11906048node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048nodes : treeBlock 0 26 m11906048node = true := (@treeBlock_merge 0 13 13 m11906048node (@treeBlock_merge 0 6 7 m11906048node m11906048nodes_0 m11906048nodes_6) (@treeBlock_merge 13 6 7 m11906048node m11906048nodes_13 m11906048nodes_19))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048lower : Lower 11906048 m11906048stock 10783744 6 :=
  checkedBound (bounds := m11906048bounds) (count := 26) (fuel := 5) (forest := m11906048forest) (links := m11906048links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m11906048roots m11906048nodes
def m27059200stock : List Nat := [25600, 819200, 1082368, 8658944, 17317888, 26214400]
def m27059200fact : Nat × List Nat × Nat × Nat := (27059200, m27059200stock, 5, 8684544)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m27059200lower : Lower 27059200 m27059200stock 8684544 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x500000000000000, 0x901e0c5c14039a0, 0x13]) 5 i.val)) m28141568lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m29223936stock : List Nat := [27648, 884736, 1082368, 2164736, 8658944, 17317888, 28311552]
def m29223936fact : Nat × List Nat × Nat × Nat := (29223936, m29223936stock, 7, 10783744)
def m29223936bounds : BoundsList := [m11906048fact, m28141568fact, m27059200fact, m20564992fact]
def m29223936forest : ForestFn := fun i => decodeNode 5 16 (packDigits [0xbe00bc00ba003e0, 0x460506038506840, 0x56685668903a505, 0x668e650d06a466c, 0x6d166916504c80d, 0x44c804c81465246, 0xc8]) i
def m29223936links : LinksFn := dagLookupLinks (packDigits [0xc8a826100804004, 0x499452210280401, 0x78b8988b95c2c54, 0x9945212fa]) (packDigits [0x2f8417810ba001f, 0xa0ca0c06a20340c, 0x716c84ae404d94, 0xb66c5334200e8a, 0x204b341c150c0a, 0x6b281c08120446, 0x828398e1ccd0fc8, 0xc499b22cd0d0522, 0x1a0e070e03a301, 0x4940a09050a6402, 0x60a1463a8b1c3c1, 0x498e1]) 9 3 11 5 1 4
def m29223936root := rootAt 29223936 10783744 m29223936stock 6 23 m29223936bounds m29223936forest m29223936links
def m29223936node := nodeAt 29223936 10783744 m29223936stock 6 23 m29223936bounds m29223936forest m29223936links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936roots_0 : treeBlock 0 128 m29223936root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936roots : treeBlock 0 128 m29223936root = true := m29223936roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936nodes_0 : treeBlock 0 11 m29223936node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936nodes_11 : treeBlock 11 12 m29223936node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936nodes : treeBlock 0 23 m29223936node = true := (@treeBlock_merge 0 11 12 m29223936node m29223936nodes_0 m29223936nodes_11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223936lower : Lower 29223936 m29223936stock 10783744 7 :=
  checkedBound (bounds := m29223936bounds) (count := 23) (fuel := 6) (forest := m29223936forest) (links := m29223936links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20564992lower) m27059200lower) m28141568lower) m11906048lower) (by decide +kernel) m29223936roots m29223936nodes
def m29223963stock : List Nat := [27, 27648, 884736, 1082369, 2164738, 8658952, 17317904, 28311552]
def m29223963fact : Nat × List Nat × Nat × Nat := (29223963, m29223963stock, 7, 10783744)
def m29223963bounds : BoundsList := [m29223936fact]
def m29223963forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m29223963links : LinksFn := fun _ _ => none
def m29223963root := rootAt 29223963 10783744 m29223963stock 6 0 m29223963bounds m29223963forest m29223963links
def m29223963node := nodeAt 29223963 10783744 m29223963stock 6 0 m29223963bounds m29223963forest m29223963links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223963roots_0 : treeBlock 0 256 m29223963root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223963roots : treeBlock 0 256 m29223963root = true := m29223963roots_0
theorem m29223963nodes : treeBlock 0 0 m29223963node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223963lower : Lower 29223963 m29223963stock 10783744 7 :=
  checkedBound (bounds := m29223963bounds) (count := 0) (fuel := 6) (forest := m29223963forest) (links := m29223963links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m29223936lower) (by decide +kernel) m29223963roots m29223963nodes
def m11906059stock : List Nat := [11, 11264, 360448, 1082369, 2164738, 8658952, 11534336]
def m11906059fact : Nat × List Nat × Nat × Nat := (11906059, m11906059stock, 7, 10783744)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906059lower : Lower 11906059 m11906059stock 10783744 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x7a8421084210842, 0xb8a4d0d45058282, 0x3]) 5 i.val)) m29223936lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33553439stock : List Nat := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856]
def m33553439fact : Nat × List Nat × Nat × Nat := (33553439, m33553439stock, 10, 10787844)
def m33553439bounds : BoundsList := [m16235535fact, m33553408fact, m32537631fact, m1047583fact, m32471070fact, m31388701fact, m24894487fact, m33521695fact, m29223963fact, m11906059fact, m29223936fact, m31388672fact, m32471040fact]
def m33553439forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 183 then (if Nat.blt i 91 then (if Nat.blt i 45 then (unpack (packDigits [0x38020090040fe00, 0x8668040260080, 0x800401c05001320, 0x820700881c0500, 0x50346680719a02c, 0x1018a0052580d31, 0xc69a0118e804668, 0x9b054c800132004, 0x4180bd801870154, 0x652801a02006402, 0x14061898190260, 0x6a1e31a07c0101e, 0x780821e4a00840, 0x861c09066c244a0, 0x682184a009c6281, 0x606069a186260a4, 0xc842c62]) 22 i) else (unpack (packDigits [0x802f0be801e882c, 0xc06503119b0c00, 0x50bf0018703031b, 0x683700e0d80103, 0x60e8022351a00d8, 0x3d01b0d4c983a02, 0x86503f00e0f8038, 0x9a0f8c50410200f, 0x83d31a1106503d4, 0x186504718e11869, 0x31a128c503d49a1, 0x384d0200d58803d, 0x1400684e00f1380, 0x301594002250004, 0x628500141518705, 0x6140c4050195140, 0x18e9386284e49]) 22 (i - 45))) else (if Nat.blt i 137 then (unpack (packDigits [0x544d496138c404e, 0x1806804d18e1786, 0x31b180c406018f, 0xc544d61c1812586, 0x8d58704d496134, 0x691a01a86506902, 0x46506d0268d4c98, 0x1a1c06546f1940d, 0xa7218a1c86806f3, 0xc9e887519b9c863, 0x31b1c8c52723101, 0x526f3101bd87072, 0xd526a6f4961bcc, 0x54a01fcc507f31b, 0xc6883315208c983, 0x120926a82496208, 0x49b0d5e88824a]) 22 (i - 91)) else (unpack (packDigits [0x823561c0d528089, 0x2380248d0bf8018, 0xf1a02406508f026, 0x8988f32623c6688, 0x5258668951a6239, 0x8e0212618989501, 0x9eb09a32026869a, 0x20238c989d31a23, 0x8e4ac23806c9f3, 0x900508d027289eb, 0x20a90050a50042, 0x68a40152a0668a7, 0xaa9258aa015aa86, 0xf0042b80688d496, 0x898b1020ab9280a, 0x1ad1898ae0212c9, 0x7a2ad1e88b402]) 22 (i - 137)))) else (if Nat.blt i 275 then (if Nat.blt i 229 then (unpack (packDigits [0x50b90042e00988d, 0x2f0084b84a02e40, 0xf4a62f1258bd014, 0x86b861c2f1258b, 0xa2e18b0c219a308, 0xc5496314056c519, 0x4020c9499b1525a, 0xa6324650c918e32, 0x2c561c31526ec51, 0x44086d16262e187, 0x61fb45872d161c3, 0x68d519a354068d5, 0x345886d149a354c, 0x87a22e1e8ad17a2, 0x650df18a235e8ab, 0x637c668df1a0380, 0x1a6235898df32]) 22 (i - 183)) else (unpack (packDigits [0x80e700e398084e5, 0xba4c52e90143980, 0x61a6398020eb318, 0x87cee4a13b9298e, 0x3c8650e53143c1, 0xf318abcc628f31a, 0x8650f60083d864e, 0x1e3e8656f31a03d, 0xfc0083f0666f36, 0xf0668ff19a3f065, 0x4963cc66ef33203, 0x5105499bcd25af3, 0xbccc51051944140, 0x361c3cc6790949b, 0xc42f23103c9872f, 0xe43c0210f319bc8, 0x1a643c6690f18]) 22 (i - 229))) else (if Nat.blt i 321 then (unpack (packDigits [0x72f261c3c8c6ef2, 0xc5d2591719a3958, 0xb499c5c08119496, 0x6511b18e46c0211, 0xc45d26f171a646c, 0x233263958731761, 0x987f2361cc8d871, 0x1a4986692601a49, 0x923621c8d269263, 0xb9898e57a2c8de8, 0x61fcb98732e61c4, 0x693119a4c406931, 0x4b98872e49a4c4c, 0x50084e1e8b2e7a2, 0x69a8d7a2b95e88e, 0x64f86513d0274f0, 0x32c4f46693d1a]) 22 (i - 275)) else (unpack (packDigits [0x554331a4f18b13d, 0x518c99431a65106, 0xc19b520c813c1a1, 0xeb13c1a75292b13, 0x5d38c688d1a7531, 0x51326538cb14f19, 0x4c4351310544687, 0x8e5540395531fd4, 0x15531a554c81571, 0x4529955320568c8, 0x7a2d45e8951321d, 0x808d496d392594e, 0xd898716219bd88c, 0x74ac2340996561c, 0x4a36792859c69f6, 0x85ac69f6b7ac236, 0xe5ba4a36b92]) 22 (i - 321))))) i; (w &&& 511, w >>> 9)
def m33553439links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 184 then (if Nat.blt i 92 then (if Nat.blt i 46 then (unpack (packDigits [0x103800b30158005, 0x4104100f103c00e, 0x160054415005401, 0x41a206801a00590, 0x1822207cc1d2070, 0xc8c2c60ac42a109, 0xd843600d803510, 0xf043c00ec4374, 0x1010403d40f403d, 0x472110c43110484, 0x14444b61248]) 14 i) else (unpack (packDigits [0x15c454314c4521, 0x521670590160458, 0x6921a0468019c46, 0x47031ad46b01ac0, 0x487501d047401cc, 0xf447a31e447721d, 0x20848021f887e01, 0x825448e721dc834, 0xf127849e0278096, 0xa002800a0028009, 0x2844a012800]) 14 (i - 46))) else (if Nat.blt i 138 then (unpack (packDigits [0x729c0a4328c4a21, 0x112c04af12b84a7, 0xb822d88b332c84b, 0x8bd12f40bc12e88, 0x84cb3302cc002f8, 0x708db13684cfb33, 0x3844e0137c4de13, 0x339c8e5238c8e21, 0x4b3c88f113b14e9, 0x5340c90213fccf, 0x43150a24209]) 14 (i - 92)) else (unpack (packDigits [0x746ed16544cd112, 0x204c813114b5126, 0x3514cc93304c853, 0x13724dc13614d81, 0x113b14e493904e4, 0x1c543450494014f, 0x53054c052c54835, 0x54c54e553814d1, 0x8055c5543550154, 0x5a5568159156055, 0x580160057c5]) 14 (i - 138)))) else (if Nat.blt i 276 then (if Nat.blt i 230 then (unpack (packDigits [0x35a816a05a09608, 0xf05b856e05b456a, 0x7305cc17125bc96, 0x17f05fc17e15ced, 0xc183060c18305fd, 0x12d83160c183060, 0x645190164018f16, 0x65419506541950, 0x736549950654195, 0xa226881a11669d9, 0x69dda526905]) 14 (i - 184)) else (unpack (packDigits [0x6cc9b306c85ae4, 0x726d85b606d45b5, 0xba86e81b916e41b, 0x1cf373c1cf070b5, 0xc1d217481d20748, 0x5c5d7075c1d3474, 0x7681d917605d807, 0x7741dd0768dda0, 0xe07781de07745dd, 0xe517815df17785d, 0x7a05e717985]) 14 (i - 230))) else (if Nat.blt i 322 then (unpack (packDigits [0x7b1deb17a85e91, 0x807d11f407cc5f3, 0xf817e01f807e01f, 0x60117e61f907e41, 0x860918206035808, 0x3860d183060b182, 0x859216085820f78, 0x186821a086821a0, 0xc487021b186c21a, 0x3118b5224988121, 0x8c863208c82]) 14 (i - 276)) else (unpack (packDigits [0x48e023718cd2330, 0x34904a3c58f0238, 0x4f8934a48591c64, 0x666196b259195ca, 0xa6f19a5a68199c, 0xd867429cc67219c, 0x9f467c19e8a7739, 0x3a2d2829a00a7e2, 0xf2a5e2961a4928f, 0xae4a966a32a84a9, 0xae46b54ac8e]) 14 (i - 322))))) (fun i : Nat => if Nat.blt i 349 then (if Nat.blt i 174 then (if Nat.blt i 87 then (if Nat.blt i 43 then (unpack (packDigits [0xc17d0b85ec0007f, 0x491817f1a05f85, 0xd078c500c028008, 0x28640090d342231, 0x99000604c010070, 0x80201000833402, 0x140410480440e0, 0x58cd010028060cd, 0x62a0580d4100080, 0xd00e01c0724b01a, 0x1004010010080c, 0x402801804012028, 0x70080100999001, 0x40600700a012058, 0x2a936098d042031, 0x1a01c0b30e0]) 22 i) else (unpack (packDigits [0xa0280c00481c01c, 0xd3450341130c503, 0xc0c810056c4c150, 0x349400e31303604, 0xd43c0080d00d0, 0x3411a5004404110, 0x43e00810a5003e6, 0x2b0e0483361080a, 0x1c13a5003c01c1, 0x30400280c80403e, 0x1080a03401014b1, 0x80121100a036010, 0xcd44e3141180a03, 0xc16bd1058642148, 0x5e0401280d04801, 0xb0e064636180cd8, 0x19]) 22 (i - 43))) else (if Nat.blt i 130 then (unpack (packDigits [0xa008188ca062328, 0x100780361c80446, 0x8360134d0041260, 0x264c3f18d8dc32, 0xb10514c384424d9, 0x341c0d006c01c45, 0x7404c1b80406e0, 0x18ca07a01c1d993, 0xc402498a08a34c2, 0xd0800401f007096, 0x2098a07e3282124, 0xc0102080d07e01c, 0x407e0102218d07, 0x82424d08c31c200, 0x8e31c2080408e32, 0x94634230d00]) 22 (i - 87)) else (unpack (packDigits [0x83282100708e334, 0x7094628240d008, 0xa2f8d00ba32a268, 0x969353324b0ca62, 0x80d09c01e33b0e0, 0x202d0c74b231427, 0xb892c2118a4b66, 0x88044a00081f8ca, 0x31d2a8c50a402b2, 0xb0ae6202b0ca882, 0x2a00a0a6c382c24, 0xa0342880d0a0034, 0xc709c0102b80d0a, 0xe278040886342f0, 0x90629309880c031, 0x30e0c692c3118d8, 0x32]) 22 (i - 130)))) else (if Nat.blt i 261 then (if Nat.blt i 217 then (unpack (packDigits [0xc0102a80408e328, 0xc70b031c2b8040a, 0xc2518d0c03402f0, 0xb801c308d00b601, 0x9930d2328318d00, 0x10350c70d434035, 0x86c008368ca0740, 0x480d49a0341e80a, 0x340378ca8da0413, 0xb0f66293d1880e2, 0x1f0070fa9353e24, 0xe0283818d09c034, 0xa08001e1b80207, 0xd390c50d4029278, 0xec6203a0cdce631, 0xf06363b98a4]) 22 (i - 174)) else (unpack (packDigits [0x2028280070f2c38, 0xcd0eaf442900a0a, 0xc2080a0aa01c298, 0xb20282c00d0ac01, 0x8d00b4034390d00, 0x343b0d00b602839, 0xee340380ca0840, 0x78c70ba0402180a, 0x34402500fe6283, 0x20e031c2200d0bc, 0x2280a8760111c00, 0x231c3580d4be034, 0x4d50892c4118a8e, 0xc43bd110c94242a, 0x66343000d08c01, 0xc70c20282380a1, 0x3b]) 22 (i - 217))) else (if Nat.blt i 305 then (unpack (packDigits [0x66283b8c7090034, 0x100f031c3100a10, 0x2480a0f2628320, 0x464c3f98a0ca04, 0x99009403444a501, 0x4c3e0ca0cc03441, 0xfa328258101086, 0x4a4d10a64c4018d, 0x345180a11a0124, 0x31bc3145b81315a, 0xa698d27634d720d, 0x4f58b32562c2640, 0xd352834c470132d, 0x84f1901386344c8, 0x1e32850bd614095, 0xb1312464c488cd1, 0x49]) 22 (i - 261)) else (unpack (packDigits [0xa334480c7120340, 0x1092c02a4bb1312, 0x4dbd61346404c0, 0x200344e99311e04, 0x8d01220404f80d9, 0x404b0101343414a, 0x9260404e98a1240, 0xd8d052e34051013, 0x41520021300344, 0xd14a028548cd14c, 0x5280215002a538c, 0x692c5380d55402b, 0x21500405624b55, 0x59b13160041570, 0x6404258b1315e94, 0x10d62035578021, 0x5a]) 22 (i - 305))))) else (if Nat.blt i 523 then (if Nat.blt i 436 then (if Nat.blt i 392 then (unpack (packDigits [0x40345b3d156af44, 0x109280415c00216, 0xc620cd1820435d8, 0xbaf456e3d11a0c4, 0xa1749405c80a1, 0x2c6030e17c94c5e, 0x17a0285fa4b17a9, 0x1b161843345fa53, 0x356280ad720086, 0xb1840375e00d92a, 0x6424cd8e92d6324, 0xec396730e19a937, 0xc71920104b01019, 0x4660d3196328650, 0x2e0355d00217a03, 0x1860375f00d9]) 22 (i - 349)) else (unpack (packDigits [0x6c396930e1a2043, 0xd11b2c436a30fda, 0x44c00d1b6f456d3, 0xac3346a80d17e03, 0xcd1b09346b98d1, 0x34600101a4c4c67, 0x14801c69b1619e3, 0xf8ca1700405700a, 0xc4c711931c23346, 0xd14a010700d01c6, 0x5780a1c031c5c80, 0x232872810974034, 0x1324464c8b0cd1e, 0xc9d3d1672f4496b, 0xd834c7400a1cc01, 0x98a5ce04076a531, 0x74]) 22 (i - 392))) else (if Nat.blt i 479 then (unpack (packDigits [0xe010758041d4631, 0x8a1dec3e772509c, 0x790d01cc036781, 0x1c6338698861862, 0xb0e628c388998de, 0x15798c51ce02a8a, 0xdf232b7a8c9de83, 0x124b2023377d8cc, 0x9378224ce0692d8, 0x4216c398530e210, 0x7c0d01ee3287b00, 0xa3287e0041f4c3c, 0xcd2006407f0cd1f, 0x8800cc1fe3287f8, 0xe628830ca20a02, 0x1e6340848cf2]) 22 (i - 436)) else (unpack (packDigits [0x31c878041e834c, 0x9322434c888cd22, 0x7c0d01ec3407a9, 0xf234c7c0d01ee34, 0xda0634c810d01, 0x338c24b62e92c74, 0x640c388fa4de349, 0xd80423204090b0e, 0x34c8e8ca23831c8, 0x71d80367480d23c, 0x9230e646c38790c, 0x6f4495310e4ac3f, 0xc720431c963d165, 0x4820c724c034818, 0x529349418d24e33, 0xcd20c334828042, 0x83]) 22 (i - 479)))) else (if Nat.blt i 610 then (if Nat.blt i 566 then (unpack (packDigits [0x4628840c720e31c, 0xe1da0368598a21, 0x39830fe5ec39973, 0x6ef459b3d126ac4, 0x98d2643349880d2, 0x107700d26893499, 0x2403348a0ca2700, 0xa8ca25cc4c91993, 0xc58921962423348, 0xd14c0284700425e, 0x9e01392804c5800, 0x2958a3990284634, 0xcd27a328a5bd629, 0xca0b162806589f8, 0x1e0109f0c727c34, 0x28632a9e8109]) 22 (i - 523)) else (unpack (packDigits [0x10a20d328a64c, 0xd0a8831e9f00d92, 0x53807122010a30, 0x903369f81092a04, 0x412c040540042, 0x28a50d3a8004249, 0x126010a30c728a6, 0x81092e0405880d, 0x345900a29834ea, 0xadbe3144e004930, 0xa10d05e2340a70c, 0x92dafa4b2a064c, 0xd029e658a18d32c, 0xf700c513a012a20, 0x8a335790cd29e31, 0x9886a4620a88d0e, 0xa9]) 22 (i - 566))) else (if Nat.blt i 654 then (unpack (packDigits [0xaf44ae190ea863f, 0xca28c334af3d16b, 0xcaa8071e8334798, 0xb06347d8d02ac31, 0xd2b694cac9902, 0x28ab9901fc3347e, 0x1fc3347e8cd1fe3, 0xb8c71fe328ad190, 0x334ad18d200334a, 0x214340ad98f202, 0xa9193218334858d, 0xc012a999621a340, 0xc51880405480713, 0x18b0d02c4337708, 0xc8c39b1b0e28e34, 0x81315401c4f8042, 0x62]) 22 (i - 610)) else (unpack (packDigits [0xc0345580729034c, 0x1015801c8b8cd18, 0x48c0d02ca04c638, 0xc431450004a3203, 0x8d3e92341910d01, 0x51b44942a0628b3, 0x2a2628a50d02d32, 0x60d32ba934958d3, 0x3450804abc9349, 0x1c631468010166, 0xb58d3e96341968d, 0x4010b6c946d9250, 0xd01a20405a00d14, 0xc6d01316a040a60, 0x6c040b700726c34, 0x1026e34c6d8131, 0x9c]) 22 (i - 654)))))) 4 13 5
def m33553439root := rootAt 33553439 10787844 m33553439stock 9 367 m33553439bounds m33553439forest m33553439links
def m33553439node := nodeAt 33553439 10787844 m33553439stock 9 367 m33553439bounds m33553439forest m33553439links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_0 : treeBlock 0 256 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots_256 : treeBlock 256 256 m33553439root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439roots : treeBlock 0 512 m33553439root = true := (@treeBlock_merge 0 256 256 m33553439root m33553439roots_0 m33553439roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_0 : treeBlock 0 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_11 : treeBlock 11 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_22 : treeBlock 22 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_33 : treeBlock 33 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_45 : treeBlock 45 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_56 : treeBlock 56 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_68 : treeBlock 68 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_79 : treeBlock 79 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_91 : treeBlock 91 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_102 : treeBlock 102 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_114 : treeBlock 114 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_125 : treeBlock 125 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_137 : treeBlock 137 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_148 : treeBlock 148 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_160 : treeBlock 160 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_171 : treeBlock 171 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_183 : treeBlock 183 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_194 : treeBlock 194 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_206 : treeBlock 206 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_217 : treeBlock 217 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_229 : treeBlock 229 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_240 : treeBlock 240 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_252 : treeBlock 252 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_263 : treeBlock 263 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_275 : treeBlock 275 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_286 : treeBlock 286 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_298 : treeBlock 298 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_309 : treeBlock 309 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_321 : treeBlock 321 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_332 : treeBlock 332 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_344 : treeBlock 344 11 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_355 : treeBlock 355 12 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes : treeBlock 0 367 m33553439node = true := (@treeBlock_merge 0 183 184 m33553439node (@treeBlock_merge 0 91 92 m33553439node (@treeBlock_merge 0 45 46 m33553439node (@treeBlock_merge 0 22 23 m33553439node (@treeBlock_merge 0 11 11 m33553439node m33553439nodes_0 m33553439nodes_11) (@treeBlock_merge 22 11 12 m33553439node m33553439nodes_22 m33553439nodes_33)) (@treeBlock_merge 45 23 23 m33553439node (@treeBlock_merge 45 11 12 m33553439node m33553439nodes_45 m33553439nodes_56) (@treeBlock_merge 68 11 12 m33553439node m33553439nodes_68 m33553439nodes_79))) (@treeBlock_merge 91 46 46 m33553439node (@treeBlock_merge 91 23 23 m33553439node (@treeBlock_merge 91 11 12 m33553439node m33553439nodes_91 m33553439nodes_102) (@treeBlock_merge 114 11 12 m33553439node m33553439nodes_114 m33553439nodes_125)) (@treeBlock_merge 137 23 23 m33553439node (@treeBlock_merge 137 11 12 m33553439node m33553439nodes_137 m33553439nodes_148) (@treeBlock_merge 160 11 12 m33553439node m33553439nodes_160 m33553439nodes_171)))) (@treeBlock_merge 183 92 92 m33553439node (@treeBlock_merge 183 46 46 m33553439node (@treeBlock_merge 183 23 23 m33553439node (@treeBlock_merge 183 11 12 m33553439node m33553439nodes_183 m33553439nodes_194) (@treeBlock_merge 206 11 12 m33553439node m33553439nodes_206 m33553439nodes_217)) (@treeBlock_merge 229 23 23 m33553439node (@treeBlock_merge 229 11 12 m33553439node m33553439nodes_229 m33553439nodes_240) (@treeBlock_merge 252 11 12 m33553439node m33553439nodes_252 m33553439nodes_263))) (@treeBlock_merge 275 46 46 m33553439node (@treeBlock_merge 275 23 23 m33553439node (@treeBlock_merge 275 11 12 m33553439node m33553439nodes_275 m33553439nodes_286) (@treeBlock_merge 298 11 12 m33553439node m33553439nodes_298 m33553439nodes_309)) (@treeBlock_merge 321 23 23 m33553439node (@treeBlock_merge 321 11 12 m33553439node m33553439nodes_321 m33553439nodes_332) (@treeBlock_merge 344 11 12 m33553439node m33553439nodes_344 m33553439nodes_355)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439lower : Lower 33553439 m33553439stock 10787844 10 :=
  checkedBound (bounds := m33553439bounds) (count := 367) (fuel := 9) (forest := m33553439forest) (links := m33553439links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m32471040lower) m31388672lower) m29223936lower) m11906059lower) m29223963lower) m33521695lower) m24894487lower) m31388701lower) m32471070lower) m1047583lower) m32537631lower) m33553408lower) m16235535lower) (by decide +kernel) m33553439roots m33553439nodes
def m33522687stock : List Nat := [31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 17302032, 32505856]
def m33522687fact : Nat × List Nat × Nat × Nat := (33522687, m33522687stock, 10, 10780900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522687lower : Lower 33522687 m33522687stock 10780900 10 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3154a5294418820, 0xbdab49ca307a507, 0x18]) 5 i.val)) m33553439lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16220655stock : List Nat := [15, 480, 491520, 1081377, 2162754, 4325508, 8651016, 15728640]
def m16220655fact : Nat × List Nat × Nat × Nat := (16220655, m16220655stock, 9, 10780900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655lower : Lower 16220655 m16220655stock 10780900 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314842108418820, 0xbdab424a3079107, 0x4]) 5 i.val)) m16235535lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m14070784stock : List Nat := [13312, 425984, 1082368, 4329472, 8658944, 13631488]
def m14070784fact : Nat × List Nat × Nat × Nat := (14070784, m14070784stock, 6, 8688640)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070784lower : Lower 14070784 m14070784stock 8688640 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x500000000000000, 0x945e005ed4001ac]) 5 i.val)) m15153152lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16235520stock : List Nat := [15360, 491520, 1082368, 2164736, 4329472, 8658944, 15728640]
def m16235520fact : Nat × List Nat × Nat × Nat := (16235520, m16235520stock, 7, 10787840)
def m16235520bounds : BoundsList := [m15153152fact, m14070784fact]
def m16235520forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16235520links : LinksFn := fun _ _ => none
def m16235520root := rootAt 16235520 10787840 m16235520stock 6 0 m16235520bounds m16235520forest m16235520links
def m16235520node := nodeAt 16235520 10787840 m16235520stock 6 0 m16235520bounds m16235520forest m16235520links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots_0 : treeBlock 0 128 m16235520root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots : treeBlock 0 128 m16235520root = true := m16235520roots_0
theorem m16235520nodes : treeBlock 0 0 m16235520node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520lower : Lower 16235520 m16235520stock 10787840 7 :=
  checkedBound (bounds := m16235520bounds) (count := 0) (fuel := 6) (forest := m16235520forest) (links := m16235520links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14070784lower) m15153152lower) (by decide +kernel) m16235520roots m16235520nodes
def m16220640stock : List Nat := [480, 491520, 1081376, 2162752, 4325504, 8651008, 15728640]
def m16220640fact : Nat × List Nat × Nat × Nat := (16220640, m16220640stock, 7, 10780896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220640lower : Lower 16220640 m16220640stock 10780896 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314000000000000, 0xbdab404a3078107]) 5 i.val)) m16235520lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15139264stock : List Nat := [448, 458752, 2162752, 4325504, 8651008, 14680064]
def m15139264fact : Nat × List Nat × Nat × Nat := (15139264, m15139264stock, 6, 10748096)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139264lower : Lower 15139264 m15139264stock 10748096 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x300000000000000, 0xbdaa004a3000107]) 5 i.val)) m15153152lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m12595584stock : List Nat := [384, 12288, 4198528, 8397056, 12582912]
def m12595584fact : Nat × List Nat × Nat × Nat := (12595584, m12595584stock, 4, 8392832)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12595584lower : Lower 12595584 m12595584stock 8392832 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x380000000000000, 0x5da8002cc]) 5 i.val)) m473088lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m14694848stock : List Nat := [448, 14336, 2099264, 4198528, 8397056, 14680064]
def m14694848fact : Nat × List Nat × Nat × Nat := (14694848, m14694848stock, 5, 10492096)
def m14694848bounds : BoundsList := [m12595584fact]
def m14694848forest : ForestFn := fun i => decodeNode 1 11 0x18f41a870 i
def m14694848links : LinksFn := dagLookupLinks 0xcc61 0x2c78834038 4 2 10 2 1 3
def m14694848root := rootAt 14694848 10492096 m14694848stock 4 3 m14694848bounds m14694848forest m14694848links
def m14694848node := nodeAt 14694848 10492096 m14694848stock 4 3 m14694848bounds m14694848forest m14694848links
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
theorem m14694848lower : Lower 14694848 m14694848stock 10492096 5 :=
  checkedBound (bounds := m14694848bounds) (count := 3) (fuel := 4) (forest := m14694848forest) (links := m14694848links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12595584lower) (by decide +kernel) m14694848roots m14694848nodes
def m12988800stock : List Nat := [384, 12288, 393216, 4329600, 8659200, 12582912]
def m12988800fact : Nat × List Nat × Nat × Nat := (12988800, m12988800stock, 5, 8654976)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12988800lower : Lower 12988800 m12988800stock 8654976 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x41c00, 0xbd80004a20001ac]) 5 i.val)) m12988428lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m338240stock : List Nat := [320, 10240, 67648, 270592, 327680]
def m338240fact : Nat × List Nat × Nat × Nat := (338240, m338240stock, 4, 264256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m338240lower : Lower 338240 m338240stock 264256 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x300000000000000, 0x49a80020b]) 5 i.val)) m473088lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m10824000stock : List Nat := [320, 10240, 327680, 2164800, 8659200, 10485760]
def m10824000fact : Nat × List Nat × Nat × Nat := (10824000, m10824000stock, 5, 10750016)
def m10824000bounds : BoundsList := [m338240fact]
def m10824000forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m10824000links : LinksFn := fun _ _ => none
def m10824000root := rootAt 10824000 10750016 m10824000stock 4 0 m10824000bounds m10824000forest m10824000links
def m10824000node := nodeAt 10824000 10750016 m10824000stock 4 0 m10824000bounds m10824000forest m10824000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824000roots_0 : treeBlock 0 64 m10824000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824000roots : treeBlock 0 64 m10824000root = true := m10824000roots_0
theorem m10824000nodes : treeBlock 0 0 m10824000node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10824000lower : Lower 10824000 m10824000stock 10750016 5 :=
  checkedBound (bounds := m10824000bounds) (count := 0) (fuel := 4) (forest := m10824000forest) (links := m10824000links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m338240lower) (by decide +kernel) m10824000roots m10824000nodes
def m405888stock : List Nat := [384, 12288, 135296, 270592, 393216]
def m405888fact : Nat × List Nat × Nat × Nat := (405888, m405888stock, 4, 266368)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m405888lower : Lower 405888 m405888stock 266368 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x380000000000000, 0x49a80022c]) 5 i.val)) m473088lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15153600stock : List Nat := [448, 14336, 458752, 2164800, 4329600, 8659200, 14680064]
def m15153600fact : Nat × List Nat × Nat × Nat := (15153600, m15153600stock, 7, 10754240)
def m15153600bounds : BoundsList := [m15153152fact, m15139264fact, m14694848fact, m12988800fact, m10824000fact, m338240fact, m405888fact]
def m15153600forest : ForestFn := fun i => decodeNode 3 13 (packDigits [0xe01d00d832822e0, 0x334a3]) i
def m15153600links : LinksFn := dagLookupLinks 0x30a68a28844 (packDigits [0x841f0c7421b005c, 0x5cd072]) 6 3 10 3 1 4
def m15153600root := rootAt 15153600 10754240 m15153600stock 6 6 m15153600bounds m15153600forest m15153600links
def m15153600node := nodeAt 15153600 10754240 m15153600stock 6 6 m15153600bounds m15153600forest m15153600links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600roots_0 : treeBlock 0 128 m15153600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600roots : treeBlock 0 128 m15153600root = true := m15153600roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600nodes_0 : treeBlock 0 6 m15153600node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600nodes : treeBlock 0 6 m15153600node = true := m15153600nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600lower : Lower 15153600 m15153600stock 10754240 7 :=
  checkedBound (bounds := m15153600bounds) (count := 6) (fuel := 6) (forest := m15153600forest) (links := m15153600links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m405888lower) m338240lower) m10824000lower) m12988800lower) m14694848lower) m15139264lower) m15153152lower) (by decide +kernel) m15153600roots m15153600nodes
def m14071200stock : List Nat := [416, 13312, 425984, 1082400, 4329600, 8659200, 13631488]
def m14071200fact : Nat × List Nat × Nat × Nat := (14071200, m14071200stock, 7, 8688800)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071200lower : Lower 14071200 m14071200stock 8688800 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x500083940000000, 0x945e005ed4001ac]) 5 i.val)) m15153600lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16236000stock : List Nat := [480, 15360, 491520, 1082400, 2164800, 4329600, 8659200, 15728640]
def m16236000fact : Nat × List Nat × Nat × Nat := (16236000, m16236000stock, 8, 10788064)
def m16236000bounds : BoundsList := [m16235520fact, m16220640fact, m15153600fact, m14071200fact]
def m16236000forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16236000links : LinksFn := fun _ _ => none
def m16236000root := rootAt 16236000 10788064 m16236000stock 7 0 m16236000bounds m16236000forest m16236000links
def m16236000node := nodeAt 16236000 10788064 m16236000stock 7 0 m16236000bounds m16236000forest m16236000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots_0 : treeBlock 0 256 m16236000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots : treeBlock 0 256 m16236000root = true := m16236000roots_0
theorem m16236000nodes : treeBlock 0 0 m16236000node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000lower : Lower 16236000 m16236000stock 10788064 8 :=
  checkedBound (bounds := m16236000bounds) (count := 0) (fuel := 7) (forest := m16236000forest) (links := m16236000links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14071200lower) m15153600lower) m16220640lower) m16235520lower) (by decide +kernel) m16236000roots m16236000nodes
def m15153614stock : List Nat := [14, 448, 14336, 458752, 2164802, 4329604, 8659208, 14680064]
def m15153614fact : Nat × List Nat × Nat × Nat := (15153614, m15153614stock, 8, 10754244)
def m15153614bounds : BoundsList := [m15153166fact]
def m15153614forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15153614links : LinksFn := fun _ _ => none
def m15153614root := rootAt 15153614 10754244 m15153614stock 7 0 m15153614bounds m15153614forest m15153614links
def m15153614node := nodeAt 15153614 10754244 m15153614stock 7 0 m15153614bounds m15153614forest m15153614links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153614roots_0 : treeBlock 0 256 m15153614root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153614roots : treeBlock 0 256 m15153614root = true := m15153614roots_0
theorem m15153614nodes : treeBlock 0 0 m15153614node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153614lower : Lower 15153614 m15153614stock 10754244 8 :=
  checkedBound (bounds := m15153614bounds) (count := 0) (fuel := 7) (forest := m15153614forest) (links := m15153614links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15153166lower) (by decide +kernel) m15153614roots m15153614nodes
def m14071213stock : List Nat := [13, 416, 13312, 425984, 1082401, 4329604, 8659208, 13631488]
def m14071213fact : Nat × List Nat × Nat × Nat := (14071213, m14071213stock, 8, 8688804)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071213lower : Lower 14071213 m14071213stock 8688804 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x504283942118801, 0x945e10ded4085ac, 0x1]) 5 i.val)) m15153614lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15744495stock : List Nat := [15, 480, 15360, 1049633, 2099266, 4198532, 8397064, 15728640]
def m15744495fact : Nat × List Nat × Nat × Nat := (15744495, m15744495stock, 7, 10493156)
def m15744495bounds : BoundsList := [m15744015fact]
def m15744495forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15744495links : LinksFn := fun _ _ => none
def m15744495root := rootAt 15744495 10493156 m15744495stock 6 0 m15744495bounds m15744495forest m15744495links
def m15744495node := nodeAt 15744495 10493156 m15744495stock 6 0 m15744495bounds m15744495forest m15744495links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495roots_0 : treeBlock 0 256 m15744495root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495roots : treeBlock 0 256 m15744495root = true := m15744495roots_0
theorem m15744495nodes : treeBlock 0 0 m15744495node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495lower : Lower 15744495 m15744495stock 10493156 7 :=
  checkedBound (bounds := m15744495bounds) (count := 0) (fuel := 6) (forest := m15744495forest) (links := m15744495links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744015lower) (by decide +kernel) m15744495roots m15744495nodes
def m507375stock : List Nat := [15, 480, 15360, 33825, 67650, 135300, 270600, 491520]
def m507375fact : Nat × List Nat × Nat × Nat := (507375, m507375stock, 7, 302308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375lower : Lower 507375 m507375stock 302308 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52c88394c418801, 0x945f021084211ac, 0x4]) 5 i.val)) m15744495lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11906411stock : List Nat := [11, 352, 11264, 360448, 1082401, 2164802, 8659208, 11534336]
def m11906411fact : Nat × List Nat × Nat × Nat := (11906411, m11906411stock, 7, 10783840)
def m11906411bounds : BoundsList := [m11906059fact]
def m11906411forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m11906411links : LinksFn := fun _ _ => none
def m11906411root := rootAt 11906411 10783840 m11906411stock 6 0 m11906411bounds m11906411forest m11906411links
def m11906411node := nodeAt 11906411 10783840 m11906411stock 6 0 m11906411bounds m11906411forest m11906411links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906411roots_0 : treeBlock 0 256 m11906411root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906411roots : treeBlock 0 256 m11906411root = true := m11906411roots_0
theorem m11906411nodes : treeBlock 0 0 m11906411node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906411lower : Lower 11906411 m11906411stock 10783840 7 :=
  checkedBound (bounds := m11906411bounds) (count := 0) (fuel := 6) (forest := m11906411forest) (links := m11906411links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11906059lower) (by decide +kernel) m11906411roots m11906411nodes
def m7576807stock : List Nat := [7, 224, 7168, 229376, 1082401, 2164802, 4329604, 7340032]
def m7576807fact : Nat × List Nat × Nat × Nat := (7576807, m7576807stock, 7, 2137316)
def m7576807bounds : BoundsList := []
def m7576807forest : ForestFn := fun i => decodeNode 4 16 (packDigits [0xf900e900d900b90, 0x453286010503440, 0x9404634931c463]) i
def m7576807links : LinksFn := dagLookupLinks (packDigits [0x1a125d234081004, 0xe5a6d5]) (packDigits [0x7c883a421b200b9, 0x2a5010638403418, 0x40c65076342808, 0xc0389634281418, 0x498e1c0a]) 7 3 12 4 1 4
def m7576807root := rootAt 7576807 2137316 m7576807stock 6 11 m7576807bounds m7576807forest m7576807links
def m7576807node := nodeAt 7576807 2137316 m7576807stock 6 11 m7576807bounds m7576807forest m7576807links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576807roots_0 : treeBlock 0 256 m7576807root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576807roots : treeBlock 0 256 m7576807root = true := m7576807roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576807nodes_0 : treeBlock 0 11 m7576807node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576807nodes : treeBlock 0 11 m7576807node = true := m7576807nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576807lower : Lower 7576807 m7576807stock 2137316 7 :=
  checkedBound (bounds := m7576807bounds) (count := 11) (fuel := 6) (forest := m7576807forest) (links := m7576807links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m7576807roots m7576807nodes
def m492015stock : List Nat := [15, 480, 32801, 65602, 131204, 262408, 491520]
def m492015fact : Nat × List Nat × Nat × Nat := (492015, m492015stock, 7, 295140)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m492015lower : Lower 492015 m492015stock 295140 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x298842108418801, 0x945f02108421107, 0x4]) 5 i.val)) m15744015lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15729135stock : List Nat := [15, 480, 1048609, 2097218, 4194436, 8388872, 15728640]
def m15729135fact : Nat × List Nat × Nat × Nat := (15729135, m15729135stock, 7, 10485988)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15729135lower : Lower 15729135 m15729135stock 10485988 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314842108418820, 0xbdab42108421107, 0x4]) 5 i.val)) m15744015lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16236015stock : List Nat := [15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640]
def m16236015fact : Nat × List Nat × Nat × Nat := (16236015, m16236015stock, 10, 10788068)
def m16236015bounds : BoundsList := [m16235535fact, m16220655fact, m16236000fact, m15153614fact, m14071213fact, m15744495fact, m507375fact, m11906411fact, m7576807fact, m492015fact, m14071200fact, m15153600fact, m15729135fact, m16220175fact, m16220640fact]
def m16236015forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 609 then (if Nat.blt i 304 then (if Nat.blt i 152 then (if Nat.blt i 76 then (if Nat.blt i 38 then (unpack (packDigits [0x20090010bc800, 0x15003008803020, 0x318e006195003, 0x21002496003315, 0xc18e80231a00a, 0x19b0024a000c1a0, 0x21a080232000f, 0x32001231401231b, 0x164a000249b002, 0x61c01649601601b, 0x261c0024a1002, 0x401d01b0017a2, 0x2000801d19a01e, 0xe82001a021004, 0x2019502019a023, 0x19a]) 24 i) else (unpack (packDigits [0x26195026015826, 0x19b020496026310, 0x2031b02019402b, 0x61c02049b020496, 0x3201403100881d, 0x1481d32003119a, 0x81d320035020035, 0x31a03902101d020, 0x3c19b01d49a039, 0x31b01d1a003c194, 0x4031b04032001d, 0x32101d61c040496, 0x1d4a101d31a044, 0x7a201d62101d61c, 0x4a00404a021001, 0x8]) 24 (i - 38))) else (if Nat.blt i 114 then (unpack (packDigits [0x4c01484c00404c, 0x31004c19b04c18f, 0x4a01a05200884a, 0x805500f05401a, 0x5419505418f054, 0x2104a01a84a310, 0x5d19504a19a05b, 0x32104a31504a18e, 0x6218a00149604a, 0x19a06318e063195, 0x6731a062315062, 0x31b06261c067310, 0x161c062496062, 0x18f06e18a06d18e, 0x7018a07019a06e, 0x496]) 24 (i - 76)) else (unpack (packDigits [0x6e31006e19b06e, 0x32007618a86d61c, 0x7831407819586d, 0x19407b19b07a320, 0x7e19b86d31b07a, 0x49b08031506d31a, 0x88331a06d61c080, 0x194085008084193, 0x84194087194084, 0x31488a19588331a, 0x88349608c310083, 0x496883496083315, 0x89131009131b06d, 0x49606d61c091314, 0x6d49b86d61c095, 0x61c]) 24 (i - 114)))) else (if Nat.blt i 228 then (if Nat.blt i 190 then (unpack (packDigits [0x9a19b09918e801, 0x1a109932009a314, 0x9f31009931a09d, 0x3140a131b099320, 0x9949b0993200a1, 0x4960a519b0a54a0, 0x994a109961c0a5, 0x19b8017a209961c, 0xac3140ad1a60ac, 0x1a08014a60ac49a, 0xb331b0b10210b1, 0x61c0b149b0b1314, 0xb70210b71a1001, 0x31a0b918e0b9195, 0x8b74960b73150b7, 0x49a]) 24 (i - 152)) else (unpack (packDigits [0x14a00bf1a1801, 0x49b0c23140c131b, 0xc131b0c161c0c2, 0x61c0c631b0c6320, 0xc131a0c93210c1, 0x49b0017a20c14a1, 0xcd6210cd31b0cd, 0x19b8d14a00017a2, 0x8d161c0d34960d1, 0x61c8d161c0d149b, 0x8d84960d84a1001, 0x61c0017a20d849a, 0x16218017a20dc, 0x90e00dc8007a2, 0xe30150e20140e1, 0xe]) 24 (i - 190))) else (if Nat.blt i 266 then (unpack (packDigits [0xe21950e201a8e2, 0x31a8e23100e219b, 0xe161c0e24960e2, 0xe0ed0150ec020, 0xec18e0ef1950ec, 0x210e14960ec315, 0xf519b0e119a0f3, 0x31b0e11a08e1194, 0xe13210e13140f8, 0x7a20e161c0e149b, 0xff0040fe01b0e0, 0xe8fe18e0ff00e, 0x102194102014102, 0x201060148fe314, 0x1081941080208fe, 0x314]) 24 (i - 228)) else (unpack (packDigits [0x10b00e10b0210fe, 0x31a10b19410d18e, 0x1111940fe49a10b, 0x49b111310111195, 0x1161a10fe61c111, 0x31a11619411718e, 0x11b3140fe49a116, 0x31b11b31011b195, 0xfe4a10fe61c11b, 0x7a20fe6210fe61c, 0x1250041240210e0, 0x1a12700e924014, 0x12a01a12419a127, 0x18f12a00812b00f, 0x12401a92431012a, 0x21]) 24 (i - 266))))) else (if Nat.blt i 456 then (if Nat.blt i 380 then (if Nat.blt i 342 then (unpack (packDigits [0x132195124014130, 0x1b13419a12418e, 0x13431013418f134, 0x49612431512461c, 0x13c19513b18a0e0, 0x31513b19b13b18e, 0x8e061c13b49613b, 0x19414319b142194, 0x14219a1451a1142, 0x32114231414731b, 0x94249b142496142, 0x7a214261c1424a0, 0x1501a614f19b8e0, 0x1a08e031a14f194, 0x15531b153021153, 0x314]) 24 (i - 304)) else (unpack (packDigits [0xe061c15349b153, 0x1951590211591a1, 0x15d31515918e15b, 0x49a95949615931a, 0xe03201611a18e0, 0x31b16431416331b, 0x16331b16361c164, 0x3210e07a2163621, 0x16c31516a1a116a, 0x49a96a49616a31a, 0x17149b0e07a216a, 0x7a21714a117131b, 0x8e07a217561c0e0, 0xec8007a20e0621, 0x17b02017a009179, 0xf]) 24 (i - 342))) else (if Nat.blt i 418 then (unpack (packDigits [0x17b00e17d01517b, 0x19517b19417f18f, 0x97b31017b18e181, 0x49617b31517b314, 0x17a49a18702117a, 0x19418a19b17a195, 0x18d31517a1a097a, 0x31418f31b17a31a, 0x17a49a97a49617a, 0x62117a61c17a49b, 0x1970151797a217a, 0xe997314198004, 0x19c02099702019a, 0x19a19e02119749a, 0x19e3141a031419e, 0x31a]) 24 (i - 380)) else (unpack (packDigits [0x1a419519749a19e, 0x1941a619b19731a, 0x19731b1973141a6, 0x49619749a1aa321, 0x1ad49b1ad49a197, 0x49b19749a99761c, 0x19761c1974a1197, 0x1a1797a2197621, 0x1b70091b70041b6, 0x3101b718a1b700f, 0x9b64961b73151b7, 0xe1bf0151be00e, 0x1c100f1c101a1be, 0x1b1be3101c118a, 0x1be3101be1951be, 0x496]) 24 (i - 418)))) else (if Nat.blt i 532 then (if Nat.blt i 494 then (unpack (packDigits [0x9b661c1be49b1be, 0x159b60201cb00f, 0x1cd00e1ce0201cd, 0x18f1d101a9b6194, 0x1d13101d11951d1, 0x91d601b1b6496, 0x1d63141d70141d7, 0x1941db18a1d600f, 0x1d61949d618c1dc, 0x18d1e03141d6310, 0x9d600e1e23101e0, 0x49a1e501b9b6314, 0x1e719b1e718f1b6, 0x61c1e749b1e7496, 0x9ec18a1ec1951b6, 0x18e]) 24 (i - 456)) else (unpack (packDigits [0x1b661c1ec3101ec, 0x31b1f13101f1310, 0x9b661c1f13181f3, 0x4961b631b9b6315, 0x9b661c1f849b1f8, 0x3191fc49b1b6496, 0x1ff61c1fc00e1fd, 0x61c1b649b9b6014, 0x20400420301b179, 0x1420600ea0300e, 0x20600e208020206, 0x2020b014a03194, 0x20319420d020a03, 0x31a20f00e20f021, 0x21318f20349a20f, 0x194]) 24 (i - 494))) else (if Nat.blt i 570 then (unpack (packDigits [0x215310215194203, 0x31020319b20361c, 0x2034a1203314a03, 0x7a220362120361c, 0xa1f00421f021179, 0x1a21f01a22100e, 0x22300e224009223, 0x18a22300822600f, 0x22318ea23312228, 0x31022319322318f, 0x21f01aa1f315223, 0x19423118f21f021, 0x21f18e23319521f, 0x314a1f49e235310, 0x23931f21f31521f, 0xe]) 24 (i - 532)) else (unpack (packDigits [0x1794a121f49621f, 0x19423e18f23d18a, 0x23d18e24019523d, 0x31523d314a3d310, 0x23d49b23d49623d, 0x1524819497961c, 0x24b19b248020249, 0x1b24d1a0248194, 0x24d18e24f19524d, 0x49624d31524d310, 0x25531b2481a1248, 0x49b248496248314, 0x24862124861c248, 0x1a625c1959797a2, 0x25f1a625e19b979, 0x31a25e194]) 24 (i - 570)))))) else (if Nat.blt i 914 then (if Nat.blt i 761 then (if Nat.blt i 685 then (if Nat.blt i 647 then (unpack (packDigits [0x2620212621a0979, 0x31b26231a264315, 0xa62496262314266, 0x61c26249b26249a, 0x26d02126c1a1179, 0x19426f18f26c314, 0x26f19a26f314270, 0x18e27419526c49a, 0xa6c31a27631026c, 0x31526c49a278314, 0x26c49626c31aa6c, 0x49627d01527d49a, 0x2811a197949aa6c, 0x31a283315179620, 0x28449b284015284, 0x61c]) 24 (i - 609)) else (unpack (packDigits [0x28932128331b283, 0x7a228362128349a, 0x28e31428d31b179, 0x314a8d61c28e015, 0x2934961797a228d, 0x7a22934a1293496, 0x29701b29749a979, 0x49b1797a2297621, 0x9797a229b01b29b, 0x62029f4a197949b, 0x1797a22a161c179, 0x7a22a30212a3621, 0x8007a2179621979, 0x202a90092a80f4, 0x2aa1942ab00caaa, 0xf]) 24 (i - 647))) else (if Nat.blt i 723 then (unpack (packDigits [0x2af0142aa3142ad, 0x18c2b118a2af009, 0xaaa18e2b33102af, 0x18f2aa0152aa014, 0x2b91952aa1942b7, 0x122bb3102aa18e, 0x2aa3152aa314aaa, 0x142c00212a9496, 0x2c3192aa931a2c0, 0x31a2c31942c4020, 0x2a949a2c71952a9, 0x3102c918f2c919a, 0x2c931b2c93122cb, 0x61c2c93142ce496, 0xaa919b2a919aaa9, 0x1a0]) 24 (i - 685)) else (unpack (packDigits [0x2a931a2d43152a9, 0x4962a93142d631b, 0x2a949aaa91982d8, 0x61c2a94a12a949b, 0x2df0152a87a22a9, 0xeadf3142e0004, 0xadf0202e201a2e2, 0x20adf0202e501a, 0x2e90212df49a2e7, 0x31a2e93142e919a, 0x2df31a2ed1952df, 0x3142ef1942ef19b, 0x2df3212df31b2df, 0x61c2f549a2df496, 0x2df49b2df49aadf, 0x4a1]) 24 (i - 723)))) else (if Nat.blt i 837 then (if Nat.blt i 799 then (unpack (packDigits [0x2a87a22df61c2df, 0x92fd0042fc01a, 0x2fd18a2fd00f2fd, 0x4962fd3102fd195, 0x30502030400fafc, 0x15afc18e304008, 0x30a01aafc020308, 0x31030a19530a18f, 0x30f01b2fc49630a, 0x1431100f30f009, 0x30f18a30f194311, 0x31031518a315194, 0xb0f31030f194b0f, 0x31a31b01bafc314, 0x31d49631d18f2fc, 0x61c]) 24 (i - 761)) else (unpack (packDigits [0xb2018a3201952fc, 0x19432319b32018e, 0x32031b320310320, 0x3103283102fc61c, 0x2fc315afc61c328, 0x314b2c31032c31b, 0x2fc31bafc61c32c, 0x61c331014b31496, 0x2fc49bafc496afc, 0x433701b2a861c, 0x33a014b3700e338, 0x19433c020b37020, 0x33f00e33e021337, 0x19a33e19433f014, 0x33749a33e31a33e, 0x18f]) 24 (i - 799))) else (if Nat.blt i 875 then (unpack (packDigits [0x347194337194345, 0x31b34731034719b, 0x33719b33761c347, 0x321337314b37310, 0x3374a133731a34f, 0x7a233762133761c, 0xb550043550212a8, 0x1a35501a357014, 0x35900e35a009359, 0x18a35900835c00f, 0x35918f35918eb59, 0x2135501ab55310, 0x35519436418f355, 0x31035518e366195, 0x355315355314b55, 0x496]) 24 (i - 837)) else (unpack (packDigits [0x36d18f36c18a2a8, 0x18e36f19536c194, 0x36c314b6c31036c, 0x49636c31b36c315, 0x377195aa861c36c, 0x1a637718e3781a0, 0x37a19437b18e37a, 0x31a37e31437749a, 0x38119aaa8620377, 0x1a038102038201b, 0x38418f38401b384, 0x1a1381496384310, 0x381496381315381, 0x7a238161c3814a1, 0xaa81a638f19baa8, 0x213911a0]) 24 (i - 875))))) else (if Nat.blt i 1066 then (if Nat.blt i 990 then (if Nat.blt i 952 then (unpack (packDigits [0x39131a393315391, 0x49639131439531b, 0x39149b39149ab91, 0x2139b1a12a861c, 0x39e18f39b19439c, 0x18e3a019539b194, 0x3a019a3a03143a1, 0x314b9b31039b31a, 0x39b49a3a731539b, 0x3103a90153a931a, 0x39b31ab9b4963a9, 0x1a1aa849ab9b496, 0x3b23152a84a03b0, 0x61c3b30153b331a, 0x2a87a23b231b3b2, 0x31b]) 24 (i - 914)) else (unpack (packDigits [0x3b90153b93143b8, 0x314bb861c3b949b, 0x3b831a3be3213b8, 0x4962a87a23b84a1, 0xaa87a23c24963c2, 0x7a23c501b3c549a, 0x3c801b3c849b2a8, 0x49baa87a23c8621, 0x3cd0213cd4a12a8, 0x7a23cd49abcd496, 0x3d361c2a84a1aa8, 0x7a22a8621aa87a2, 0x3d80093d70fc800, 0x19a3da0143d9014, 0x3dd0263d83203d9, 0x14]) 24 (i - 952))) else (if Nat.blt i 1028 then (unpack (packDigits [0x3e019a3d801a3dd, 0x4a63d81a03d8320, 0x3e50043e401a3d7, 0x43e70083e419a, 0x3ea014be701a3e8, 0x1943ec01b3e719a, 0x3e719a3ee01bbe7, 0x19a3e718e3f0195, 0x3f218a3f2015bf2, 0x3153f23103f218f, 0x3f919b3e74963f2, 0x3153e73103e7314, 0x3e74963e731b3e7, 0x8be461c3e749b, 0x40119a40201a401, 0x21]) 24 (i - 990)) else (unpack (packDigits [0x40632040119a404, 0x62140132140101b, 0xbe432040a00ebe4, 0x2140c02040c01a, 0x40c32140c32040c, 0x213e4020be4621, 0xbe449a41331a413, 0x620416320416021, 0x41919441919b3e4, 0x31441918e41b1a0, 0x3e431a41e1a13e4, 0x3203e431442031b, 0x42231042201bc22, 0x49b422496422315, 0x4293213e461c422, 0x49a]) 24 (i - 1028)))) else (if Nat.blt i 1142 then (if Nat.blt i 1104 then (unpack (packDigits [0x3e449b3e44963e4, 0x6213e461c3e44a1, 0x43101b3d77a23e4, 0x3264311a0432008, 0x4360203d7620431, 0xec36008c36004, 0x43b014c36014439, 0x21436020c36020, 0xc3649a43e31a43e, 0x18e442195436021, 0x43619444419b436, 0x31543631a4461a1, 0x43632143631b436, 0x61c4364a1436496, 0x3d77a2436621436, 0x21]) 24 (i - 1066)) else (unpack (packDigits [0x451194451008450, 0x1a045419a4501a0, 0x3d732645031a450, 0x1a459008458027, 0x3d71a0458020458, 0x18e3d732045d18a, 0xc5f1a046018a45f, 0x1a145f32046219a, 0x4661a1c5f31a464, 0x31a46831545f320, 0x45f31446a31b45f, 0x31046c19bc6c320, 0x46c31546c314c6c, 0x61c46c49b46c496, 0x45f49a47432145f, 0x496]) 24 (i - 1104))) else (if Nat.blt i 1180 then (unpack (packDigits [0x45f49b45f49ac5f, 0x62145f61c45f4a1, 0x47d18ebd77a245f, 0x1a747d32047e1a0, 0x4824a647d320480, 0x7a747d4a747d1a1, 0x48719a486194bd7, 0x1a04891a7486320, 0x4864a6486327486, 0x1a648e19abd7627, 0x48e32748e1a748e, 0x1a0bd762748e4a6, 0x4941a74941a6494, 0x7a74944a74944a6, 0x49b1a73d71a6bd7, 0x4a0]) 24 (i - 1142)) else (unpack (packDigits [0x49e1a7bd762049b, 0x62649e4a649e326, 0x4a331b3d77a649e, 0x31a4a53264a3314, 0x4a83213d74a04a3, 0x3144aa3264a831a, 0x4ad3273d749a4a8, 0x4a04af49b3d74a0, 0x3d749a4b14a13d7, 0x4964b31a1cb34a6, 0x4b349b4b349acb3, 0x7a24b36214b361c, 0x3d76204bb4a73d7, 0x6213d7620bd761c, 0x3d77a23d76273d7, 0x9283d77a7]) 24 (i - 1180))))))) i; (w &&& 2047, w >>> 11)
def m16236015links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 610 then (if Nat.blt i 305 then (if Nat.blt i 152 then (if Nat.blt i 76 then (if Nat.blt i 38 then (unpack (packDigits [0x1280b2c01620005, 0x1304098004c002, 0x4040a0004e10270, 0xb000523029001, 0xb8205c002c10160, 0x4066003208178c0, 0x76003b001a980cc, 0x3c101d840ec00, 0x4e0026840f9e07c, 0x82c0015c209c90, 0x16400b20058]) 17 i) else (unpack (packDigits [0xf002f8017c00b26, 0x8300017c20be005, 0x10018800c210600, 0x419400c81062103, 0xa420d2006618328, 0xdc006c1035081, 0xe000700037081b8, 0x107b0839241c040, 0x80083f081f420f8, 0x84308210410230, 0x2500112b088]) 17 (i - 38))) else (if Nat.blt i 114 then (unpack (packDigits [0xa004d0026801286, 0x4d042680134009, 0x802802136509b0, 0x4288014400a1085, 0x90414800a308510, 0x415430a71853042, 0x7200b71057a02b4, 0xba205c842e401, 0xbe085f002f8017c, 0x659c2fd817e00, 0x35401a430d2]) 17 (i - 76)) else (unpack (packDigits [0x6006a8435401aa0, 0x6b8c35c01ac10d, 0xf0037421b430da0, 0x438401be20de086, 0x9941cc00e600709, 0x21e800f308780c3, 0xee40f5107a803d0, 0x30fe007e083ec21, 0x438820040461fc, 0x28860042c221601, 0x4448222010c]) 17 (i - 114)))) else (if Nat.blt i 228 then (if Nat.blt i 190 then (unpack (packDigits [0x700920c465622a4, 0x895004a0424e112, 0x6804ac4256012a0, 0x4bce25a212d009, 0xd8226c0136009b0, 0x62707138009b844, 0x8a414218a1004fc, 0x115010a800524e2, 0x5738ab0454c62a4, 0xb08457862bc01, 0x59022c42162]) 17 (i - 152)) else (unpack (packDigits [0xe60b6085a082ca3, 0xc10060802f4816, 0x38061c030451820, 0x46246312018710c, 0x644332018d60c60, 0xa352219d60cd886, 0x6871b118d8046ac, 0x31c708de2c6ec23, 0xd608e62872c2390, 0x50f33c77903ae71, 0x81c23fe81f5]) 17 (i - 190))) else (if Nat.blt i 266 then (unpack (packDigits [0x901040482004100, 0x104808240412020, 0x700834241242090, 0x8402420020e110, 0x486424021109088, 0x24304217090a888, 0x42221f110e88870, 0x23111123488c24, 0x370119908cc0466, 0x11c0c8e0046e12, 0x8fc2476423b]) 17 (i - 228)) else (unpack (packDigits [0x409220090084800, 0x92284914048a024, 0x78093c049e02464, 0x94c249e424f012, 0x5524a81254012a0, 0x4bc225e012f009, 0xca326311300c980, 0x2740935289a044, 0x77013b809d444ea, 0x113e009ec24ee42, 0x3f849f824fc027c, 0x1]) 17 (i - 266))))) else (if Nat.blt i 457 then (if Nat.blt i 381 then (if Nat.blt i 343 then (unpack (packDigits [0x3414104a0045000, 0x14600a2c2516028, 0x91ca404518428c0, 0x8a6c25360299114, 0x79853c029e014e0, 0x55c22ad09550ca, 0x6832b4015810ac0, 0x12ba095c08adc25, 0xc3195e98af02576, 0x1659cb1c858c12, 0xb5825a442d2]) 17 (i - 305)) else (unpack (packDigits [0x2016d9cb6825ae3, 0x97310b9425c432e, 0x790bb065d612ea0, 0xc0505eac2f3117, 0x284612130901848, 0x8634130e618608c, 0x423320098f84c6c, 0x43310992b0c9026, 0x40019c20cd84664, 0x69a6dcd18e68063, 0xde406e28364]) 17 (i - 343))) else (if Nat.blt i 419 then (unpack (packDigits [0xb01bd04de806f21, 0x9be80df406f6237, 0xf84dfc06fc137d0, 0x4e044700138001b, 0x182708238401c18, 0x4716138a09c38ce, 0x22139009c708e30, 0x3a309c944e4807, 0xa519d280e902748, 0x9d600ea0875003, 0xeb4275a03ac]) 17 (i - 381)) else (unpack (packDigits [0x11d800ebc275c1, 0x1d904ec8076403b, 0xa94ed4076a03b31, 0x4eec277603ba09d, 0xfc677e03bd11de0, 0x7aa73c391e104e, 0xb803dc01ee00f70, 0x13dc41ee00f7007, 0xe801f28cf9407c8, 0x11f400fa007d003, 0xfac27d413e8]) 17 (i - 419)))) else (if Nat.blt i 533 then (if Nat.blt i 495 then (unpack (packDigits [0xd01f604fb007d80, 0x1f880fc027da33e, 0xd88fec07e683f11, 0x8ff907fa13fd01f, 0x200810040802030, 0x481404090a04050, 0x22040c2a0601028, 0x241202090104428, 0x1b0a0a1d0500824, 0x4a0e81070283804, 0x1098084c041d]) 17 (i - 457)) else (unpack (packDigits [0xd02131d098084c0, 0xa18010bc285a242, 0xe010d1086234300, 0x90f52878143c021, 0x282890244802230, 0x28a7044c3a25851, 0xce04641a320118c, 0x24680a340119c28, 0x6f1235911ac08d2, 0x23a011d008e234, 0x11d408e81474]) 17 (i - 495))) else (if Nat.blt i 571 then (unpack (packDigits [0xe023f011f808ea9, 0xa40051fc28fc147, 0x24120c290414810, 0xd25c092a24940a4, 0x90294804a2124ba, 0x494e14a51252812, 0x5804ab0a55052a0, 0x34af0256892b029, 0xb50a59892c8295e, 0x125d8d2e4496c34, 0x130c298034be]) 17 (i - 533)) else (unpack (packDigits [0x31263b131449881, 0xa6b8135449aa04d, 0xd8136829b024d70, 0x5375a9b814db0a6, 0xb409d624eb02750, 0x9ea24f50276a13, 0xf204f80a7b853dc, 0x24ff0a7d913e449, 0x50a82054084a00, 0x32858d41c8a0c15, 0x8d114604a28450e, 0x2]) 17 (i - 571)))))) else (if Nat.blt i 915 then (if Nat.blt i 762 then (if Nat.blt i 686 then (if Nat.blt i 648 then (unpack (packDigits [0xa968d4b02a3ce, 0xa9c094d84a62553, 0x1395004a7a353a1, 0x9544aaa205500aa, 0x684ab0255802ab0, 0x2ac0355f0aae0d5, 0xd4256812b21158c, 0x57242b8855b0aa, 0x7c2abd095e80af4, 0x2c82160dab0225, 0x16640b301598]) 17 (i - 610)) else (unpack (packDigits [0xe22cf016688b321, 0x2d8a1691ab44259, 0xd896e44b7205b90, 0x57204b9005bd5ad, 0x586baa15cb52e50, 0x2bc815db4aec897, 0xe425eb3af315794, 0x15fe6aff017d14b, 0x1063068d8302c16, 0xb21ad8ce0c3976, 0x193c2c9e064e]) 17 (i - 648))) else (if Nat.blt i 724 then (unpack (packDigits [0x50b2a81940aca00, 0xb2b819582cac065, 0xd019604cb006570, 0x596c4cb6065a0b2, 0x840cc0165e132e8, 0x6cc606630330899, 0xce266703330598c, 0x166c4b35859a44c, 0x79033c059d84cea, 0x133e019ec2cf226, 0x19fc0cfc167c]) 17 (i - 686)) else (unpack (packDigits [0x50b4189a082cfe3, 0x3458da244d0c368, 0x985a482d20268e1, 0x9a980d4a16948b4, 0xa06d5006a803530, 0x6d6016ac235585a, 0x6806b4035a01ac4, 0x6b5135a81ad02d, 0xb80b5b85adc0d6e, 0xb5f01ae4ad7206, 0x1b002d7e16be]) 17 (i - 724)))) else (if Nat.blt i 838 then (if Nat.blt i 800 then (unpack (packDigits [0x43b6149b042d820, 0x36d81b6c0db606d, 0xd8db6c0db606db0, 0x5b802dc006de136, 0xa84dc486e203708, 0xdda06ec0b7601b, 0xee06f5137a81bb5, 0x6f71b7b81bdc0d, 0xfa0b7d01be80df4, 0x3b7f01bf04df616, 0x1c140e0a06fe]) 17 (i - 762)) else (unpack (packDigits [0xe138701c380e0a9, 0x38809c400e20070, 0xc81c640e2477120, 0x5c882e3487190b8, 0x990e4a17240b918, 0x6e5c172e039701c, 0x92173983991dcbc, 0x374b03a505d280e, 0x5213a711d380e96, 0x3aa05d500ea807, 0x1d582eaa1755]) 17 (i - 800))) else (if Nat.blt i 876 then (unpack (packDigits [0x103b005d5d2eae0, 0xbb101d880ec2176, 0x381d906ec617620, 0x5da84ed2176713b, 0xe82ef4076d6bb60, 0xf06177b43bd81d, 0xc078603c209e10, 0x178803c385e182f, 0x8b0bc489e240f10, 0x13c805e3c2f1837, 0x1e542f262791]) 17 (i - 838)) else (unpack (packDigits [0x413d201e884f2cc, 0xbd389e982f4c07a, 0x585eac0f5417a90, 0x5ed40f6627ac3bd, 0xf04f7807ba13da9, 0xaf8637c20bdf11e, 0xa887d403e985f19, 0x7de0bee09f700f, 0xe513f091f7c4fbe, 0x1bf485fa02fce17, 0xfe85fbdcfda27ea, 0x3]) 17 (i - 876))))) else (if Nat.blt i 1067 then (if Nat.blt i 991 then (if Nat.blt i 953 then (unpack (packDigits [0x80c028e00c4ffc5, 0xc080a0309012380, 0x1020843026e8120, 0xa098b04a18221c1, 0xbc505a282d04158, 0x306c38331c188a0, 0x840842041d220e4, 0x484614218e10830, 0x536c288a130b090, 0xc34021a010c088, 0x21adb0d22868]) 17 (i - 915)) else (unpack (packDigits [0x104400620010f08, 0x4438220c9102288, 0xc02235711628872, 0xa28c3132a8980c4, 0xc0515e18a64c520, 0x3170d8b32c59062, 0x9228c7146306314, 0x68d90467aa32c91, 0x82c75f637d91b2, 0xc880243c321a29, 0x245032223910]) 17 (i - 953))) else (if Nat.blt i 1029 then (unpack (packDigits [0x90c8c06454722a0, 0x498064729234291, 0xf824f83262d9310, 0x25003280093f0c9, 0x8328409410ca08, 0x1296094344a1825, 0x96094b04a58252c, 0x194d04a58a52c12, 0x510ca806538529a, 0xca99654c12a419, 0x256432b20958]) 17 (i - 991)) else (unpack (packDigits [0xc0cae0256852b40, 0x4af8657452ba095, 0x30659812cc09603, 0xe59c72ce096704b, 0xb8b2dc096d0cb50, 0x12e8397404b9865, 0xf0197804bb865dc, 0x197c1cbd865e452, 0x8e0cc686601b2fe, 0xcc906644331e29, 0x266433285993]) 17 (i - 1029)))) else (if Nat.blt i 1143 then (if Nat.blt i 1105 then (unpack (packDigits [0x314d00e67093342, 0xcd60e6ac334a69a, 0x8826c0336009af0, 0x6714138a09b1a4d, 0x20138c29c604e28, 0x139809ca14e40a7, 0x9a09cc0ce602730, 0x9ce0ce70273433, 0xd104e80673c339e, 0xce98274453a209, 0x2750b3a809d3]) 17 (i - 1067)) else (unpack (packDigits [0xe14ee8677033b23, 0xcf18e78453c019d, 0x70e7b433d629e62, 0xe7d833e639f114f, 0x3454181a0a14fbc, 0x54261a101d07868, 0x300a170d0b06850, 0x1a1c650d8686074, 0x290d14828a41450, 0x1d16068ac34541a, 0x28c434601a2d]) 17 (i - 1105))) else (if Nat.blt i 1181 then (unpack (packDigits [0x9151b8a8d074642, 0x51f1e8f434762a3, 0x506920548e1a451, 0x693c549c1a4b1d2, 0x7434b43a5245288, 0x74be1a5f052f069, 0xd63a63453182980, 0xa6e1537029b814, 0x7a0d3c0a9c114e0, 0x353f069f434f62a, 0x2a2c750a6a7f]) 17 (i - 1143)) else (unpack (packDigits [0xd154e06a41951c2, 0xd5012a7c353e0a9, 0x306a98154a1aa40, 0x6ab475581aa72d5, 0xec75668ab115580, 0x55865ac20d5f12a, 0xbe1add15654eb20, 0x2ae515710eb8055, 0xf215759eba455ce, 0x457e16bdcb5e83a, 0x8a0ec3116123b01, 0x5]) 17 (i - 1181))))))) (fun i : Nat => if Nat.blt i 1419 then (if Nat.blt i 709 then (if Nat.blt i 354 then (if Nat.blt i 177 then (if Nat.blt i 88 then (if Nat.blt i 44 then (unpack (packDigits [0x1d91be1b9000179, 0x7ac1f954e1e92f0, 0x42038036002012, 0xd831c0c2314092, 0x34115633713031d, 0x17c34316c342160, 0x940198936180636, 0x1b6c381ae9421a0, 0x401bcf441bac43, 0x1631d012042004, 0x63602034101c336, 0x2a940028936022, 0xf44034c38032942, 0x802a006011036, 0x92c00e62a00a32a, 0xc31c00c31c010, 0x340006040014634, 0x1a940018]) 24 i) else (unpack (packDigits [0x31c01e640008040, 0x2462800a040018, 0x4000c034026640, 0x2c03602462800e, 0x62a01e32a01a31d, 0x30c3802e92c026, 0x940010040014034, 0x3e01003a00802e, 0x35068029060011, 0x7004206e04101c, 0x64007c636076336, 0x8a94208664207e, 0xf4408ec4208cc38, 0x4000803c334090, 0x33404832a04401d, 0x5863605433604a, 0xc3805c93605a92c, 0x4203405e]) 24 (i - 44))) else (if Nat.blt i 132 then (unpack (packDigits [0x11042008046334, 0x4e32a04c02b046, 0x32805292c050620, 0x50334056328056, 0x334066640062028, 0x6201006401c064, 0x1006c64006a040, 0x803406a028064, 0x328074934072634, 0x4801007a340078, 0x1003c008078328, 0x6c01d06601104a, 0x63607a32a01e029, 0x84c3808292c080, 0x31c05001004e010, 0x88634054010052, 0x34058010056010, 0x88634072]) 24 (i - 88)) else (unpack (packDigits [0x1008264005a010, 0x5e01c07403405c, 0x11096010094008, 0xb20350a60340a2, 0x62a0b832a0b4042, 0xc092c0be6420bc, 0x2909800808e941, 0x9e33609c31e09a, 0x3405c6350a0620, 0xac31e0a801e0a4, 0x6290b06200ae32a, 0xaa0100aa010074, 0x340b63340a4010, 0xaa0280ba31c0a8, 0x31c0ac03409c010, 0xae02809e0100ba, 0x340a00100b6034, 0x9403603a02a0b0]) 24 (i - 132)))) else (if Nat.blt i 265 then (if Nat.blt i 221 then (unpack (packDigits [0x6340ca62a0c432a, 0xd492c0d26360cc, 0x3340c631c0d6c38, 0x3c01e0c631c0c8, 0xc380ce6200c831e, 0x3e02a0ce6340d0, 0x3150da314096036, 0xfa3370ee32b0ea, 0x6361046340fe62a, 0x12c93712892c120, 0x3604001e12ec38, 0xde3340dc31e098, 0xc380e66200e4336, 0xe03140420120e8, 0x6400e03340e292c, 0xf06280440280ec, 0x33604601c0f2640, 0xf86360f4]) 24 (i - 177)) else (unpack (packDigits [0x340f63280f6328, 0x9c0360fc63409a, 0x9360f031d0dc314, 0x4a01e102c38100, 0x31f0ec3150de314, 0x11232b1063270f2, 0x92c11a62b116620, 0x10801011e92d11c, 0x32811063410c328, 0x10a01010e32810a, 0x31e04c01e10e31c, 0x1146291103240f4, 0x92c0e03140f631c, 0xf831d04e01c118, 0x62005202a114329, 0x5401e11892c0e2, 0x6200fc3290e4314, 0x124629122]) 24 (i - 221))) else (if Nat.blt i 309 then (unpack (packDigits [0x1c126c38100635, 0xe63140a0036056, 0xc38122636116634, 0x5c04005802812a, 0x36100640124634, 0x1029360e862005e, 0x4206003612ac38, 0x1383421323360a2, 0x93614063613c620, 0x150942148940146, 0x28154f44152c38, 0x136640134628062, 0x6340a403406401c, 0x14262813e64013a, 0x628134328144640, 0x13632a06602a142, 0x62a13e62014a336, 0x14c92c144]) 24 (i - 265)) else (unpack (packDigits [0x94013a33414ec38, 0x1c04006803414c, 0x64015834c13231c, 0x15e94c15c934140, 0x62800803406a028, 0x15a34013431c15a, 0x3406c028142628, 0x14463413631c01e, 0x4206e036004010, 0x164636158336162, 0x1016ac38168936, 0xc01016662800a, 0x62815a32800e010, 0x7002a010010166, 0x32a16e0420a6034, 0x17892c17662a170, 0x31c0a803417a935, 0xaa028174634172]) 24 (i - 309))))) else (if Nat.blt i 531 then (if Nat.blt i 442 then (if Nat.blt i 398 then (unpack (packDigits [0x3417231c0ac034, 0x740340720280b0, 0x40012010174328, 0x17e94013831c0b2, 0x1213a31c014010, 0xc43140b8042022, 0x342164341140335, 0x188636182628170, 0x94219064218a640, 0x24012196f44194, 0x31d0c63140ba036, 0x172336166335142, 0x12186c38184936, 0x1443290c8314026, 0x63418ec3818c636, 0x174334184640192, 0x934184640192634, 0x28012186]) 24 (i - 354)) else (unpack (packDigits [0x31c0ca3140bc042, 0x15c32914631d0fe, 0x628176342168341, 0x19cc4219a636182, 0x62810031c19ef44, 0x186934102328184, 0x31407e02a02a012, 0x14831d10431c0cc, 0x62a1a233715e32b, 0x1a89371a492c18a, 0x101acc391aac38, 0x2e01214a31c02c, 0x31d11631c0ce314, 0x1186281a6c3814c, 0x62811a31c080028, 0x8403603001e18c, 0x62911c6280d0620, 0x18e93614e]) 24 (i - 398))) else (if Nat.blt i 486 then (unpack (packDigits [0x1211e6281a6c38, 0xd231408602a032, 0x33515031d12031c, 0x1b092c19062a17e, 0xf4419c9411b2935, 0x8802812231c1b4, 0x62819262812431c, 0xc0042034012126, 0x31d12831c0d4314, 0x17834216a341152, 0xf441b09421a4940, 0x8a03412a3281b8, 0x34012c31c08e04c, 0x1b294019463417a, 0x4203601219c94c, 0x12e3280d6314090, 0xc42196942154329, 0x1b8f4419e]) 24 (i - 442)) else (unpack (packDigits [0x421fa0361c0012, 0x282329274314246, 0x3422a434129c337, 0x2c46362c03432b0, 0xc382e09362d2642, 0x2eef442ecc432e8, 0x421d60401c2028, 0x1ec3411e83361e4, 0x9361f26421ee636, 0x1f8f441f6c381f4, 0x32a1c80351c402a, 0x1ce6201cc3361ca, 0xc381d292c1d0635, 0x1c601c1c601c1d4, 0x62a1dc32a1d802a, 0x1da01c1e292c1e0, 0x31c1de31c1da01c, 0x1c401c1e63341de]) 24 (i - 486)))) else (if Nat.blt i 620 then (if Nat.blt i 575 then (unpack (packDigits [0x101ea3281d8040, 0x1c80281da0341c6, 0x3281dc0401ca01c, 0x1de0341f06281ea, 0x401e60341cc01c, 0x1d20281f06281e0, 0x81d40341e2040, 0x20a02920201d1fc, 0x4220e0411e8035, 0x22a342220328214, 0xc3823e942234628, 0x244f44242c42240, 0x2820031c1fe01c, 0x2063281c4034204, 0x1c1c601c208628, 0x20863420c040204, 0x3281d803420c028, 0x212628210]) 24 (i - 531)) else (unpack (packDigits [0x31c21601c1da01c, 0x21e93421c634218, 0x821a31c21a328, 0x1ea01d2060111fe, 0x32a216036210035, 0x226936224620222, 0x63422c31c228c38, 0x232934226640230, 0x822e31c22e328, 0x212035208029200, 0x33623632a218036, 0x23a63623862022c, 0x32821a02823cc38, 0x23033421c03422e, 0x634224334226340, 0x23233421e034238, 0x93422863423a628, 0x24c01d24800823c]) 24 (i - 575))) else (if Nat.blt i 664 then (unpack (packDigits [0x4225c035252034, 0x26633426232a25e, 0x94127292c27062a, 0x24e03424a028242, 0x31e25401e250334, 0x21e62925a620258, 0x328256010256010, 0x26002824e01c21a, 0x2826431c254034, 0x25001124a008256, 0x31e26803626002a, 0x23262926c62026a, 0x3422e32826ec38, 0x26a33426431c258, 0x33425a03423a640, 0x2480361fc02a26c, 0x62a27a33627632a, 0x27e92c27c]) 24 (i - 620)) else (unpack (packDigits [0x31c1fe01c280c38, 0x20001c24a028278, 0x361c201027831c, 0x28433624c042202, 0x64228c636288342, 0x29493629292c290, 0xf44298c38296941, 0x1c403420402829a, 0x341c601c286328, 0x1ca01028a33424e, 0x628286328206028, 0x2500341cc01028e, 0x281ce01028a334, 0x1d001028e628208, 0x341d40101d2010, 0x2843281e804020a, 0x9402a263429e34c, 0x1d803420c028294]) 24 (i - 664)))))) else (if Nat.blt i 1064 then (if Nat.blt i 886 then (if Nat.blt i 797 then (if Nat.blt i 753 then (unpack (packDigits [0x281da01c2a0328, 0x2a034028631c1ea, 0x361d601028e628, 0x29e3362a604220e, 0xc382ac9362a8636, 0x2100281dc0102ae, 0x102aa6282a0328, 0x2120281e00101de, 0x2a1e20102aa628, 0x2b2042252034214, 0x92c2b862a2b432a, 0x21601c2be9352bc, 0x282b631c254034, 0x25803421801c256, 0x282ba6342b631c, 0x21c02825a03421a, 0x102ba62821e034, 0x25c0401e4]) 24 (i - 709)) else (unpack (packDigits [0x102c2640288328, 0x1ee01228a31c1e6, 0x314262042220028, 0x2a232928c31d276, 0x6282b43422a8341, 0x2cec422cc6362c6, 0x361f00122d0f44, 0x28e329278314264, 0x6362b63362aa335, 0x22201c2cac382c8, 0x342c8628226028, 0x1f20122ca934228, 0x31426603422a02a, 0x2c233529031d27a, 0x92c2d662a2d4342, 0x2ce9412dc9352da, 0x1c2680282def44, 0x26a03422c]) 24 (i - 753))) else (if Nat.blt i 841 then (unpack (packDigits [0x342c86402d8634, 0x23002826c03422e, 0x402d8628232040, 0x2340281f401226e, 0x33527c314270042, 0x2b83422ac341294, 0x6422e26362c6628, 0x2e6f442e49422d6, 0x33423a04023601c, 0x2c86402d86342ba, 0x122ca93423c034, 0x27e3142720421f6, 0x3422ae341298329, 0x2eaf442da6422bc, 0x34024204c23e034, 0x2ce64c2dc6402be, 0x421f80122e4934, 0x280314244]) 24 (i - 797)) else (unpack (packDigits [0xc422d094229a335, 0x2f20122eaf442e6, 0x3636a03432c02a, 0x47831443c042404, 0x3374b632b48e329, 0x4d63424c23414ba, 0x63650462a500343, 0x52c93552492c518, 0x94353a937534936, 0x544c42540c3853c, 0x4054cf4454ac43, 0x31032a30c0422f4, 0x62a316341312336, 0x32092c31c636318, 0xc38324936322935, 0x32af44328c42326, 0x31e2f802a2f601e, 0x30462030032a2fc]) 24 (i - 841)))) else (if Nat.blt i 975 then (if Nat.blt i 930 then (unpack (packDigits [0x92c30862a306629, 0x2fe3282fa01c30a, 0x31c30231c2fa01c, 0x30e93430231c2fe, 0x3282f80402f6040, 0x2fc0402fa034314, 0x402fe03431a634, 0x31e628314328300, 0x40304040302034, 0x30804031a628306, 0x3430a04031e628, 0x33201d32e00830e, 0x42336041310029, 0x34a33634632a33a, 0x92c352642350636, 0x35e935358934356, 0xc38362942360936, 0x366c42364]) 24 (i - 886)) else (unpack (packDigits [0x40330628368f44, 0x2f602833401c334, 0x62833c334338934, 0x34493434263433e, 0x628340628340628, 0x34c328348634340, 0x3434c32834e628, 0x33000835493433c, 0x93633e036338035, 0x34002835cc3835a, 0x3434e328348328, 0x34403435a940342, 0xc4035a940354634, 0x37a01d36c00835c, 0x3539802b39401f, 0x3c80373aa0363a0, 0x6203d632a3cc31e, 0x3ea62b3586293e0]) 24 (i - 930))) else (if Nat.blt i 1019 then (unpack (packDigits [0x92d3ee92c3ec637, 0x4009373f69363f4, 0x1e36e012402c38, 0x33031d372314370, 0x92c37662a374620, 0x38003437c02a378, 0x62038a32a388036, 0x39093638e92c38c, 0x1e37e01c392c38, 0x386620384314382, 0x3438203437e01c, 0x396040386034384, 0x32839a04037c01c, 0x37e01039c01c39e, 0x1e38001c39c034, 0x3a231e39a02a396, 0x6293a66203a432a, 0x3a892c338]) 24 (i - 975)) else (unpack (packDigits [0x1c39c01c382010, 0x3b201e3ac012386, 0x32933e31d3b4314, 0x3be6283bc6203ba, 0x6283ae0283c6629, 0x3b83183b63283b0, 0x123406283ae010, 0x3c031a3b63143b0, 0x1c3c262034031d, 0x3ca93438801c3c4, 0x363a203536e008, 0x3d092c3ce3363ac, 0x283d4c383d2936, 0x3700083b00283ae, 0x3539e01d38a011, 0x3d83143b20363a4, 0xc383dc6203da31d, 0x3a60353720083de]) 24 (i - 1019))))) else (if Nat.blt i 1241 then (if Nat.blt i 1152 then (if Nat.blt i 1108 then (unpack (packDigits [0x6203d831e3b4036, 0x3e8c383e46363e2, 0x283e66303b6028, 0x3ba0343da3283b8, 0x835a9403ce31c, 0x3a803538e01d374, 0x6203d031e3bc036, 0x3f2c383f09363e2, 0x1d3760083dc334, 0x3ca0293be028390, 0x6323e46203d231e, 0x3fcc3835a6353f8, 0x283c00283fa01c, 0x3c40283c23343fe, 0x293780083c6034, 0x3de6363d462a392, 0xc3835c9353e892c, 0x4060083f2]) 24 (i - 1064)) else (unpack (packDigits [0x3541402940a01d, 0x41c042418041312, 0x33642832842431e, 0x43262943062042e, 0xc38434942360635, 0x43af44438c42436, 0x4040c02840801c, 0x41001c41232840e, 0x4040c01c410034, 0x41602840e01c416, 0x1041a3282f8034, 0x41e01c2fa01c410, 0x328422934420634, 0x412011408008426, 0x3641a03531401d, 0x34e31d22231441e, 0x31c42cc3842a620, 0x42631c222]) 24 (i - 1108))) else (if Nat.blt i 1196 then (unpack (packDigits [0x3442a334420034, 0x43e00842c634422, 0x3544403444001d, 0x46031e45e04245c, 0x62946862046432a, 0x47063e46e62a46c, 0x94047492c362641, 0x4769424389413f6, 0x940442034376634, 0x44a01e446012390, 0x31e45231d44e314, 0x342329456326454, 0x6293be628458620, 0x44801c45a62a422, 0x32844c0103b0628, 0x3b831c4506243b6, 0x10340628448010, 0x3c062844c]) 24 (i - 1152)) else (unpack (packDigits [0x93444201c3c0318, 0x4623284460343ca, 0x344480283d2940, 0x44c02846631c44a, 0x93c3e464044e034, 0x3e662845003446a, 0x94046231c452034, 0x46631c45403435a, 0x94045603447201c, 0x4580343fa6343f8, 0x1e3f863045a028, 0x40602a36c02832e, 0x32a47a31e43e036, 0x48462948262047e, 0x93648892c48662a, 0x36e02848cc3848a, 0x31c40801c47c328, 0x33002837201c480]) 24 (i - 1196)))) else (if Nat.blt i 1330 then (if Nat.blt i 1285 then (unpack (packDigits [0x4048031c47c31c, 0x49002a378034376, 0x4240a03637a034, 0x498340494336440, 0x92c4a86364a6342, 0x4b0c384ae9364ac, 0x404b4f444b2c42, 0x49632840c028492, 0x2a38002849201e, 0x49c32a49a03640e, 0x92c4a262a4a0620, 0x49e31c41001c4a4, 0x2849e31c38401c, 0x412028442034388, 0x62849c340496328, 0x38c02849e3344aa, 0x6284a23404a0340, 0x4a43404aa]) 24 (i - 1241)) else (unpack (packDigits [0x28392040390040, 0x394040310034332, 0x2833401c4b834c, 0x4140343960342f6, 0x34c494328312040, 0x4ae9404c06344bc, 0x3282f8034416028, 0x2fa01c4a26344be, 0x31c31402849e31c, 0x4aa6284be340496, 0x3433602a2f4010, 0x4c40424180363a0, 0x3364b832a498328, 0x4ca6364c662a4bc, 0x9364d09354ce92c, 0x49a01c4d4c384d2, 0x6343a20342fc010, 0x3000102fe0104c8]) 24 (i - 1285))) else (if Nat.blt i 1374 then (unpack (packDigits [0x32849c31c41a028, 0x3020104cc6284be, 0x2830401049e328, 0x3380343060103a6, 0x3343080104c8628, 0x30a0104cc6284a2, 0x2833a01e4a4328, 0x44403441c02a3aa, 0x32a4dc31e4d8042, 0x4ee6294ea6204e6, 0x92c4f46354f262a, 0x4fe9354f89344f6, 0x343ac0284da628, 0x4e23344de328446, 0x6284480284e4934, 0x4e06283ae01c4e0, 0x1c4e03283b0028, 0x44a03441e]) 24 (i - 1330)) else (unpack (packDigits [0x1c44c0284e831c, 0x4ec63444e0343b4, 0x3433e0283b6028, 0x4f09344de31c452, 0x344e031c340028, 0x33c01c4e831c454, 0x31c3420343ba028, 0x4580344f09344e2, 0x2a3be02834401e, 0x4e431e4da0364fa, 0x92c4f06294ec620, 0x4220344200284fc, 0x403c803430c010, 0x502c404a632845c, 0x123ca03430e010, 0x4240363cc034318, 0x34147a314460042, 0x5066344dc3424c6]) 24 (i - 1374))))))) else (if Nat.blt i 2129 then (if Nat.blt i 1774 then (if Nat.blt i 1596 then (if Nat.blt i 1507 then (if Nat.blt i 1463 then (unpack (packDigits [0xc3851064250e636, 0x516f44514c42188, 0x3650802a31a012, 0x4c833547c314462, 0xc3850a9364de336, 0x4260284e032850c, 0x9344e23343ce028, 0x3d204050a940512, 0x6405126344e4334, 0x50c9403d404050a, 0x2834a01e31c012, 0x47e314464042428, 0x3414c03294a831d, 0x2cc6204e63424ca, 0xf4452062951a628, 0x51c02a31e012522, 0x329480314466036, 0x4cc3354aa]) 24 (i - 1419)) else (unpack (packDigits [0x1c51ec384e8336, 0x42c03434e03434c, 0x2832001251e934, 0x46804243002a3e0, 0x3424ce341482314, 0x52692c2cc62a4ea, 0x4052af44528942, 0x3e80344ec3343e4, 0x36358034322012, 0x48431446c04252e, 0x6284ee3424d0341, 0x532f44530c42506, 0x33435a04050831c, 0x35c04050a6284f0, 0x3632401250c934, 0x48631446e042536, 0x3424d23414ae335, 0x51a6284f2]) 24 (i - 1463))) else (if Nat.blt i 1551 then (unpack (packDigits [0x93451c31c538f44, 0x43203435002851e, 0x63450e628360040, 0x3ec034352028520, 0x6284f434036204c, 0x530c4c53ec40510, 0x12512628354028, 0x47404236402a326, 0x3414b0329488314, 0x18862a4f63424d4, 0x12542f4452692c, 0x3f604036602a328, 0x32948a314546042, 0x5023354f83344b2, 0x93552892c51462a, 0x548f4453094153e, 0x344fc6404fa028, 0x43804c434]) 24 (i - 1507)) else (unpack (packDigits [0x3632a0124fe340, 0x43a042402040368, 0x9364b433548c314, 0x52ac38522942516, 0xf44538c42532c41, 0x5bc02a550012542, 0x4266c0365f6034, 0x6ec32b6d63146a8, 0x34171c337700335, 0x75e343734342720, 0x92c76e63676262a, 0x78e936788935782, 0x943798942796937, 0x7a8c437a4c387a2, 0x425520407aaf44, 0x58c32a58432557e, 0x3365a0335590334, 0x5a662a5a43415a2]) 24 (i - 1551)))) else (if Nat.blt i 1685 then (if Nat.blt i 1640 then (unpack (packDigits [0x9355ae92c5aa636, 0x5b69425b49365b2, 0x195baf445b8c38, 0x55c02855801e554, 0x31e56a02a568029, 0x57462057032a56c, 0x92c57a62a578629, 0x55a62855632857c, 0x31a56031455e012, 0x56462055a31d556, 0x1856631c562318, 0x56e32855e028556, 0x2456001c57231c, 0x55a02856201c576, 0x2857231c56e31c, 0x586040582634580, 0x32858a634554340, 0x588034588]) 24 (i - 1596)) else (unpack (packDigits [0x934558040556334, 0x55c03455a03458e, 0x62059231e580036, 0x58e62958a626594, 0xc3859a92c598636, 0x56003455e03459e, 0x34562028596624, 0x56602859c628564, 0x4058a324568040, 0x59233456c04056a, 0x4056e0345a8634, 0x5720345ac628570, 0x330594328574040, 0x5763345960285b0, 0x62858e334578040, 0x5ac62857a0405a8, 0x40598328582034, 0x5be00859e34057c]) 24 (i - 1640))) else (if Nat.blt i 1729 then (unpack (packDigits [0x3558c0295c201d, 0x5d00425cc0415c8, 0x6365dc3365d832a, 0x5e692c5e46425e2, 0x9365ec9355e8934, 0x5f2c385f09425ee, 0x345c06285f4f44, 0x5c401c5c60405c4, 0x62858e9345ca040, 0x5580285c601c55a, 0x285ce9345ca034, 0x5d46285d233455a, 0x3285da6345d6634, 0x5de3285e06285de, 0x295c00085d2034, 0x5d40365ce03558e, 0x3285da3285eac38, 0x5d60345e0]) 24 (i - 1685)) else (unpack (packDigits [0x1f5f80085eac40, 0x60e02b590029606, 0x3761c036612035, 0x63e32a63831e634, 0x62b5e862964e620, 0x65e637656636654, 0x93766692d66092c, 0x5fa01266ac38668, 0x31d5fe3145fc01e, 0x60262060032a5c0, 0x31c60804060492c, 0x60a01058e93460c, 0x4060a03455a628, 0x55c02860801e610, 0x32a61431e61002a, 0x5ce629618620616, 0x2860a01061a92c, 0x61e01256001c55e]) 24 (i - 1729))))) else (if Nat.blt i 1951 then (if Nat.blt i 1862 then (if Nat.blt i 1818 then (unpack (packDigits [0x31d62631462001e, 0x62e3296283285d4, 0x28632629630620, 0x622012624328622, 0x32862c62062a314, 0x58002862401c62a, 0x115fa008636634, 0x61403559202960c, 0xc3863a92c61e036, 0x6160355fc00863c, 0x31d640314620036, 0x648620644336642, 0x2864cc3864a636, 0x624028646328622, 0x1d5fe008646328, 0x626036618035594, 0xc3865062064031e, 0x642328652]) 24 (i - 1774)) else (unpack (packDigits [0x2859801d600008, 0x64431e636029628, 0xc3865a629658620, 0x64631c62a02865c, 0x862e03462c334, 0x61a035662029602, 0x62063a31e630036, 0x664c38658636650, 0x328632034648334, 0x60400865a63464a, 0x63663c62a59e035, 0x5ea93565292c64c, 0x2966e008664c38, 0x6760415a2035672, 0x32868831e67a042, 0x69862069633668c, 0x6425ee63569a629, 0x6a094269c]) 24 (i - 1818))) else (if Nat.blt i 1906 then (unpack (packDigits [0xf446a4c426a2c38, 0x67404067001c6a6, 0x32856a034674028, 0x68233467c01c678, 0x28686934684634, 0x67e01068032867e, 0x868a32868001c, 0x67c036678035670, 0x3365e031d236314, 0x69263669062068e, 0x2867e028694c38, 0x68a31c23631c680, 0x63468e31c682034, 0x69e63468403469e, 0x328686034690334, 0x6aa008694634692, 0x356b00346ac029, 0x6c40426c2]) 24 (i - 1862)) else (unpack (packDigits [0x6206ca32a6c631e, 0x6d262a6d06296ce, 0x9416d492c5f0641, 0x6b20126ae0346a4, 0x31d6ba3146b601e, 0x5d63296be31e6bc, 0x1c6866296c0620, 0x6803286b80106b4, 0x286b80106b4010, 0x6c83286b20346ae, 0x31c6b60346b4028, 0x6b80286926406cc, 0x31c6bc0346ba034, 0x6cc31c6be0346c8, 0x285be01e6c0034, 0x6aa03666e02a5f8, 0x6206dc32a6d831e, 0x6e462a6e26296e0]) 24 (i - 1906)))) else (if Nat.blt i 2040 then (if Nat.blt i 1995 then (unpack (packDigits [0xc386e892c6e6636, 0x6da3285fa0286ea, 0x1c6de31c67001c, 0x6da31c5c00285fe, 0x3460001c6de31c, 0x58c0345c2028604, 0x34c6ee340606040, 0x6fec406fa6286f2, 0x1c6f031c5c401c, 0x6080345580285c6, 0x286f89346f431c, 0x55a0286f632860a, 0x33460c0346f631c, 0x6fc6346f43406f0, 0x34058e0346f6334, 0x5c802a6fc6286f8, 0x42702036590034, 0x6ee32a6ac]) 24 (i - 1951)) else (unpack (packDigits [0x62a710342706340, 0x6fe93571492c712, 0xf44718c38716942, 0x5ca01e70404071a, 0x3670402a55c028, 0x70c62070a31e708, 0x2870e92c6f8629, 0x56001c6f632855e, 0x346ae034580028, 0x70a3406f031c592, 0x3405940286fc634, 0x70e34059802870c, 0x4067203459e040, 0x67402871e34c5a2, 0x2a55201056a034, 0x6760366120345cc, 0x3346f232a722042, 0x72462a71e336706]) 24 (i - 1995))) else (if Nat.blt i 2084 then (unpack (packDigits [0x93572c92c728636, 0x732c3873093672e, 0x3456c010708028, 0x70a3346f431c614, 0x32856e010726634, 0x6780285700106f6, 0x1057201072a628, 0x70c328618028574, 0x3345ce034578010, 0x57a0107266286f8, 0x1e57c01072a628, 0x67a02a61c0285d0, 0x31e7360426b0034, 0x74862073e32a73a, 0x63474c62a74a629, 0x75a92c758635750, 0x2873832875c935, 0x6b203461e]) 24 (i - 2040)) else (unpack (packDigits [0x1c6b402873c328, 0x74031c6b603467c, 0x28746634744334, 0x67e0107426286b8, 0x328680028742328, 0x6ba03462601c742, 0x31c6bc0345d4028, 0x74031c6be03473c, 0x1c74231c74e934, 0x75202a68201e628, 0x62074431e738036, 0x75692c74e629754, 0x285d201c62c028, 0x6c00345d603462e, 0x34684028754634, 0x74e634746328686, 0x4063403457e010, 0x7609407103346c2]) 24 (i - 2084)))))) else (if Nat.blt i 2484 then (if Nat.blt i 2306 then (if Nat.blt i 2217 then (if Nat.blt i 2173 then (unpack (packDigits [0x12636028582010, 0x6880366380345a6, 0x31d6d83146c6042, 0x7243417123356fa, 0x63676463473a342, 0x76cf4419ac3876a, 0x3676602a5a8012, 0x6fc3296da3146c8, 0xc3873c336726335, 0x63c04068a028768, 0x1e5aa012768940, 0x6ca04268c0285dc, 0x3427283416dc314, 0x7706282e262073e, 0x94277a642778629, 0x5ac012780f4477e, 0x3146cc03677202a, 0x72a3356de]) 24 (i - 2129)) else (unpack (packDigits [0xc38774936740336, 0x5de01c742328776, 0x33468e01c5e0034, 0x77464077c634744, 0x634746334692040, 0x69403477464077c, 0x285ae012776934, 0x6ce04269802a64e, 0x3417143296e0314, 0x2e262a74834272c, 0x34786f4478492c, 0x5e80345b2012652, 0x3146d004278a036, 0x72e3416fe3356e2, 0xf4476462874a342, 0x5ea04076631c78c, 0x365b4012768934, 0x6d2042790]) 24 (i - 2173))) else (if Nat.blt i 2261 then (unpack (packDigits [0x3427303416e4314, 0x792c4277062874c, 0x33477231c794f44, 0x77693477462874e, 0x4069a0345e2028, 0x77863476a6285ee, 0x2a6560285b6012, 0x6e631479a04269c, 0x335750334716329, 0x79c92c77a62a760, 0xf4479294179e935, 0x7543347520287a0, 0x3477c62869e028, 0x5e402875664065c, 0x3405f004c65e034, 0x5f202a5b8012758, 0x3416e83146d4042, 0x75a342732]) 24 (i - 2217)) else (unpack (packDigits [0x94278492c19a62a, 0x6a00347a6f4479c, 0x63475c3406a404c, 0x79294c79e94077e, 0x405f40365ba012, 0x6ea3146a604266a, 0x94276c93671a341, 0x78cc41786c38780, 0x127a6f44794c42, 0x8600367c60347ae, 0x4e89e04286a040, 0x8bc31c8b83148ae, 0x33590a3298f831d, 0x93234d92634191a, 0x63693a34f93434e, 0x95864e94e642944, 0x94c96094295c936, 0x978c3897494e964]) 24 (i - 2261)))) else (if Nat.blt i 2395 then (if Nat.blt i 2350 then (unpack (packDigits [0xc4e97cc4297ac41, 0x982f4e980f4497e, 0x4c7b0028985250, 0x7c23407be3347b8, 0x6407b20287c494c, 0x7b401c7b43347b6, 0x6407bc0347ba028, 0x7b201c7b43347b6, 0x347c06407ba040, 0x7b60407bc0407b4, 0x107c80087c0328, 0x81201d8000117cc, 0x418160357be029, 0x82a043824042822, 0x63683a342830336, 0x85064284264083e, 0x94285693685492c, 0x85ac38858]) 24 (i - 2306)) else (unpack (packDigits [0x33485ef4485cc42, 0x7d20297ce0087ca, 0x32a7da0377d6036, 0x7f03367e23347de, 0x6367f662a7f4620, 0x7fc9367fa92c7f8, 0x3347d00347fec38, 0x7dc3347d83287d4, 0x1d7d00087e031c, 0x7e63147e402b7d4, 0x62a7ea6207e831e, 0x7dc0297ee92c7ec, 0x31c7e63347f2628, 0x7d80287e83347e0, 0x347f23287ea334, 0x80a640806042802, 0x334810c4280e642, 0x804028808334804]) 24 (i - 2350))) else (if Nat.blt i 2439 then (unpack (packDigits [0x2880803480c036, 0x7b401c8146407b2, 0x42818040802010, 0x81e64281c64081a, 0x28804010820c42, 0x8146408180347ba, 0x9348266347d6040, 0x8060107d8034828, 0xc4082c64081a034, 0x808010820c4c82e, 0x628834340832328, 0x83633483631c838, 0x2883c6347d6040, 0x8323287de0107d8, 0x87e0010840628, 0x80a0117e20107ca, 0x3581c0297c001d, 0x844037814]) 24 (i - 2395)) else (unpack (packDigits [0x62a84662083432a, 0x84c93684a92c848, 0x1080c01084ec38, 0x83631c7e80107e6, 0x31c7ec0107ea010, 0x80e0117f00107ee, 0x93482c03581e029, 0x7f40107f2010852, 0x3287f6010846640, 0x848640840628838, 0x3348260347f8010, 0x84a6407fa01083c, 0x348100117fc010, 0x82004182e035828, 0x107fe01c852634, 0x868c4086664c862, 0x8864010864340, 0x87001d86e01186c]) 24 (i - 2439))))) else (if Nat.blt i 2661 then (if Nat.blt i 2572 then (if Nat.blt i 2528 then (unpack (packDigits [0x417c2035874029, 0x88004387a042878, 0x34288633688232a, 0x89063688e62a88a, 0x93589492c892642, 0x898c38896942868, 0x2889cf4489ac42, 0x87604087201c872, 0x6347bc034876028, 0x88431c87e93487c, 0x31c88c634888328, 0x87c034888328884, 0x1087e03488c334, 0x8aa6348a63348a0, 0x3288569408ac64c, 0x7f66348a43408a2, 0x3407e83287e031c, 0x8386288a8]) 24 (i - 2484)) else (unpack (packDigits [0x6288a201083631c, 0x8a83288a4010840, 0x408b0010848634, 0x85894c8b63408b4, 0x6408b203489ac4c, 0x8b20407d83287f8, 0x4087e934826634, 0x7c802883c6348b2, 0x1c8ba64086c034, 0x86202a7cc0287ca, 0x3148b00428a0036, 0x8c63428c23358be, 0x6368ce62a8ca343, 0x8e66428d66408d2, 0x9368ec9358ea92c, 0x8f2c388f09428ee, 0x1c8f6f448f4c42, 0x8c03407ce]) 24 (i - 2528))) else (if Nat.blt i 2616 then (unpack (packDigits [0x6407d20287d0010, 0x7d601c7d401c8c4, 0x288c86348b2034, 0x8cc6407da0287d8, 0x1c8d06347dc01c, 0x8d46288a20287de, 0x1e7e201c7e0028, 0x8c03148a402a864, 0x6208d83378c4329, 0x8de62a8dc6298da, 0xc388e29368e092c, 0x7e80287e401c8e4, 0x287ec01c7ea01c, 0x8cc3357f001c7ee, 0x6407f201c8e8934, 0x8dc6408d06288da, 0x6408d46287f6034, 0x7f80408de]) 24 (i - 2572)) else (unpack (packDigits [0x6407fa0288c8334, 0x8e86347fc0288e0, 0x408000347fe034, 0x8fe34e8fa34086e, 0xf4e90694e90294c, 0x8fc640802028908, 0x64080602880401c, 0x80a02880801c900, 0x1c9043428fc334, 0x90034080e02880c, 0x347b0010810034, 0x90c334870040812, 0x94c91464e91034e, 0x7b2028918c4e916, 0x1c90e640872034, 0x9123409123407b4, 0x3288140287b6010, 0x8740407be03490e]) 24 (i - 2616)))) else (if Nat.blt i 2750 then (if Nat.blt i 2705 then (unpack (packDigits [0x34e91c34c90c328, 0x92294c92064e91e, 0x347ba028924c4e, 0x7c002890e640876, 0x4081603490e340, 0x92834c8fa31c7c2, 0x94e92c94c92a34e, 0x818028930f4e92e, 0x2881a0287bc034, 0x81e0288fc31c81c, 0x347b8010820034, 0x91c334878040822, 0x2891694c928340, 0x8b404087a034824, 0xc409369408c634c, 0x82603487c028938, 0x348280288c8340, 0x82a03487e]) 24 (i - 2661)) else (unpack (packDigits [0x3288fe31c880040, 0x92a34091e334910, 0xc4c93e94c93c64c, 0x942f4c924c58940, 0x2891231c930f58, 0x82e03490031c82c, 0x64c946628882040, 0x88403494c940948, 0x2894a64094a634, 0x9506348a6034830, 0x1c95693495264c, 0x8a802883401c832, 0x34836028954628, 0x83a028954640838, 0x31d8b604088a034, 0x93c341920329914, 0x2895a9408c634c, 0x8c833483c04088c]) 24 (i - 2705))) else (if Nat.blt i 2794 then (unpack (packDigits [0x6288ce31c88e040, 0x8d031c95e940946, 0x31c8aa03483e028, 0x9629349506348d2, 0x128d431c840034, 0x86602a8420287c4, 0x31c8ba3148ac036, 0x92232990231d8d6, 0x34391634192c335, 0x95263694862a966, 0x93696a93596892c, 0x970c4296ec3896c, 0x31c844028972f44, 0x8dc31c8da31c904, 0x31c84803494a628, 0x84a0289546288de, 0x31c84c0288e031c, 0x84e0348e2]) 24 (i - 2750)) else (unpack (packDigits [0x348500288e4628, 0x90631d8e631c892, 0xc4093e34192e335, 0x8e831c852028976, 0x94c8ea31c894034, 0x8ec31c868040968, 0x94c95e93494c634, 0x8ee31c85604096a, 0x94c962934956634, 0x85804c89603496c, 0x3409183298f031c, 0x92434d940341936, 0x31c85a03495a640, 0x85c03496e94c8f2, 0x31d8f431c89a04c, 0x942341938340908, 0x4097694093034d, 0x8f632889c04c85e]) 24 (i - 2794)))))))) 5 13 6
def m16236015root := rootAt 16236015 10788068 m16236015stock 9 1219 m16236015bounds m16236015forest m16236015links
def m16236015node := nodeAt 16236015 10788068 m16236015stock 9 1219 m16236015bounds m16236015forest m16236015links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots_0 : treeBlock 0 256 m16236015root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots_256 : treeBlock 256 256 m16236015root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots : treeBlock 0 512 m16236015root = true := (@treeBlock_merge 0 256 256 m16236015root m16236015roots_0 m16236015roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_0 : treeBlock 0 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_9 : treeBlock 9 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_19 : treeBlock 19 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_28 : treeBlock 28 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_38 : treeBlock 38 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_47 : treeBlock 47 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_57 : treeBlock 57 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_66 : treeBlock 66 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_76 : treeBlock 76 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_85 : treeBlock 85 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_95 : treeBlock 95 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_104 : treeBlock 104 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_114 : treeBlock 114 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_123 : treeBlock 123 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_133 : treeBlock 133 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_142 : treeBlock 142 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_152 : treeBlock 152 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_161 : treeBlock 161 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_171 : treeBlock 171 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_180 : treeBlock 180 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_190 : treeBlock 190 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_199 : treeBlock 199 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_209 : treeBlock 209 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_218 : treeBlock 218 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_228 : treeBlock 228 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_237 : treeBlock 237 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_247 : treeBlock 247 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_256 : treeBlock 256 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_266 : treeBlock 266 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_275 : treeBlock 275 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_285 : treeBlock 285 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_294 : treeBlock 294 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_304 : treeBlock 304 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_313 : treeBlock 313 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_323 : treeBlock 323 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_332 : treeBlock 332 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_342 : treeBlock 342 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_351 : treeBlock 351 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_361 : treeBlock 361 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_370 : treeBlock 370 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_380 : treeBlock 380 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_389 : treeBlock 389 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_399 : treeBlock 399 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_408 : treeBlock 408 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_418 : treeBlock 418 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_427 : treeBlock 427 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_437 : treeBlock 437 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_446 : treeBlock 446 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_456 : treeBlock 456 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_465 : treeBlock 465 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_475 : treeBlock 475 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_484 : treeBlock 484 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_494 : treeBlock 494 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_503 : treeBlock 503 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_513 : treeBlock 513 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_522 : treeBlock 522 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_532 : treeBlock 532 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_541 : treeBlock 541 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_551 : treeBlock 551 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_560 : treeBlock 560 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_570 : treeBlock 570 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_579 : treeBlock 579 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_589 : treeBlock 589 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_599 : treeBlock 599 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_609 : treeBlock 609 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_618 : treeBlock 618 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_628 : treeBlock 628 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_637 : treeBlock 637 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_647 : treeBlock 647 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_656 : treeBlock 656 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_666 : treeBlock 666 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_675 : treeBlock 675 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_685 : treeBlock 685 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_694 : treeBlock 694 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_704 : treeBlock 704 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_713 : treeBlock 713 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_723 : treeBlock 723 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_732 : treeBlock 732 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_742 : treeBlock 742 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_751 : treeBlock 751 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_761 : treeBlock 761 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_770 : treeBlock 770 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_780 : treeBlock 780 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_789 : treeBlock 789 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_799 : treeBlock 799 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_808 : treeBlock 808 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_818 : treeBlock 818 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_827 : treeBlock 827 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_837 : treeBlock 837 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_846 : treeBlock 846 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_856 : treeBlock 856 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_865 : treeBlock 865 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_875 : treeBlock 875 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_884 : treeBlock 884 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_894 : treeBlock 894 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_904 : treeBlock 904 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_914 : treeBlock 914 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_923 : treeBlock 923 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_933 : treeBlock 933 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_942 : treeBlock 942 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_952 : treeBlock 952 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_961 : treeBlock 961 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_971 : treeBlock 971 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_980 : treeBlock 980 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_990 : treeBlock 990 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_999 : treeBlock 999 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1009 : treeBlock 1009 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1018 : treeBlock 1018 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1028 : treeBlock 1028 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1037 : treeBlock 1037 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1047 : treeBlock 1047 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1056 : treeBlock 1056 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1066 : treeBlock 1066 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1075 : treeBlock 1075 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1085 : treeBlock 1085 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1094 : treeBlock 1094 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1104 : treeBlock 1104 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1113 : treeBlock 1113 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1123 : treeBlock 1123 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1132 : treeBlock 1132 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1142 : treeBlock 1142 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1151 : treeBlock 1151 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1161 : treeBlock 1161 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1170 : treeBlock 1170 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1180 : treeBlock 1180 9 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1189 : treeBlock 1189 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1199 : treeBlock 1199 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_1209 : treeBlock 1209 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes : treeBlock 0 1219 m16236015node = true := (@treeBlock_merge 0 609 610 m16236015node (@treeBlock_merge 0 304 305 m16236015node (@treeBlock_merge 0 152 152 m16236015node (@treeBlock_merge 0 76 76 m16236015node (@treeBlock_merge 0 38 38 m16236015node (@treeBlock_merge 0 19 19 m16236015node (@treeBlock_merge 0 9 10 m16236015node m16236015nodes_0 m16236015nodes_9) (@treeBlock_merge 19 9 10 m16236015node m16236015nodes_19 m16236015nodes_28)) (@treeBlock_merge 38 19 19 m16236015node (@treeBlock_merge 38 9 10 m16236015node m16236015nodes_38 m16236015nodes_47) (@treeBlock_merge 57 9 10 m16236015node m16236015nodes_57 m16236015nodes_66))) (@treeBlock_merge 76 38 38 m16236015node (@treeBlock_merge 76 19 19 m16236015node (@treeBlock_merge 76 9 10 m16236015node m16236015nodes_76 m16236015nodes_85) (@treeBlock_merge 95 9 10 m16236015node m16236015nodes_95 m16236015nodes_104)) (@treeBlock_merge 114 19 19 m16236015node (@treeBlock_merge 114 9 10 m16236015node m16236015nodes_114 m16236015nodes_123) (@treeBlock_merge 133 9 10 m16236015node m16236015nodes_133 m16236015nodes_142)))) (@treeBlock_merge 152 76 76 m16236015node (@treeBlock_merge 152 38 38 m16236015node (@treeBlock_merge 152 19 19 m16236015node (@treeBlock_merge 152 9 10 m16236015node m16236015nodes_152 m16236015nodes_161) (@treeBlock_merge 171 9 10 m16236015node m16236015nodes_171 m16236015nodes_180)) (@treeBlock_merge 190 19 19 m16236015node (@treeBlock_merge 190 9 10 m16236015node m16236015nodes_190 m16236015nodes_199) (@treeBlock_merge 209 9 10 m16236015node m16236015nodes_209 m16236015nodes_218))) (@treeBlock_merge 228 38 38 m16236015node (@treeBlock_merge 228 19 19 m16236015node (@treeBlock_merge 228 9 10 m16236015node m16236015nodes_228 m16236015nodes_237) (@treeBlock_merge 247 9 10 m16236015node m16236015nodes_247 m16236015nodes_256)) (@treeBlock_merge 266 19 19 m16236015node (@treeBlock_merge 266 9 10 m16236015node m16236015nodes_266 m16236015nodes_275) (@treeBlock_merge 285 9 10 m16236015node m16236015nodes_285 m16236015nodes_294))))) (@treeBlock_merge 304 152 153 m16236015node (@treeBlock_merge 304 76 76 m16236015node (@treeBlock_merge 304 38 38 m16236015node (@treeBlock_merge 304 19 19 m16236015node (@treeBlock_merge 304 9 10 m16236015node m16236015nodes_304 m16236015nodes_313) (@treeBlock_merge 323 9 10 m16236015node m16236015nodes_323 m16236015nodes_332)) (@treeBlock_merge 342 19 19 m16236015node (@treeBlock_merge 342 9 10 m16236015node m16236015nodes_342 m16236015nodes_351) (@treeBlock_merge 361 9 10 m16236015node m16236015nodes_361 m16236015nodes_370))) (@treeBlock_merge 380 38 38 m16236015node (@treeBlock_merge 380 19 19 m16236015node (@treeBlock_merge 380 9 10 m16236015node m16236015nodes_380 m16236015nodes_389) (@treeBlock_merge 399 9 10 m16236015node m16236015nodes_399 m16236015nodes_408)) (@treeBlock_merge 418 19 19 m16236015node (@treeBlock_merge 418 9 10 m16236015node m16236015nodes_418 m16236015nodes_427) (@treeBlock_merge 437 9 10 m16236015node m16236015nodes_437 m16236015nodes_446)))) (@treeBlock_merge 456 76 77 m16236015node (@treeBlock_merge 456 38 38 m16236015node (@treeBlock_merge 456 19 19 m16236015node (@treeBlock_merge 456 9 10 m16236015node m16236015nodes_456 m16236015nodes_465) (@treeBlock_merge 475 9 10 m16236015node m16236015nodes_475 m16236015nodes_484)) (@treeBlock_merge 494 19 19 m16236015node (@treeBlock_merge 494 9 10 m16236015node m16236015nodes_494 m16236015nodes_503) (@treeBlock_merge 513 9 10 m16236015node m16236015nodes_513 m16236015nodes_522))) (@treeBlock_merge 532 38 39 m16236015node (@treeBlock_merge 532 19 19 m16236015node (@treeBlock_merge 532 9 10 m16236015node m16236015nodes_532 m16236015nodes_541) (@treeBlock_merge 551 9 10 m16236015node m16236015nodes_551 m16236015nodes_560)) (@treeBlock_merge 570 19 20 m16236015node (@treeBlock_merge 570 9 10 m16236015node m16236015nodes_570 m16236015nodes_579) (@treeBlock_merge 589 10 10 m16236015node m16236015nodes_589 m16236015nodes_599)))))) (@treeBlock_merge 609 305 305 m16236015node (@treeBlock_merge 609 152 153 m16236015node (@treeBlock_merge 609 76 76 m16236015node (@treeBlock_merge 609 38 38 m16236015node (@treeBlock_merge 609 19 19 m16236015node (@treeBlock_merge 609 9 10 m16236015node m16236015nodes_609 m16236015nodes_618) (@treeBlock_merge 628 9 10 m16236015node m16236015nodes_628 m16236015nodes_637)) (@treeBlock_merge 647 19 19 m16236015node (@treeBlock_merge 647 9 10 m16236015node m16236015nodes_647 m16236015nodes_656) (@treeBlock_merge 666 9 10 m16236015node m16236015nodes_666 m16236015nodes_675))) (@treeBlock_merge 685 38 38 m16236015node (@treeBlock_merge 685 19 19 m16236015node (@treeBlock_merge 685 9 10 m16236015node m16236015nodes_685 m16236015nodes_694) (@treeBlock_merge 704 9 10 m16236015node m16236015nodes_704 m16236015nodes_713)) (@treeBlock_merge 723 19 19 m16236015node (@treeBlock_merge 723 9 10 m16236015node m16236015nodes_723 m16236015nodes_732) (@treeBlock_merge 742 9 10 m16236015node m16236015nodes_742 m16236015nodes_751)))) (@treeBlock_merge 761 76 77 m16236015node (@treeBlock_merge 761 38 38 m16236015node (@treeBlock_merge 761 19 19 m16236015node (@treeBlock_merge 761 9 10 m16236015node m16236015nodes_761 m16236015nodes_770) (@treeBlock_merge 780 9 10 m16236015node m16236015nodes_780 m16236015nodes_789)) (@treeBlock_merge 799 19 19 m16236015node (@treeBlock_merge 799 9 10 m16236015node m16236015nodes_799 m16236015nodes_808) (@treeBlock_merge 818 9 10 m16236015node m16236015nodes_818 m16236015nodes_827))) (@treeBlock_merge 837 38 39 m16236015node (@treeBlock_merge 837 19 19 m16236015node (@treeBlock_merge 837 9 10 m16236015node m16236015nodes_837 m16236015nodes_846) (@treeBlock_merge 856 9 10 m16236015node m16236015nodes_856 m16236015nodes_865)) (@treeBlock_merge 875 19 20 m16236015node (@treeBlock_merge 875 9 10 m16236015node m16236015nodes_875 m16236015nodes_884) (@treeBlock_merge 894 10 10 m16236015node m16236015nodes_894 m16236015nodes_904))))) (@treeBlock_merge 914 152 153 m16236015node (@treeBlock_merge 914 76 76 m16236015node (@treeBlock_merge 914 38 38 m16236015node (@treeBlock_merge 914 19 19 m16236015node (@treeBlock_merge 914 9 10 m16236015node m16236015nodes_914 m16236015nodes_923) (@treeBlock_merge 933 9 10 m16236015node m16236015nodes_933 m16236015nodes_942)) (@treeBlock_merge 952 19 19 m16236015node (@treeBlock_merge 952 9 10 m16236015node m16236015nodes_952 m16236015nodes_961) (@treeBlock_merge 971 9 10 m16236015node m16236015nodes_971 m16236015nodes_980))) (@treeBlock_merge 990 38 38 m16236015node (@treeBlock_merge 990 19 19 m16236015node (@treeBlock_merge 990 9 10 m16236015node m16236015nodes_990 m16236015nodes_999) (@treeBlock_merge 1009 9 10 m16236015node m16236015nodes_1009 m16236015nodes_1018)) (@treeBlock_merge 1028 19 19 m16236015node (@treeBlock_merge 1028 9 10 m16236015node m16236015nodes_1028 m16236015nodes_1037) (@treeBlock_merge 1047 9 10 m16236015node m16236015nodes_1047 m16236015nodes_1056)))) (@treeBlock_merge 1066 76 77 m16236015node (@treeBlock_merge 1066 38 38 m16236015node (@treeBlock_merge 1066 19 19 m16236015node (@treeBlock_merge 1066 9 10 m16236015node m16236015nodes_1066 m16236015nodes_1075) (@treeBlock_merge 1085 9 10 m16236015node m16236015nodes_1085 m16236015nodes_1094)) (@treeBlock_merge 1104 19 19 m16236015node (@treeBlock_merge 1104 9 10 m16236015node m16236015nodes_1104 m16236015nodes_1113) (@treeBlock_merge 1123 9 10 m16236015node m16236015nodes_1123 m16236015nodes_1132))) (@treeBlock_merge 1142 38 39 m16236015node (@treeBlock_merge 1142 19 19 m16236015node (@treeBlock_merge 1142 9 10 m16236015node m16236015nodes_1142 m16236015nodes_1151) (@treeBlock_merge 1161 9 10 m16236015node m16236015nodes_1161 m16236015nodes_1170)) (@treeBlock_merge 1180 19 20 m16236015node (@treeBlock_merge 1180 9 10 m16236015node m16236015nodes_1180 m16236015nodes_1189) (@treeBlock_merge 1199 10 10 m16236015node m16236015nodes_1199 m16236015nodes_1209)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015lower : Lower 16236015 m16236015stock 10788068 10 :=
  checkedBound (bounds := m16236015bounds) (count := 1219) (fuel := 9) (forest := m16236015forest) (links := m16236015links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16220640lower) m16220175lower) m15729135lower) m15153600lower) m14071200lower) m492015lower) m7576807lower) m11906411lower) m507375lower) m15744495lower) m14071213lower) m15153614lower) m16236000lower) m16220655lower) m16235535lower) (by decide +kernel) m16236015roots m16236015nodes
def m33522656stock : List Nat := [992, 1015808, 1081376, 2162752, 4325504, 8651008, 17302016, 32505856]
def m33522656fact : Nat × List Nat × Nat × Nat := (33522656, m33522656stock, 8, 10780896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522656lower : Lower 33522656 m33522656stock 10780896 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x314000000000000, 0xbdab49ca307a507, 0x18]) 5 i.val)) m33553408lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m32441280stock : List Nat := [960, 983040, 2162752, 4325504, 8651008, 17302016, 31457280]
def m32441280fact : Nat × List Nat × Nat × Nat := (32441280, m32441280stock, 7, 10748096)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32441280lower : Lower 32441280 m32441280stock 10748096 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x300000000000000, 0xbdaa09ca3002507, 0x18]) 5 i.val)) m32471040lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m32472000stock : List Nat := [960, 30720, 983040, 2164800, 4329600, 8659200, 17318400, 31457280]
def m32472000fact : Nat × List Nat × Nat × Nat := (32472000, m32472000stock, 8, 10754240)
def m32472000bounds : BoundsList := [m32471040fact, m32441280fact, m15153600fact, m10824000fact, m12988800fact]
def m32472000forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0xc18088402021780, 0x80e858d8606c301, 0xa858d8e06c70343, 0x80d83264b636581, 0xc9c66ce32679943, 0x32793634981b858, 0x6a131e098e84c50, 0x192c0b1b0588026, 0x1870]) i
def m32472000links : LinksFn := dagLookupLinks (packDigits [0x481203ccf007801, 0x58d605816049120, 0x741d07059364190, 0x8c2308c230795d1, 0x9c2708d2308c230]) (packDigits [0x7420110402000bc, 0x37340d8a035180, 0x5cc79631d54c512, 0xb1a636658818335, 0x360c071cc386e4, 0x1c0d03010158d84, 0xd8701c258d88036, 0x33638ca0c9322d8, 0x3cca0f326458c90, 0x13634200704010, 0x2814045493c259, 0x90354c0a4e]) 10 4 12 5 1 5
def m32472000root := rootAt 32472000 10754240 m32472000stock 7 29 m32472000bounds m32472000forest m32472000links
def m32472000node := nodeAt 32472000 10754240 m32472000stock 7 29 m32472000bounds m32472000forest m32472000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots_0 : treeBlock 0 256 m32472000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000roots : treeBlock 0 256 m32472000root = true := m32472000roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000nodes_0 : treeBlock 0 7 m32472000node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000nodes_7 : treeBlock 7 7 m32472000node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000nodes_14 : treeBlock 14 7 m32472000node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000nodes_21 : treeBlock 21 8 m32472000node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000nodes : treeBlock 0 29 m32472000node = true := (@treeBlock_merge 0 14 15 m32472000node (@treeBlock_merge 0 7 7 m32472000node m32472000nodes_0 m32472000nodes_7) (@treeBlock_merge 14 7 8 m32472000node m32472000nodes_14 m32472000nodes_21))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472000lower : Lower 32472000 m32472000stock 10754240 8 :=
  checkedBound (bounds := m32472000bounds) (count := 29) (fuel := 7) (forest := m32472000forest) (links := m32472000links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12988800lower) m10824000lower) m15153600lower) m32441280lower) m32471040lower) (by decide +kernel) m32472000roots m32472000nodes
def m31389600stock : List Nat := [928, 29696, 950272, 1082400, 4329600, 8659200, 17318400, 30408704]
def m31389600fact : Nat × List Nat × Nat × Nat := (31389600, m31389600stock, 8, 8688800)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600lower : Lower 31389600 m31389600stock 8688800 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x501283940000000, 0x945e0c5ed4039ac, 0x13]) 5 i.val)) m32472000lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33554400stock : List Nat := [992, 31744, 1015808, 1082400, 2164800, 4329600, 8659200, 17318400, 32505856]
def m33554400fact : Nat × List Nat × Nat × Nat := (33554400, m33554400stock, 9, 10788064)
def m33554400bounds : BoundsList := [m33553408fact, m33522656fact, m32472000fact, m31389600fact]
def m33554400forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33554400links : LinksFn := fun _ _ => none
def m33554400root := rootAt 33554400 10788064 m33554400stock 8 0 m33554400bounds m33554400forest m33554400links
def m33554400node := nodeAt 33554400 10788064 m33554400stock 8 0 m33554400bounds m33554400forest m33554400links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_0 : treeBlock 0 256 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots_256 : treeBlock 256 256 m33554400root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400roots : treeBlock 0 512 m33554400root = true := (@treeBlock_merge 0 256 256 m33554400root m33554400roots_0 m33554400roots_256)
theorem m33554400nodes : treeBlock 0 0 m33554400node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554400lower : Lower 33554400 m33554400stock 10788064 9 :=
  checkedBound (bounds := m33554400bounds) (count := 0) (fuel := 8) (forest := m33554400forest) (links := m33554400links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m31389600lower) m32472000lower) m33522656lower) m33553408lower) (by decide +kernel) m33554400roots m33554400nodes
def m32472030stock : List Nat := [30, 960, 30720, 983040, 2164802, 4329604, 8659208, 17318416, 31457280]
def m32472030fact : Nat × List Nat × Nat × Nat := (32472030, m32472030stock, 9, 10754244)
def m32472030bounds : BoundsList := [m32472000fact, m32471070fact]
def m32472030forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32472030links : LinksFn := fun _ _ => none
def m32472030root := rootAt 32472030 10754244 m32472030stock 8 0 m32472030bounds m32472030forest m32472030links
def m32472030node := nodeAt 32472030 10754244 m32472030stock 8 0 m32472030bounds m32472030forest m32472030links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030roots_0 : treeBlock 0 256 m32472030root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030roots_256 : treeBlock 256 256 m32472030root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030roots : treeBlock 0 512 m32472030root = true := (@treeBlock_merge 0 256 256 m32472030root m32472030roots_0 m32472030roots_256)
theorem m32472030nodes : treeBlock 0 0 m32472030node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32472030lower : Lower 32472030 m32472030stock 10754244 9 :=
  checkedBound (bounds := m32472030bounds) (count := 0) (fuel := 8) (forest := m32472030forest) (links := m32472030links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m32471070lower) m32472000lower) (by decide +kernel) m32472030roots m32472030nodes
def m31389629stock : List Nat := [29, 928, 29696, 950272, 1082401, 4329604, 8659208, 17318416, 30408704]
def m31389629fact : Nat × List Nat × Nat × Nat := (31389629, m31389629stock, 9, 8688804)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389629lower : Lower 31389629 m31389629stock 8688804 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x505283942418801, 0x945e1c5ed40b9ac, 0x13]) 5 i.val)) m32472030lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m24871671stock : List Nat := [23, 736, 753664, 1081377, 2162754, 4325508, 17302032, 24117248]
def m24871671fact : Nat × List Nat × Nat × Nat := (24871671, m24871671stock, 8, 2130148)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24871671lower : Lower 24871671 m24871671stock 2130148 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3146318c6418820, 0x1dab498e307a467, 0x18]) 5 i.val)) m24894487lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m24895200stock : List Nat := [736, 23552, 753664, 1082400, 2164800, 4329600, 17318400, 24117248]
def m24895200fact : Nat × List Nat × Nat × Nat := (24895200, m24895200stock, 6, 2137312)
def m24895200bounds : BoundsList := [m24894464fact]
def m24895200forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m24895200links : LinksFn := fun _ _ => none
def m24895200root := rootAt 24895200 2137312 m24895200stock 5 0 m24895200bounds m24895200forest m24895200links
def m24895200node := nodeAt 24895200 2137312 m24895200stock 5 0 m24895200bounds m24895200forest m24895200links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895200roots_0 : treeBlock 0 256 m24895200root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895200roots : treeBlock 0 256 m24895200root = true := m24895200roots_0
theorem m24895200nodes : treeBlock 0 0 m24895200node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895200lower : Lower 24895200 m24895200stock 2137312 6 :=
  checkedBound (bounds := m24895200bounds) (count := 0) (fuel := 5) (forest := m24895200forest) (links := m24895200links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m24894464lower) (by decide +kernel) m24895200roots m24895200nodes
def m24141559stock : List Nat := [23, 736, 23552, 1049633, 2099266, 4198532, 16794128, 24117248]
def m24141559fact : Nat × List Nat × Nat × Nat := (24141559, m24141559stock, 6, 2104548)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141559lower : Lower 24141559 m24141559stock 2104548 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5b123298e318c63, 0x1d2b620c011386a, 0x18]) 5 i.val)) m24895200lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m777975stock : List Nat := [23, 736, 23552, 33825, 67650, 135300, 541200, 753664]
def m777975fact : Nat × List Nat × Nat × Nat := (777975, m777975stock, 6, 40164)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m777975lower : Lower 777975 m777975stock 40164 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x53123314e318c63, 0x1c1f120c201386b, 0x13]) 5 i.val)) m24895200lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m23091926stock : List Nat := [22, 704, 22528, 2099266, 4198532, 16794128, 23068672]
def m23091926fact : Nat × List Nat × Nat × Nat := (23091926, m23091926stock, 5, 2103492)
def m23091926bounds : BoundsList := [m23091222fact]
def m23091926forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m23091926links : LinksFn := fun _ _ => none
def m23091926root := rootAt 23091926 2103492 m23091926stock 4 0 m23091926bounds m23091926forest m23091926links
def m23091926node := nodeAt 23091926 2103492 m23091926stock 4 0 m23091926bounds m23091926forest m23091926links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091926roots_0 : treeBlock 0 128 m23091926root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091926roots : treeBlock 0 128 m23091926root = true := m23091926roots_0
theorem m23091926nodes : treeBlock 0 0 m23091926node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091926lower : Lower 23091926 m23091926stock 2103492 5 :=
  checkedBound (bounds := m23091926bounds) (count := 0) (fuel := 4) (forest := m23091926forest) (links := m23091926links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23091222lower) (by decide +kernel) m23091926roots m23091926nodes
def m23812822stock : List Nat := [22, 704, 22528, 720896, 2164802, 4329604, 17318416, 23068672]
def m23812822fact : Nat × List Nat × Nat × Nat := (23812822, m23812822stock, 6, 2103492)
def m23812822bounds : BoundsList := [m23812118fact, m23091926fact]
def m23812822forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m23812822links : LinksFn := fun _ _ => none
def m23812822root := rootAt 23812822 2103492 m23812822stock 5 0 m23812822bounds m23812822forest m23812822links
def m23812822node := nodeAt 23812822 2103492 m23812822stock 5 0 m23812822bounds m23812822forest m23812822links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812822roots_0 : treeBlock 0 256 m23812822root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812822roots : treeBlock 0 256 m23812822root = true := m23812822roots_0
theorem m23812822nodes : treeBlock 0 0 m23812822node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812822lower : Lower 23812822 m23812822stock 2103492 6 :=
  checkedBound (bounds := m23812822bounds) (count := 0) (fuel := 5) (forest := m23812822forest) (links := m23812822links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23091926lower) m23812118lower) (by decide +kernel) m23812822roots m23812822nodes
def m22730421stock : List Nat := [21, 672, 21504, 688128, 1082401, 4329604, 17318416, 22020096]
def m22730421fact : Nat × List Nat × Nat × Nat := (22730421, m22730421stock, 6, 38052)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22730421lower : Lower 22730421 m22730421stock 38052 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x505213942408801, 0xc5e1c06d40b82c, 0x13]) 5 i.val)) m23812822lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m20565619stock : List Nat := [19, 608, 19456, 622592, 1082401, 2164802, 17318416, 19922944]
def m20565619fact : Nat × List Nat × Nat × Nat := (20565619, m20565619stock, 6, 2133088)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20565619lower : Lower 20565619 m20565619stock 2133088 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x509223145815682, 0x141e2208201384b, 0x13]) 5 i.val)) m23812822lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m24895223stock : List Nat := [23, 736, 23552, 753664, 1082401, 2164802, 4329604, 17318416, 24117248]
def m24895223fact : Nat × List Nat × Nat × Nat := (24895223, m24895223stock, 9, 2137316)
def m24895223bounds : BoundsList := [m24894487fact, m24871671fact, m7576807fact, m24895200fact, m24141559fact, m777975fact, m23812822fact, m22730421fact, m20565619fact]
def m24895223forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 329 then (if Nat.blt i 164 then (if Nat.blt i 82 then (if Nat.blt i 41 then (unpack (packDigits [0x80080100085e400, 0x100480249600600, 0x8a00402900803a0, 0x8c40010cd8021, 0x24d802496004635, 0x401e01100587001, 0x40800798d41001, 0x8d4140140260120, 0x2e013004080099, 0xc0680b80d018014, 0xd0171a002e33405, 0x3c02807803a0098, 0x241081001e01b0, 0x81e18a03c042078, 0xc3350786520f0c7, 0x19081e31003]) 23 i) else (unpack (packDigits [0x80792820f24b01e, 0xbd101e62103cc3, 0x1480231c0bc03e0, 0xcc0841880d8310, 0x8c783118a062934, 0x10626200c466a18, 0xc528218a4b03132, 0xd1031621062c380, 0x294c0fc05600b, 0xc0242080204101b, 0xa44100e88202810, 0x823291046282080, 0xc40208d084119b0, 0x841320098629104, 0x2942104c822098d, 0x3d104161c08]) 23 (i - 41))) else (if Nat.blt i 123 then (unpack (packDigits [0x20040820080dc01, 0xb8cd05501a0aa04, 0x200b204300406c2, 0x17062800b100593, 0x18805c19b0b8314, 0xb0b892c170c6a2e, 0x9063c00b0e05c49, 0xcd8643200ca32a1, 0x8c8620190684320, 0x12583218d464314, 0x86461c0c894119, 0xe231f005e883231, 0x652008d007119a0, 0x761a10e83341d0, 0x86421d0c403a0cd, 0x2504744960e]) 23 (i - 82)) else (unpack (packDigits [0x41d18843a30e074, 0xa5307f195802f4, 0x2010403620466a0, 0x204684408d00810, 0xa4b081321102620, 0x1102c3820528240, 0x466e00bd108162, 0x4d08f1a10023410, 0x124343004054482, 0x4c4000b10092320, 0xb09532092a62025, 0x2f442552844aa4, 0xc540098d09b3148, 0x9f315802634274, 0x4636004c6a00a53, 0x18dc0131414]) 23 (i - 123)))) else (if Nat.blt i 246 then (if Nat.blt i 205 then (unpack (packDigits [0x29468452990801, 0x2a4b0a531a94a62, 0x21802f442952685, 0x2b525856a4b0013, 0xa4d4017a215a942, 0x616693700526c00, 0xd4c845aa504014a, 0xd10b562116ac382, 0x2c402e928600b, 0x988400bd10bc61c, 0xc017a217c0422f, 0x861b9001e8800b1, 0x2686200a0c40041, 0xc702018e01130d, 0x602832802461b10, 0xd0ca49a19]) 23 (i - 164)) else (unpack (packDigits [0x3280806524d0cd, 0x18cd0d1020986c4, 0x141a802834c0846, 0x34c0686998a0d40, 0xc50c349a1a6334, 0x51b831e30d2686d, 0x746686f0cd0dd19, 0x900dd49a1c06343, 0x9c86343718806e9, 0x18807324d4dc31a, 0xa4c36201b894137, 0x86c403a8668750c, 0x6387700a8ed19a1, 0x4ed18a1da6343b8, 0x831f3b463c768c7, 0xcd8ed3201e]) 23 (i - 205))) else (if Nat.blt i 287 then (unpack (packDigits [0x53b4c54769880ed, 0x6a4d4ed4961da63, 0x9a986c383b526c7, 0x30d8807f0d00fe1, 0xa4d1021a1186341, 0x4986940410c4061, 0xd8808318d10631, 0x1010931a21262a3, 0x21a640430c5661b, 0x188087a5010c320, 0xd4c37a621894c43, 0x2a64230d2828998, 0x2808ba4b0c349a2, 0x4c362023293530d, 0xa03647188061a50, 0xca11d01423]) 23 (i - 246)) else (unpack (packDigits [0x8470c6c8e0cd91c, 0x3d10c3621186c3, 0x1424c0084943b20, 0x4a0068940045250, 0x8cd128014254040, 0x25a0344b402492, 0x946689680a12f02, 0x1013201a26401d4, 0x24a3344c80509a0, 0x40389c004937015, 0xd1381942720284e, 0x7c0344dd2689c0c, 0x668a00c7537008a, 0x13719aa6e634500, 0xa00851406892a4d, 0x3aa280794700928]) 23 (i - 287))))) else (if Nat.blt i 493 then (if Nat.blt i 411 then (if Nat.blt i 370 then (unpack (packDigits [0x452c054a280d149, 0x280d94501aa8a63, 0x8f28a31d514628a, 0x54c654a28c7d451, 0xa4b14531028a634, 0xaa4ac3851526aa2, 0x6c0829281015901, 0xa15d02124a3345, 0x24a314494068ae8, 0x8668b10ca96118f, 0xd56131a2c263458, 0xce33459c65292a4, 0x54b50cd1251a02, 0x56a18a2d46345ac, 0x431f5a863cb50c7, 0x18a96a3102d]) 23 (i - 329)) else (unpack (packDigits [0x55a9258b518d172, 0xb8cd52561c2d493, 0xa124a341494680b, 0x5f0c52929881251, 0x98d17e31524a634, 0x300640600c5692, 0x952589298d5254a, 0x7a4007a224a9354, 0xb0e934620010c38, 0x9268c580718a008, 0x18a49a31a03462, 0x2201261d880c501, 0x3ac3b101910203, 0x987620328034650, 0x233466063acb80a, 0xd019849a33]) 23 (i - 370))) else (if Nat.blt i 452 then (unpack (packDigits [0x660c68cc0ca19b, 0xbb1019f19ab2ec4, 0x9a32e934684682c, 0x694068c3b101974, 0x8071a701534a008, 0xb34a035694c68d3, 0x94c50d58ca1ab01, 0xc79a518eb4a3146, 0x34a3406c463ed28, 0x4c40d28cd5a5195, 0xd5a549634a63669, 0xec3869526cd2a4, 0x880dd8101bb01ab, 0x1bf02130e04161d, 0x431461d268df80d, 0xd058749a38]) 23 (i - 411)) else (unpack (packDigits [0x4714c68e28d0987, 0x3a501c831030e93, 0x20394634728c52c, 0x734c68e698a9876, 0x9901d0315b0ec40, 0xa3a664c741880e8, 0x1de98e82501d031, 0x905876203ae6356, 0x3b692c61d26aec9, 0x9284c3a4d5874a0, 0xd9e062030e93477, 0xc6336780050f080, 0x870f024d9e03143, 0x4007a230ec4261d, 0x60107a8010f487e, 0xd1ea19a3d]) 23 (i - 452)))) else (if Nat.blt i 575 then (if Nat.blt i 534 then (unpack (packDigits [0xd7a5880f51901ea, 0x80101f00143e001, 0x14bd2f4c7c0680f, 0x7d4680fa8101f50, 0x21f901a3d2f4c, 0x43f80107e4668fd, 0xf0628fe00d1fd00, 0xcd1fc49a4003297, 0xbf892c808629010, 0xc40fe0cd9fc19a, 0x45f961c3f89347f, 0x180127e4c810500, 0xc81060cd20d19a4, 0x1f919a4200347e4, 0x83357e4681090c5, 0x1881f932042]) 23 (i - 493)) else (unpack (packDigits [0x7e58810b98d5f9, 0xcb0e21931043264, 0x963f26427e4c82f, 0x7a5e88fcb101f94, 0x99022218e442035, 0x844a0367a529910, 0x98c51138d022600, 0x9322502044a9348, 0x44ac40895269159, 0xc011178101e97a6, 0x4a2f19a4620108b, 0x5e0298bc03b1780, 0x6511b8cda2f18a4, 0xa2f31045e3428bc, 0xe6418bcc811798d, 0x250a2f49645]) 23 (i - 534))) else (if Nat.blt i 616 then (unpack (packDigits [0x48bd2692030e22f, 0x20c51e9020bd2f4, 0x8e3d2c40910c812, 0x91c681240c52471, 0xb1024b31ac8e620, 0x4c9a620934c8123, 0x1cc8323b0e24d31, 0x4d64749648e6429, 0xbd2f4491d88123a, 0x463cf4a5325718e, 0x32593204b464096, 0xbc3297a5e992ca5, 0xe992f0d025e19a4, 0x2621a04c43357a5, 0xa314994680f4bd3, 0x1882651a14c]) 23 (i - 575)) else (unpack (packDigits [0x994c513498da65, 0x2a4b265320cca64, 0x1c4ca94299526d3, 0x7a5e89328cd2706, 0x1932743103d2341, 0x64ee6417a58993a, 0xe52813c9939e94a, 0x1327c4963d2c409, 0x3d2f4c9f9282f4b, 0x126b4024b2804a6, 0x39e94a6bd2f44a0, 0xd2c4ca19870f4a5, 0x88144b139e9620b, 0x28c321516f4c7a5, 0xef44a2d88545a4d, 0xa0f4bd39e919a51, 0x24]) 23 (i - 616)))))) i; (w &&& 1023, w >>> 10)
def m24895223links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 329 then (if Nat.blt i 164 then (if Nat.blt i 82 then (if Nat.blt i 41 then (unpack (packDigits [0x4082f2c02d40005, 0x3b001d800ec007, 0xb001d800ec00760, 0x41d800ec0076003, 0xf800f81078103b0, 0x104107e103f001, 0x1c1084284200210, 0x109000480024001, 0xb20049402480120, 0x5a002c8216400, 0x5b002d0216800b4, 0x17000b608]) 17 i) else (unpack (packDigits [0x8005c002e001700, 0x5c042e0017000b, 0xd04368017500ba0, 0x37001b800dc006, 0x7001b800dc006e0, 0x1bc10de006e043, 0xc4f0e2007004380, 0x10200800440001, 0x20881004080204, 0x88200410020801, 0x8304418020c0104, 0x210010800]) 17 (i - 41))) else (if Nat.blt i 123 then (unpack (packDigits [0x10860842042100, 0x88b004502228011, 0x12c480224001162, 0x4e002700138009, 0xe022700138009c0, 0x22b40158089d3c4, 0xb8015c00ae00568, 0x15c08ae0057002, 0x5e10af0057802bc, 0xb14058802c401, 0xc20061003041182, 0x30c018408]) 17 (i - 82)) else (unpack (packDigits [0x800c400620030c1, 0x8c5406280310118, 0x7006b0235801aa0, 0x6b8035c01ae00d, 0xb8035c01ae00d70, 0x236821b010d7046, 0x8811ba28dd006e0, 0x1dc00e32c71803, 0xdc00ee0077003b8, 0xef0477803b811, 0xf30479023c021e0, 0x3d401e808]) 17 (i - 123)))) else (if Nat.blt i 246 then (if Nat.blt i 205 then (unpack (packDigits [0x107047ba03d42, 0x108008400420021, 0x400849642012100, 0x48a024500228011, 0xc9e460122c11150, 0x4a002500128008, 0xa8b254012808940, 0x28a0935409a804, 0xa4c1472ca302518, 0x116c00b6005a822, 0x6e10b7005b802d8, 0x5cc02e409]) 17 (i - 164)) else (unpack (packDigits [0xa117404ba005cc1, 0x17910bc805dc22e, 0xf04bf805fc02fa1, 0xc1026041300097, 0x602620430629830, 0x4638031a098d00c, 0x4c1322119004c70, 0x232e199604ca046, 0x3e099f00ce06668, 0x1b300d88468113, 0xb300d9806cc0366, 0x6d4136611]) 17 (i - 205))) else (if Nat.blt i 287 then (unpack (packDigits [0x11b704db806d81, 0x1bb04dd026e8037, 0x4e0006f043780, 0x8e380710338219c, 0x600724339201c70, 0x73c039819cc00e, 0x5c13aa11cf18e78, 0x23b621da04ec047, 0xce19e508f08877c, 0x21ec00f5047a803, 0xf744f90a7c023d8, 0x828041011]) 17 (i - 246)) else (unpack (packDigits [0x8020b0505028280, 0xa11610802830441, 0xd0115068a804520, 0xd17028b8045a0a2, 0x9808c81464022f0, 0x28dc04681a33051, 0xe454700a38011b8, 0x4860241091f068, 0x8a124405218290c, 0xa4c05240891c14, 0x52452804938249a, 0x1328298c24c602]) 17 (i - 287))))) else (if Nat.blt i 494 then (if Nat.blt i 411 then (if Nat.blt i 370 then (unpack (packDigits [0x2670533809981, 0x26a0135009a024d, 0xc0535049a804d40, 0x936809b404da026, 0x9829bc44de026d0, 0x9e824f01274113, 0xf454f80a7c013e0, 0x250e0a860541089, 0x1e028c0d4504a20, 0x2a1054822a3c15, 0xa2015100a880544, 0xa90054412]) 17 (i - 329)) else (unpack (packDigits [0xa12a5015280a901, 0x2ab055388a9c054, 0x40d5904ac025582, 0x95d00adc356e02b, 0x208b08258012ba1, 0xb38259422c8096, 0xa445d202e805683, 0x5dc0aee017682b, 0xe412f0097782bbc, 0x2f40d7a00bd005, 0xfd117c0abdc15ee, 0xc0806020a]) 17 (i - 370))) else (if Nat.blt i 452 then (unpack (packDigits [0xa0b04058200c082, 0xb090d8402c18260, 0x1458784c3426180, 0x19200c882644031, 0x300c90264803240, 0xc98064c0326019, 0xa416500b2609930, 0x6580b2c019504c, 0x5e032e059682cb4, 0x1b33059980cbc46, 0x3b019d02cdc3668, 0xcf4067613]) 17 (i - 411)) else (unpack (packDigits [0x80b43059f88cf42, 0x3470da380d14268, 0xd01a506d2806940, 0x5a984d34669a034, 0xd84d6816ac23550, 0xad8c26be235d09a, 0xb806d8136a09b28, 0x16ea03720db708d, 0xe138701c302dd5, 0x238a01c482e2407, 0xad11c7bce381714, 0x1d900ec807620b]) 17 (i - 452)))) else (if Nat.blt i 576 then (if Nat.blt i 535 then (unpack (packDigits [0xe03b311d980ec81, 0x3b701db80edc076, 0xb01dd80eec076e2, 0x5e580f2817767bb, 0xa80f5407a80bcb2, 0xf5837ac03d505e, 0x6807b20bd901ec8, 0x17b803db05ed02f, 0xbe0bdd09ee80f70, 0xbe109f002f8007, 0xe509f280f9017c6, 0xfa017ce0b]) 17 (i - 494)) else (unpack (packDigits [0xa0bec25f582fa42, 0x3f905fb84fd817e, 0xf09ff02ff027f41, 0x6010300808020bf, 0x581028181014031, 0x30302818040b060, 0x451822040f0a070, 0x8480c220a11010, 0x4a0425021281094, 0x42602130109418, 0x29021385098184c, 0x10a4085204]) 17 (i - 535))) else (if Nat.blt i 617 then (unpack (packDigits [0x4142a0215010a41, 0xc310218030b0485, 0x306210310028627, 0x223931181888144, 0x90514418a00c500, 0x515828aa0c54062, 0x7418b6145a062c0, 0x28ca0c630a2f0b1, 0xd80468123401198, 0x46c1236011b008, 0x810238231c008e0, 0x1204090204]) 17 (i - 576)) else (unpack (packDigits [0x804820a41012041, 0xc85024203210090, 0x60a4301218090a0, 0xe470123419102c8, 0xb8124c4922148e0, 0x7270092e2c97024, 0xc019427c9f0a4e0, 0x296a2cb30a58852, 0x821cc1025e0b2e8, 0xcc846640131049, 0xdb066d0336809b2, 0x26f0937029b804]) 17 (i - 617)))))) (fun i : Nat => if Nat.blt i 625 then (if Nat.blt i 312 then (if Nat.blt i 156 then (if Nat.blt i 78 then (if Nat.blt i 39 then (unpack (packDigits [0x764c20dc800179, 0x43d01f96183d292, 0x480240700440100, 0x7c1d00e82c0130, 0x7c02b0c0052170, 0xc0822900dc4001b, 0x50580218a804214, 0xe031f18c63c2d8c, 0x66a3f0cac731948, 0x88d1a0918337200, 0x8620244686470d0, 0x564e18a89a31492, 0xa131b140635278c, 0x643290c845198dc, 0x5824d4ac496156]) 23 i) else (unpack (packDigits [0x2504b249b962936, 0x1176c382e52865a, 0x5e8860310cbd62, 0x74040090040083, 0xe314018052028, 0x8c6a0498800819b, 0xe00c49b01692c02, 0x600800d25806b0, 0xc6a0881000f0140, 0x415020026028040, 0x203405c0500a18d, 0x680d8d001a19a03, 0x1800e030034070c, 0x360780500b8048, 0x1101082002003e]) 23 (i - 39))) else (if Nat.blt i 117 then (unpack (packDigits [0x8ca42418f046314, 0x104e62009866a12, 0xa928214a4b02832, 0xd102c621056c380, 0x4204008402416b, 0xc020178c7018008, 0xd81e00e03201203, 0x683140c80841880, 0x66a0e0ca43518f0, 0x3832106e6200d8, 0x6c380e92821ca4b, 0x681ebd103c62107, 0x3301a0200100cd2, 0x121040101fa530, 0x2280a44400e884]) 23 (i - 78)) else (unpack (packDigits [0xcd84719488c314, 0x489462012468424, 0x38c822698d84b31, 0xd105061c09e9421, 0x8601010c05028b, 0xc0382618a04c320, 0x701100806202807, 0xac3341540681000, 0x501100705701b0, 0x283260b26400c8, 0x40080cc0502d310, 0x541a00742300880, 0x5d19b0b83141040, 0x92c17cc6a2f1880, 0x3130e06149b0c0]) 23 (i - 117)))) else (if Nat.blt i 234 then (if Nat.blt i 195 then (unpack (packDigits [0x804404004006008, 0x50840360d405217, 0x9c684330cd86419, 0x8d4693148d06201, 0xd89411ad258351, 0xde883731086d61c, 0xa0430140ca6401b, 0xe43401c4668328c, 0x22098040050040, 0x81c01484a01d068, 0x83341c463c2200d, 0x843b9880751a10e, 0x7a4a08f292c1e0c, 0xf441f18843db0e0, 0x3b0cd07619a0fa]) 23 (i - 156)) else (unpack (packDigits [0x207f4a6028010, 0x484c01d06c02203, 0xc863c4080d83601, 0xd08831a00e83281, 0x10c642214c40420, 0x587044250487496, 0x8b7a2114c4222, 0x8a0342080544101, 0x68418cd0150080, 0x9001511e934154, 0x46402106683a8ca, 0x384531309362012, 0x3700e80e0081d86, 0x31d1706282300a8, 0x4a9880851948ee]) 23 (i - 195))) else (if Nat.blt i 273 then (unpack (packDigits [0x25089749612c641, 0xa136634265e884c, 0x7d298320c709d31, 0x8a09b3140ca31c2, 0xcc31c11c068511, 0x40541c007408004, 0x45901a8ac03412, 0xf031d1746281401, 0x684490cd4861948, 0xa731a94c620294, 0x4f442a52685424b, 0x10338c705701415, 0x4a01505201d0240, 0x3291ac63c2f0c50, 0x5319089531010e]) 23 (i - 234)) else (unpack (packDigits [0xbd10ae4a115a92c, 0xa144628274c5057, 0x3005059a5304b01, 0xa42a00e8140081, 0xbe31413806c1f8, 0x66a3f8ca46c18f, 0x89f31492c62022, 0x6cc382cd26c5a99, 0xc805c3d10b76211, 0x40b004174c4029c, 0x3140ec05215807, 0x403d8ca46d18f0c, 0xad49615064225cc, 0x82f1e885b2504, 0x1e00a42c00e818]) 23 (i - 273))))) else (if Nat.blt i 468 then (if Nat.blt i 390 then (if Nat.blt i 351 then (unpack (packDigits [0x8c50be0210b4035, 0xa0f83291b863c30, 0x28682498cd48f19, 0x4b0a931a1306202, 0x17ef442e926a572, 0x40102780d090014, 0x83d01a85a02903, 0xde32a1886282881, 0x258458d047d19a8, 0xbc7a215ec38265, 0x201231802261802, 0x28690108d002099, 0xe91949b631e3646, 0x3413f466a760cd0, 0x819881011a1200]) 23 (i - 312)) else (unpack (packDigits [0x98ad0831520a629, 0x6228642448c6a85, 0x692828c24d51649, 0xd1122621236c404, 0x18a93431005091b, 0x8050643100c7020, 0xce02019803432, 0x9a93432d26867b1, 0x686580a0cd49a1, 0xd119a18e010334, 0xe3343580686980a, 0x506a00a0d849a1a, 0xd400e1aa634354c, 0x32a3692686a80d0, 0x72a4d4e331a1b8]) 23 (i - 351))) else (if Nat.blt i 429 then (unpack (packDigits [0x8cd0e86201ce941, 0x1c264037cc686e, 0x812686f0cd0e262, 0x8d0e049a1bc3283, 0x1c863537463c701, 0x98806f8ca0de18e, 0xd0e11941c032839, 0xc432a3998807218, 0x668650040e649a9, 0xcb0081d6c403a8, 0x20353b405462002, 0x3a780c50d301b1a, 0xf318f9e431e3c46, 0x6203d466c718ca4, 0x7c18d4f73151ec]) 23 (i - 390)) else (unpack (packDigits [0xa4d8fa49a9f292c, 0xa1dc31c3f18707d, 0xd0c806e8cd0ef31, 0x70d40141bc3283, 0x1c83293d063a770, 0x206a80a0ef014, 0xfe1a01d432833, 0x9c0103340207fb1, 0x687fb100fe19a1, 0xfb4a0204934358, 0x2334411280780ca, 0x6883b1010631a1e, 0xa6202126343c86, 0x6403cc6806e0c71, 0x8825310e4a0218]) 23 (i - 429)))) else (if Nat.blt i 546 then (if Nat.blt i 507 then (unpack (packDigits [0x9900dd19a222f4c, 0x1be31c37865086, 0x84638700c710f62, 0x1010d31a1e83343, 0x21e94038863887b, 0xc548318a0e319a, 0xa0e419a22694143, 0xea32835c0688698, 0x2807b0ca11549a1, 0x5093141ca31e45d, 0xc31e4658808718a, 0x68738c790f3149c, 0x1331aa206293e06, 0x113140108cb101, 0x8e00d8cf009190]) 23 (i - 468)) else (unpack (packDigits [0x8ca4e818f1b4314, 0x23e3363fc66a75, 0x28c548398a50431, 0x4b12031b22262b4, 0x242c3846526a8ba, 0x40508f0ca11d014, 0xd0d801a23c02847, 0x2a6343ec680810c, 0x22928020fc1a02, 0x93100ea5801249c, 0x355100689b00a, 0x28ae01095a020ab, 0x66194ac031e57c6, 0x3415d866ab48cd1, 0xbd1881791a12f0]) 23 (i - 507))) else (if Nat.blt i 585 then (unpack (packDigits [0x98ad7d3152f6629, 0xab0692c608c6abf, 0x98050c2bd118449, 0xcd1290202500344, 0x2540344a8050958, 0x6689701012d01a, 0xd12f01a25e0284c, 0x6a3344cc0809900, 0x249a00d1340142, 0x53f18ea7a0344dc, 0x1c50d268a10cd, 0x509e24d13b19a27, 0x390082743284e40, 0x294f80229d0071, 0x9c004139014276]) 23 (i - 546)) else (unpack (packDigits [0x98d14019a27c034, 0xa2740104e4050a0, 0xf0024a00c713b01, 0x494500428231d4, 0x26002952003aa30, 0x406ca600d54a015, 0x794f18ea9c31453, 0xa432a54463ea80c, 0x258a198a5543102, 0x95761c2ac935555, 0x43284f0c52a3807, 0x38a598d14901a27, 0x4700825e0285240, 0x2854cc68a098d1, 0x894004153194296, 0x4c803]) 23 (i - 585)))))) else (if Nat.blt i 937 then (if Nat.blt i 781 then (if Nat.blt i 703 then (if Nat.blt i 664 then (unpack (packDigits [0xa12b19a2b2040, 0xa26601c4a402095, 0xd0020ad8cd15901, 0xd15d0142540284, 0x26e02a514050af0, 0xc68b08ca94601a, 0xd13800e2ca93559, 0xc6634588668a380, 0x3c9d00a1390082, 0x13c01a2c431e4ec, 0xe334520068b18ca, 0x10a480a1681a02c, 0x3d00f26a0114980, 0x355a80549580a5, 0xb60c515d01b2b6]) 23 (i - 625)) else (unpack (packDigits [0x8c7d6e18f2da31d, 0x52e0620590652b7, 0xd126ab9a4b17131, 0x716b31a2eac385, 0x2e46345886689f0, 0x4020b918a16b014, 0x1671942600344b, 0x5c0104bc050bb8d, 0x668b40ca14c01a2, 0x15e01a29a0285dc, 0xe0345b0650a700a, 0x68be18d16d19a29, 0x7e31a2dc3345400, 0x31c5440809f80a1, 0xc019016f1a02c2]) 23 (i - 664))) else (if Nat.blt i 742 then (unpack (packDigits [0xcd14000e302940, 0x52c631c504068b1, 0xf0c50b20cd14201, 0xca15401430062a5, 0x2ca31e50c068b80, 0xc080c098a57e314, 0x45870042ea34055, 0x2601d640024c480, 0x6ad200d1960153, 0x1be02137a0416e8, 0x834270c682e08c5, 0x54e498a5c731038, 0xd631ab9e62b730c, 0x935769258ec1905, 0xefb101dd4a13b8]) 23 (i - 703)) else (unpack (packDigits [0x24d1e77a23ccc42, 0x318034628038c4, 0x2d268c7b1018e02, 0x718d49a31a9346, 0x322040634068c58, 0x68c5004192620, 0x758b00832ac4065, 0x4034167866acb8c, 0x668d1b101a249a3, 0x19c31a334340660, 0x6328665268ceb10, 0x68cd8cd19949a33, 0x9f62033031c6646, 0x934668638cc8c71, 0xcd8c719f620342]) 23 (i - 742)))) else (if Nat.blt i 859 then (if Nat.blt i 820 then (unpack (packDigits [0x8c75a119ab3831d, 0x534a00867c66ace, 0xa806cd480d5a601, 0xc79ae18eb5a3146, 0xb6432a6c063ed78, 0x8c52da1881b319a, 0xd5b649636a63668, 0x72c386e126cdba4, 0x650d418d1a700e3, 0x1b11a03586286ac, 0xe01c66c650ce18d, 0x50d098a5b118f34, 0xac0143500286ac0, 0x40650038c60041, 0xc68041bc620376]) 23 (i - 781)) else (unpack (packDigits [0x3101bb01a31c010, 0x3809346fc068de, 0x94050d618a1b84a, 0xd1910083849346, 0x37e0346a8050d48, 0xc038e324d1c531a, 0x1ad0143580286a, 0x946346b8068e425, 0xc68d780d1cb6203, 0x19701439cc40734, 0x464c740c80d8010, 0x38eabd31d44a03a, 0x9900e3a2c406600, 0x6346c4068cd0071, 0xcd80a1d16203a6]) 23 (i - 820))) else (if Nat.blt i 898 then (unpack (packDigits [0x80a1d3320338034, 0x433c02a744c80ce, 0x5d880e818a9ca31, 0xa9d131533e02a7, 0xba462a6cc068d00, 0x4068ebb101d949a, 0x1b40143a662868, 0x9a628688068eda5, 0x50ec9905d4314b, 0x1de49a38a3346d4, 0x401263c022c4002, 0x6ad180a99500eb2, 0xc218a3c00366f00, 0x629720c40f10cd9, 0xea98adce315396]) 23 (i - 859)) else (unpack (packDigits [0x24d9db4963ae635, 0x43c2028795870f2, 0x8c650f198a1e101, 0xcd1b80203800347, 0x372040779268e30, 0x52f78075e9004, 0xda2001abf00347d, 0x840418b80811200, 0x63b230c724318a4, 0x65d194cb031e958, 0x4341990681308cd, 0x9d3b1906733104e, 0x7d4a0cf692c9e0c, 0x94ea0d29b3fa532, 0x143b1068561c508]) 23 (i - 898))))) else (if Nat.blt i 1093 then (if Nat.blt i 1015 then (if Nat.blt i 976 then (unpack (packDigits [0x3d3a8a7a6510c4e, 0xa3d4010a464a148, 0xb9880f69901ec01, 0xa1eb0083d63347, 0x3e43407c4080f80, 0x4080f80071f37a6, 0x21f77a63ec3407d, 0x120117ec020fc80, 0x6290780d20b0094, 0x615310426335844, 0x6641860c810b18d, 0x810ea4b21c32143, 0xfa19a43ef448798, 0x3297f8628fe0021, 0x1020cd60119a3fe]) 23 (i - 937)) else (unpack (packDigits [0xa4d20631040a336, 0xa3fa03482187103, 0x8628fe80220049, 0xcd20049a40692c8, 0x414640800653010, 0x46690719020c19a, 0xd20c014c1a32883, 0x2434083403b080c, 0x510a19020c01a4, 0x1ff0083fc010834, 0x40088000210bb10, 0x25050046010083f, 0x1218a4200288380, 0xc38864c410a0ca6, 0x1018c7202008434]) 23 (i - 976))) else (if Nat.blt i 1054 then (unpack (packDigits [0x804217620408010, 0x843264081802102, 0x200390b98d60700, 0x902234a644231c8, 0x44a010888639111, 0x188115193229020, 0xd2261a045af4c8b, 0x4e33489cc511424, 0x2115a4d2260084, 0x22b32045001089c, 0x40128c002117802, 0x291a00a63300ec6, 0x381a146c3368d46, 0x6408e8c6d1c9882, 0x11ea4b23c320c76]) 23 (i - 1015)) else (unpack (packDigits [0xb0e23e4a1458935, 0x4c62334905e891f, 0xdc651138c762831, 0x8a63100846e3288, 0x3e201c901269159, 0xc068fc80a1f5014, 0x72456204886408b, 0xf60287a8010fd00, 0x691280aa21014b, 0x64931048e3148c0, 0x641930c812518d, 0x6b2924b2513214a, 0x557a24a8c4094d2, 0x10920680fe0072, 0xff80a1fe00e3fa]) 23 (i - 1054)))) else (if Nat.blt i 1171 then (if Nat.blt i 1132 then (unpack (packDigits [0x802200014496c40, 0xf44401d804038f5, 0x206291880a22600, 0xe24e314c9a6209, 0x40602889c05127b, 0x403925b10204014, 0x22801a49a64081, 0x9663581c0512719, 0x2990480d20801a4, 0x20b01a41402895d, 0x694c964c8119010, 0x810600a25c7a64b, 0xe01441a01c968c, 0x3348cc0812d18d2, 0x1303d325f1a04bc]) 23 (i - 1093)) else (unpack (packDigits [0xd025e194468040, 0x8bd800898de9931, 0x3c050fb0075f200, 0xcd66518a45202a8, 0x4ce6209986852c8, 0xcc833519026831b, 0xa6d49b4d892c9a, 0xe2f449bd8713725, 0x653080072693144, 0x27019a4d2628968, 0x20289886692f8ca, 0x99328cd23501a42, 0x1200e4eac4c9d0c, 0x94c9646810980d2, 0x12d0cd2140144ee]) 23 (i - 1132))) else (if Nat.blt i 1210 then (unpack (packDigits [0xa5026619a470034, 0xa42a0289e98813c, 0x9c669248c723901, 0xc721601a4f8c4c9, 0x42e0349f9e99250, 0x50f680224b18e, 0xd22a01544602986, 0x9831c9106291d80, 0x6692d8c7a5718ec, 0x27731ace86209a8, 0x4f44a0526b4024b, 0x391580d24d18e50, 0x4f3144340349386, 0x31c8f00810d80d2, 0x13f3d326b1a04a0]) 23 (i - 1171)) else (unpack (packDigits [0x80d25118e438028, 0x64d83349486391e, 0xb0081433132804a, 0xd2814a64a631c8, 0x4f26409b86691f0, 0xc03af7002289620, 0xda1e01a3ee0297c, 0xa831c9146291680, 0x66b300ca65c18f4, 0x28b3214ea62098c, 0xcc389f92833e24b, 0x69473d128d62150, 0x8f19a518634a312, 0x40a258813d1902, 0x92a8ca24102643e, 0x9c469]) 23 (i - 1210))))))) 6 13 7
def m24895223root := rootAt 24895223 2137316 m24895223stock 8 658 m24895223bounds m24895223forest m24895223links
def m24895223node := nodeAt 24895223 2137316 m24895223stock 8 658 m24895223bounds m24895223forest m24895223links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223roots_0 : treeBlock 0 256 m24895223root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223roots_256 : treeBlock 256 256 m24895223root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223roots : treeBlock 0 512 m24895223root = true := (@treeBlock_merge 0 256 256 m24895223root m24895223roots_0 m24895223roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_0 : treeBlock 0 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_10 : treeBlock 10 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_20 : treeBlock 20 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_30 : treeBlock 30 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_41 : treeBlock 41 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_51 : treeBlock 51 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_61 : treeBlock 61 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_71 : treeBlock 71 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_82 : treeBlock 82 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_92 : treeBlock 92 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_102 : treeBlock 102 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_112 : treeBlock 112 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_123 : treeBlock 123 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_133 : treeBlock 133 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_143 : treeBlock 143 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_153 : treeBlock 153 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_164 : treeBlock 164 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_174 : treeBlock 174 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_184 : treeBlock 184 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_194 : treeBlock 194 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_205 : treeBlock 205 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_215 : treeBlock 215 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_225 : treeBlock 225 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_235 : treeBlock 235 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_246 : treeBlock 246 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_256 : treeBlock 256 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_266 : treeBlock 266 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_276 : treeBlock 276 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_287 : treeBlock 287 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_297 : treeBlock 297 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_308 : treeBlock 308 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_318 : treeBlock 318 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_329 : treeBlock 329 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_339 : treeBlock 339 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_349 : treeBlock 349 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_359 : treeBlock 359 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_370 : treeBlock 370 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_380 : treeBlock 380 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_390 : treeBlock 390 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_400 : treeBlock 400 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_411 : treeBlock 411 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_421 : treeBlock 421 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_431 : treeBlock 431 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_441 : treeBlock 441 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_452 : treeBlock 452 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_462 : treeBlock 462 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_472 : treeBlock 472 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_482 : treeBlock 482 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_493 : treeBlock 493 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_503 : treeBlock 503 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_513 : treeBlock 513 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_523 : treeBlock 523 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_534 : treeBlock 534 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_544 : treeBlock 544 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_554 : treeBlock 554 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_564 : treeBlock 564 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_575 : treeBlock 575 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_585 : treeBlock 585 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_595 : treeBlock 595 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_605 : treeBlock 605 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_616 : treeBlock 616 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_626 : treeBlock 626 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_637 : treeBlock 637 10 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_647 : treeBlock 647 11 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes : treeBlock 0 658 m24895223node = true := (@treeBlock_merge 0 329 329 m24895223node (@treeBlock_merge 0 164 165 m24895223node (@treeBlock_merge 0 82 82 m24895223node (@treeBlock_merge 0 41 41 m24895223node (@treeBlock_merge 0 20 21 m24895223node (@treeBlock_merge 0 10 10 m24895223node m24895223nodes_0 m24895223nodes_10) (@treeBlock_merge 20 10 11 m24895223node m24895223nodes_20 m24895223nodes_30)) (@treeBlock_merge 41 20 21 m24895223node (@treeBlock_merge 41 10 10 m24895223node m24895223nodes_41 m24895223nodes_51) (@treeBlock_merge 61 10 11 m24895223node m24895223nodes_61 m24895223nodes_71))) (@treeBlock_merge 82 41 41 m24895223node (@treeBlock_merge 82 20 21 m24895223node (@treeBlock_merge 82 10 10 m24895223node m24895223nodes_82 m24895223nodes_92) (@treeBlock_merge 102 10 11 m24895223node m24895223nodes_102 m24895223nodes_112)) (@treeBlock_merge 123 20 21 m24895223node (@treeBlock_merge 123 10 10 m24895223node m24895223nodes_123 m24895223nodes_133) (@treeBlock_merge 143 10 11 m24895223node m24895223nodes_143 m24895223nodes_153)))) (@treeBlock_merge 164 82 83 m24895223node (@treeBlock_merge 164 41 41 m24895223node (@treeBlock_merge 164 20 21 m24895223node (@treeBlock_merge 164 10 10 m24895223node m24895223nodes_164 m24895223nodes_174) (@treeBlock_merge 184 10 11 m24895223node m24895223nodes_184 m24895223nodes_194)) (@treeBlock_merge 205 20 21 m24895223node (@treeBlock_merge 205 10 10 m24895223node m24895223nodes_205 m24895223nodes_215) (@treeBlock_merge 225 10 11 m24895223node m24895223nodes_225 m24895223nodes_235))) (@treeBlock_merge 246 41 42 m24895223node (@treeBlock_merge 246 20 21 m24895223node (@treeBlock_merge 246 10 10 m24895223node m24895223nodes_246 m24895223nodes_256) (@treeBlock_merge 266 10 11 m24895223node m24895223nodes_266 m24895223nodes_276)) (@treeBlock_merge 287 21 21 m24895223node (@treeBlock_merge 287 10 11 m24895223node m24895223nodes_287 m24895223nodes_297) (@treeBlock_merge 308 10 11 m24895223node m24895223nodes_308 m24895223nodes_318))))) (@treeBlock_merge 329 164 165 m24895223node (@treeBlock_merge 329 82 82 m24895223node (@treeBlock_merge 329 41 41 m24895223node (@treeBlock_merge 329 20 21 m24895223node (@treeBlock_merge 329 10 10 m24895223node m24895223nodes_329 m24895223nodes_339) (@treeBlock_merge 349 10 11 m24895223node m24895223nodes_349 m24895223nodes_359)) (@treeBlock_merge 370 20 21 m24895223node (@treeBlock_merge 370 10 10 m24895223node m24895223nodes_370 m24895223nodes_380) (@treeBlock_merge 390 10 11 m24895223node m24895223nodes_390 m24895223nodes_400))) (@treeBlock_merge 411 41 41 m24895223node (@treeBlock_merge 411 20 21 m24895223node (@treeBlock_merge 411 10 10 m24895223node m24895223nodes_411 m24895223nodes_421) (@treeBlock_merge 431 10 11 m24895223node m24895223nodes_431 m24895223nodes_441)) (@treeBlock_merge 452 20 21 m24895223node (@treeBlock_merge 452 10 10 m24895223node m24895223nodes_452 m24895223nodes_462) (@treeBlock_merge 472 10 11 m24895223node m24895223nodes_472 m24895223nodes_482)))) (@treeBlock_merge 493 82 83 m24895223node (@treeBlock_merge 493 41 41 m24895223node (@treeBlock_merge 493 20 21 m24895223node (@treeBlock_merge 493 10 10 m24895223node m24895223nodes_493 m24895223nodes_503) (@treeBlock_merge 513 10 11 m24895223node m24895223nodes_513 m24895223nodes_523)) (@treeBlock_merge 534 20 21 m24895223node (@treeBlock_merge 534 10 10 m24895223node m24895223nodes_534 m24895223nodes_544) (@treeBlock_merge 554 10 11 m24895223node m24895223nodes_554 m24895223nodes_564))) (@treeBlock_merge 575 41 42 m24895223node (@treeBlock_merge 575 20 21 m24895223node (@treeBlock_merge 575 10 10 m24895223node m24895223nodes_575 m24895223nodes_585) (@treeBlock_merge 595 10 11 m24895223node m24895223nodes_595 m24895223nodes_605)) (@treeBlock_merge 616 21 21 m24895223node (@treeBlock_merge 616 10 11 m24895223node m24895223nodes_616 m24895223nodes_626) (@treeBlock_merge 637 10 11 m24895223node m24895223nodes_637 m24895223nodes_647))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223lower : Lower 24895223 m24895223stock 2137316 9 :=
  checkedBound (bounds := m24895223bounds) (count := 658) (fuel := 8) (forest := m24895223forest) (links := m24895223links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20565619lower) m22730421lower) m23812822lower) m777975lower) m24141559lower) m24895200lower) m7576807lower) m24871671lower) m24894487lower) (by decide +kernel) m24895223roots m24895223nodes
def m32538623stock : List Nat := [31, 992, 31744, 1049633, 2099266, 4198532, 8397064, 16794128, 32505856]
def m32538623fact : Nat × List Nat × Nat × Nat := (32538623, m32538623stock, 8, 10493156)
def m32538623bounds : BoundsList := [m32537631fact]
def m32538623forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32538623links : LinksFn := fun _ _ => none
def m32538623root := rootAt 32538623 10493156 m32538623stock 7 0 m32538623bounds m32538623forest m32538623links
def m32538623node := nodeAt 32538623 10493156 m32538623stock 7 0 m32538623bounds m32538623forest m32538623links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots_0 : treeBlock 0 256 m32538623root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots_256 : treeBlock 256 256 m32538623root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots : treeBlock 0 512 m32538623root = true := (@treeBlock_merge 0 256 256 m32538623root m32538623roots_0 m32538623roots_256)
theorem m32538623nodes : treeBlock 0 0 m32538623node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623lower : Lower 32538623 m32538623stock 10493156 8 :=
  checkedBound (bounds := m32538623bounds) (count := 0) (fuel := 7) (forest := m32538623forest) (links := m32538623links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m32537631lower) (by decide +kernel) m32538623roots m32538623nodes
def m1048575stock : List Nat := [31, 992, 31744, 33825, 67650, 135300, 270600, 541200, 1015808]
def m1048575fact : Nat × List Nat × Nat × Nat := (1048575, m1048575stock, 8, 302308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1048575lower : Lower 1048575 m1048575stock 302308 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28394c418801, 0x945f0a5294a39ac, 0x13]) 5 i.val)) m32538623lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m29224800stock : List Nat := [864, 27648, 884736, 1082400, 2164800, 8659200, 17318400, 28311552]
def m29224800fact : Nat × List Nat × Nat × Nat := (29224800, m29224800stock, 7, 10783840)
def m29224800bounds : BoundsList := [m29223936fact]
def m29224800forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m29224800links : LinksFn := fun _ _ => none
def m29224800root := rootAt 29224800 10783840 m29224800stock 6 0 m29224800bounds m29224800forest m29224800links
def m29224800node := nodeAt 29224800 10783840 m29224800stock 6 0 m29224800bounds m29224800forest m29224800links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224800roots_0 : treeBlock 0 256 m29224800root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224800roots : treeBlock 0 256 m29224800root = true := m29224800roots_0
theorem m29224800nodes : treeBlock 0 0 m29224800node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224800lower : Lower 29224800 m29224800stock 10783840 7 :=
  checkedBound (bounds := m29224800bounds) (count := 0) (fuel := 6) (forest := m29224800forest) (links := m29224800links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m29223936lower) (by decide +kernel) m29224800roots m29224800nodes
def m29224827stock : List Nat := [27, 864, 27648, 884736, 1082401, 2164802, 8659208, 17318416, 28311552]
def m29224827fact : Nat × List Nat × Nat × Nat := (29224827, m29224827stock, 8, 10783840)
def m29224827bounds : BoundsList := [m29224800fact, m29223963fact]
def m29224827forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m29224827links : LinksFn := fun _ _ => none
def m29224827root := rootAt 29224827 10783840 m29224827stock 7 0 m29224827bounds m29224827forest m29224827links
def m29224827node := nodeAt 29224827 10783840 m29224827stock 7 0 m29224827bounds m29224827forest m29224827links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827roots_0 : treeBlock 0 256 m29224827root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827roots_256 : treeBlock 256 256 m29224827root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827roots : treeBlock 0 512 m29224827root = true := (@treeBlock_merge 0 256 256 m29224827root m29224827roots_0 m29224827roots_256)
theorem m29224827nodes : treeBlock 0 0 m29224827node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827lower : Lower 29224827 m29224827stock 10783840 8 :=
  checkedBound (bounds := m29224827bounds) (count := 0) (fuel := 7) (forest := m29224827forest) (links := m29224827links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m29223963lower) m29224800lower) (by decide +kernel) m29224827roots m29224827nodes
def m14057901stock : List Nat := [13, 416, 425984, 1081377, 4325508, 8651016, 13631488]
def m14057901fact : Nat × List Nat × Nat × Nat := (14057901, m14057901stock, 8, 8683684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057901lower : Lower 14057901 m14057901stock 8683684 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x284210842118801, 0x945e10ded408507, 0x1]) 5 i.val)) m15153166lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15139278stock : List Nat := [14, 448, 458752, 2162754, 4325508, 8651016, 14680064]
def m15139278fact : Nat × List Nat × Nat × Nat := (15139278, m15139278stock, 8, 10748100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139278lower : Lower 15139278 m15139278stock 10748100 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x300000000018820, 0xbdaa004a3000107]) 5 i.val)) m15153166lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m1016831stock : List Nat := [31, 992, 32801, 65602, 131204, 262408, 524816, 1015808]
def m1016831fact : Nat × List Nat × Nat × Nat := (1016831, m1016831stock, 8, 295140)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1016831lower : Lower 1016831 m1016831stock 295140 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2994a5294418801, 0x945f05294a52507, 0x13]) 5 i.val)) m32537631lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m32506879stock : List Nat := [31, 992, 1048609, 2097218, 4194436, 8388872, 16777744, 32505856]
def m32506879fact : Nat × List Nat × Nat × Nat := (32506879, m32506879stock, 8, 10485988)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32506879lower : Lower 32506879 m32506879stock 10485988 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3154a5294418820, 0xbdab45294a52507, 0x18]) 5 i.val)) m32537631lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33554431stock : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def m33554431fact : Nat × List Nat × Nat × Nat := (33554431, m33554431stock, 11, 10788068)
def m33554431bounds : BoundsList := [m33553439fact, m33522687fact, m16236015fact, m33554400fact, m32472030fact, m31389629fact, m24895223fact, m32538623fact, m1048575fact, m29224827fact, m14057901fact, m15139278fact, m1016831fact, m32506879fact, m33522656fact, m24871671fact]
def m33554431forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 259 then (if Nat.blt i 129 then (if Nat.blt i 64 then (if Nat.blt i 32 then (unpack (packDigits [0x8008024008be400, 0x181040301500602, 0x950060340180840, 0x286840198d0081, 0x98800331a014335, 0x101e64100cc5201, 0xd28008990c034a, 0x5080349a80692c0, 0x82e04c009e8801a, 0xc0540ba5081800e, 0xd01b18e03632a05, 0x2e634078c540b98, 0x4960]) 23 i) else (unpack (packDigits [0xe0092840ba4d417, 0x1a500231a004604, 0x9b00432900929c1, 0xa869c010d34021, 0x18a02c31b004340, 0x5e64e00928016, 0x928018a4d8024a, 0x13802620804c380, 0x6e0360064a0013, 0x803a1ba4d038004, 0x3c0270740280e, 0x7434e0e8c801e01, 0x4a70]) 23 (i - 32))) else (if Nat.blt i 96 then (unpack (packDigits [0xc1080521bb1003a, 0x101004402708404, 0x2686ec4e10869c2, 0x12809c1bb100480, 0xa5004a49a094640, 0x609c34c13809e1b, 0x44650288cd8374a, 0x900541a706e9401, 0x6e9401512682a1, 0xd29c1ba5005831b, 0xe05c62006ec380d, 0x6ec410dde882e30, 0x6270]) 23 (i - 64)) else (unpack (packDigits [0x818808000c94037, 0x180406400f0c600, 0x1b0c601c1980543, 0x18c63c318ca0680, 0x98d8633100c632a, 0xe8c4c3818d25831, 0xc80543880a07000, 0xca07401b0e201c1, 0x8e232a1c4628388, 0x4c6c3898807119a, 0xa87061c0e292c1c, 0xe00341f80843800, 0xcd8701950]) 23 (i - 96)))) else (if Nat.blt i 194 then (if Nat.blt i 161 then (unpack (packDigits [0x420c684380ca081, 0x818a4703100e063, 0x208e06361c0c543, 0x1c12843824b0703, 0xa4627a20e0c38, 0x111e02823c06c47, 0x4c0804731088f32, 0xc789300e12802a2, 0x12662024c654498, 0xc66c4701088e496, 0xd09d1a111c32826, 0x1c636238c544718, 0x4961]) 23 (i - 129)) else (unpack (packDigits [0x823926a5125088e, 0x13d108e62191cc3, 0x8e15004c29c0563, 0x2ac06e3118a0a71, 0x138ab01415804c, 0x71563342ad28057, 0xad89c55b100b14a, 0xca8b50208c4f4e2, 0x1703362d46385b0, 0x4c6c5a98a8b5194, 0xe0b54a116a92c2d, 0x8001e2fc0843130, 0xcd0c00081]) 23 (i - 161))) else (if Nat.blt i 226 then (unpack (packDigits [0x83100386180a8bf, 0xf8c78bf19a18602, 0x1a1903343206545, 0x330c685f9880bf3, 0xa4b0cc31019802a, 0x617e6422fcc6a5f, 0x500863124d4bf49, 0x104d44a01a83403, 0x1b231c360654313, 0x6546c30e0d9496, 0x8d83211b033636, 0xc4f443618706c25, 0x19b0]) 23 (i - 194)) else (unpack (packDigits [0x4390650710c78e2, 0x20ca0e619b1c831, 0x961c8636390c407, 0x3886547130e0e44, 0x18a4e23101c4336, 0x61c49343c0c8471, 0x898847130e0e249, 0x108f61a10c4f443, 0x1ec31e3d86507b8, 0x8c407b0cd0fa195, 0xb0fd3101fa6343d, 0xec6353d98707ea4, 0x24b0f63211]) 23 (i - 226))))) else (if Nat.blt i 388 then (if Nat.blt i 323 then (if Nat.blt i 291 then (unpack (packDigits [0xa414c54313d10f6, 0x13d110561c20a32, 0x10212336424c6c3, 0x434c848498a5093, 0xa50909496212634, 0x60c4f4442587084, 0x89e8889a4b11349, 0xd09174a10c49371, 0x22e93545d2588b8, 0x587031250c627a2, 0xc6261c8c4f4447, 0x4404e005e883131, 0x42]) 23 (i - 259)) else (unpack (packDigits [0x849403a9100d123, 0x281012501a24c02, 0x14a440424a46809, 0x4b46809581012b0, 0x792f020244042, 0xb25e3284c002098, 0xd463c978d093301, 0x8a52f31025e3284, 0x274041488c84979, 0x80689e0139224a7, 0xd13e18e27c32a48, 0x840425046809118, 0x1a12]) 23 (i - 291))) else (if Nat.blt i 355 then (unpack (packDigits [0x851463ca0810d41, 0x98a54131028232, 0xa7244f44504c84a, 0x488c68a618a9221, 0xc500149aa4492c, 0xa2a231c544654a8, 0x40c68aa0d095031, 0x4b15031a2ac62a5, 0x2a094254126aa82, 0x4668ae0ca4017a2, 0xd15f1a12ba02a57, 0xba641574c40ae98, 0x4962]) 23 (i - 323)) else (unpack (packDigits [0x6571e88aea5095d, 0x40139671a72b833, 0x8a2d434059c068b, 0x5a8c84b518816a1, 0xa4b1673102cec38, 0xb2b894e59d282b3, 0xd4c9cae25017331, 0x905753102ea34e5, 0x2ea9405d5258ba9, 0x129cbe24b15c928, 0x355c49b2b893557, 0x494f57189cc025, 0x30e15c6263]) 23 (i - 355)))) else (if Nat.blt i 453 then (if Nat.blt i 420 then (unpack (packDigits [0xe61989cae31055c, 0xe313d5c92830c04, 0x1b3163350064a0a, 0x63009cc601318c0, 0x8d318b4a731834e, 0x632262a644084c8, 0x5409cca8d398b49, 0xd399832731692c6, 0x330940661258cc0, 0xd870c5a4d98b928, 0x419f02733ec4e62, 0x325062d89ec5c9, 0x19b8]) 23 (i - 388)) else (unpack (packDigits [0xa690c50d28d61a4, 0x22531a71a634e35, 0x2d348934690cb4d, 0x6b869a00bd69a46, 0x18a1b031b35c04e, 0x3669366b9280d8, 0xb9882d730e1ae4a, 0x139b81a7002c4e6, 0x37632a6e0c68dc8, 0xc80dd98d1bb18e, 0xb1b831a37e62a6e, 0x869406e126adc24, 0xcd9c301b3]) 23 (i - 420))) else (if Nat.blt i 485 then (unpack (packDigits [0xe6e1282dc30e1c3, 0x50169c91a780294, 0xa6394940728680e, 0x739258e71931c94, 0xb0e1c97a239c94e, 0x23a604274d898e4, 0x58b4e4b135c97a, 0xd11d93143b06360, 0x3b064076cc6cec3, 0x1e88ee80d9dd4a0, 0x41d86273b094e76, 0xc834e78cc9c00c9, 0x31a3]) 23 (i - 453)) else (unpack (packDigits [0xa78c69ef19939e4, 0x1a4b1e331a3d062, 0x213d894078d26af, 0x78de88f630e1ec0, 0xc941e34a73c6941, 0x3e86367cd26c00, 0xd806cfb2501f332, 0xe0019283e6f447, 0x3f8c410064a0fd3, 0xd89c00c941fc021, 0x3dff020c0004e7f, 0x32507fcc9cff8d, 0x4940016278]) 23 (i - 485)))))) i; (w &&& 1023, w >>> 10)
def m33554431links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 259 then (if Nat.blt i 129 then (if Nat.blt i 64 then (if Nat.blt i 32 then (unpack (packDigits [0x44d028e00330001, 0x5e105e005e00, 0x6230620060106, 0x68006800680068, 0x6e006a206a00681, 0x40070206e106e00, 0x8400821074707, 0x88008800842084, 0x8c00882]) 16 i) else (unpack (packDigits [0x923090108c208c0, 0x810980098009800, 0x10a0209e109a209, 0xb020ae10a640a4, 0xc410be30bc10b44, 0x810d230ca40c620, 0x60fc00fa10db00d, 0x10c0108210800fc, 0x10c110c0]) 16 (i - 32))) else (if Nat.blt i 96 then (unpack (packDigits [0x1a01105110010e1, 0xe011c111c011a11, 0x1243124011e311, 0x12a512a012a012a, 0x3e013a213811342, 0xa014a013e613e01, 0x514e014a214a014, 0x16601587158014e, 0x16621660]) 16 (i - 64)) else (unpack (packDigits [0x9ca171616e116a2, 0x401b211b201b011, 0x11b611b601b411b, 0x1bc01ba11ba01b8, 0xee11dc91bd01bc0, 0x201f201f011f001, 0x11f401f401f211f, 0x1f601f601f601f4, 0x1fc01fa11f62]) 16 (i - 96)))) else (if Nat.blt i 194 then (if Nat.blt i 161 then (unpack (packDigits [0x81202320011fc2, 0xc220c020c020a12, 0x121222120210120, 0x234421ad2181216, 0x3e523e023e023c1, 0xa124a024a024812, 0x424c124c024c024, 0x25e125a2256224e, 0x26232601]) 16 (i - 129)) else (unpack (packDigits [0x742274026c42682, 0x6127e427c127822, 0x128a82881288028, 0x2a0029c229c029a, 0xaa12aa02a622a03, 0x802c612b0b2ac22, 0x22d022ce12c832c, 0x2d812d802d802d4, 0x2f402f022dab]) 16 (i - 161))) else (if Nat.blt i 226 then (unpack (packDigits [0xfa02f812f422f40, 0x412fe32fc12fa12, 0x30653060306030, 0x310131003100310, 0x168314131213120, 0xb32c232a132623, 0x35003500346533, 0x352035013500350, 0x35413521]) 16 (i - 194)) else (unpack (packDigits [0x8e0378b37803571, 0x213920392038e23, 0x39403940394039, 0x396339603941394, 0xa0239e139e039c1, 0x803c613a703a413, 0x3cc13c823c803c, 0x3e003e003ce93ce, 0x3e003e003e00]) 16 (i - 226))))) else (if Nat.blt i 389 then (if Nat.blt i 324 then (if Nat.blt i 291 then (unpack (packDigits [0xfa03e4b3e213e01, 0x3ff13fc13fa13, 0x142244220420142, 0x432142c342c042a, 0x480448043694341, 0x82466144cd44824, 0xb4784474246c446, 0x49a849624960480, 0x4bee4aaa]) 16 (i - 259)) else (unpack (packDigits [0xe414dc44dc04da1, 0xc04e634e604e604, 0x4f224f204ec34e, 0x508050424f674f6, 0xa250a050815080, 0x2150e250e050e05, 0x51a151a0514351, 0x5241522151c351c, 0x54205401526d]) 16 (i - 291))) else (if Nat.blt i 356 then (unpack (packDigits [0x480548054615422, 0xa154a054a054815, 0x45582554254c454, 0x57e15783564a55c, 0x883586158035800, 0x62590358e158e05, 0x5c2959d359a159, 0x5dc15da15d435d4, 0x5e015de1]) 16 (i - 324)) else (unpack (packDigits [0xeeb5e835e615e22, 0x806069606060415, 0x161806180618061, 0x61e161c161a1618, 0x401628c62616203, 0x836461644164216, 0x265c0650664e164, 0x66a16624660165c, 0x6744672166c3]) 16 (i - 356)))) else (if Nat.blt i 454 then (if Nat.blt i 421 then (unpack (packDigits [0x9206920682867c3, 0x4569cc696369226, 0x6be06be06be06b, 0x6c816c806be56be, 0xd606d606cc56ca1, 0x826e806e616d686, 0x56f056ec26ec06e, 0x7041704070406fa, 0x70ab7062]) 16 (i - 389)) else (unpack (packDigits [0x30172a372817204, 0xa17362732273207, 0x4754173eb73c173, 0x7645762175e2756, 0x7c27744770276e1, 0x8579807961780b7, 0x47a817a617a2279, 0x7b847b427b217aa, 0x7ca17ca07c05]) 16 (i - 421))) else (if Nat.blt i 486 then (unpack (packDigits [0xdb07d627ce47cc1, 0x60806080417fa57, 0x181e181c1806b80, 0x830082658222820, 0x40d836583038300, 0xe086a2868185a78, 0x28800880086e986, 0x88d388638841880, 0x8ba18b24]) 16 (i - 454)) else (unpack (packDigits [0xca18c438be38bc1, 0xc08da98d438cc48, 0x28f038ee18ec18e, 0x9202906d8fa68f6, 0x360936092499240, 0x2c950193ca93639, 0x5974c96e396a295, 0x99829961996098c, 0x9bca9a6b99c5]) 16 (i - 486)))))) (fun i : Nat => if Nat.blt i 628 then (if Nat.blt i 314 then (if Nat.blt i 157 then (if Nat.blt i 78 then (if Nat.blt i 39 then (unpack (packDigits [0xd8010090002f9, 0xa24204e1840801b, 0x2866aad8ca54f18, 0xd39ad1a6b463376, 0x3ae63672069edb8, 0x5870f924d9e2327, 0x3dfe6273f6c417e, 0x40288164a10231, 0x652110138160260, 0x8281a684e336098, 0xc64e0acc6c148d3, 0x821930e03049b05, 0x35928068c4e0cd8, 0x420100820180a8, 0x48d080719500a]) 23 i) else (unpack (packDigits [0x19040d314818620, 0xa82492c040c8607, 0x55e880a25081349, 0xd00831a00c0340, 0x1663402866a030, 0x5280050d000f4a1, 0xd40b19a01032804, 0x3202a05c03a0898, 0x2580e98a81a1950, 0x8214a104093507d, 0x863406c6380c250, 0x500f18d01b18e03, 0x1800e83c6280706, 0x94e091280118d00, 0x180701702604a]) 23 (i - 39))) else (if Nat.blt i 117 then (unpack (packDigits [0x80700401403204c, 0xe00c0100a868002, 0xb0c500d01300700, 0x701b02005a9400, 0x1201c070080040, 0xd280150d0023020, 0xa01d02601601c0b, 0x3c0400c52801618, 0x500f8130120140, 0x2d31a04004c04c, 0x804005005018a4d, 0x100a80d02f32004, 0x4101487201d0dc0, 0x4e11c09a1380d4, 0x280cd84d027892]) 23 (i - 78)) else (unpack (packDigits [0xa5385731b0a634e, 0x8b6c401698702c, 0x824a02fb1385e62, 0xd03a0140709341, 0x7c34e0ec09c018, 0x802031003f4a7, 0x3c02007a6400f, 0x8404c0e80381e81, 0x89c228d38430270, 0x44020088040119, 0xc400640682100a, 0x8025a4d04a32009, 0x4301407601c1312, 0x95813d298270d30, 0x82200703c00808c, 0xf403]) 23 (i - 117)))) else (if Nat.blt i 235 then (if Nat.blt i 196 then (unpack (packDigits [0x44524a00a2328, 0x9c04111403a1f, 0x592802aa4d05432, 0x74584a00a23281, 0x89e0411280801f8, 0x102a0d0046026, 0x84802088001d0e, 0xb8c381546842581, 0xc68290cd05d7a20, 0x561a0098040160, 0xe01d1880102ebd3, 0x6e5300ac8d0148d, 0xbe0211680412a80, 0x33635c65469810c, 0x8218a8f51a11c2]) 23 (i - 157)) else (unpack (packDigits [0xa4d512496210636, 0x1a2c94245526e2d, 0x798728e30e11b4a, 0x79207a223ec434, 0xce036194054318, 0xcc40350ca86918f, 0xb06c31b0706291a, 0xc80101b987036a4, 0x20340ca06600e0, 0x680140cc01c190, 0xa0421f00543800a, 0x84400cd87f1950f, 0x853149086202086, 0x64121cc6c4318a8, 0x2024d489496110]) 23 (i - 196))) else (if Nat.blt i 274 then (unpack (packDigits [0x3d108b61c114942, 0xa0e60361c405446, 0xdc66a3b0ca87518, 0x4b07931b0f06201, 0xe401c1ed8703d2, 0x5039007074194, 0xd0793200fc0341d, 0x23281c40383a0c, 0x68398070720081, 0x7401a1066341f8, 0x23281d80383a807, 0x683c81007701410, 0x7b01a0f402820c6, 0x4023806c380070, 0x4d0cd899021124]) 23 (i - 235)) else (unpack (packDigits [0x98d89e315138342, 0xc1429422812584f, 0x95e8852310ca361, 0x9087619a11e0282, 0xe401c245884481, 0x86544a8c7893015, 0x709849612e62025, 0x229412500384a00, 0x804780a0710081, 0x7201413632824c, 0xa6341cc0204a00d, 0x684a81007400813, 0x9b19412c0401d80, 0x1c25c0803c0070, 0xa4e8cd0900150f2, 0x28926]) 23 (i - 274))))) else (if Nat.blt i 471 then (if Nat.blt i 392 then (if Nat.blt i 353 then (unpack (packDigits [0x8130980200f401c, 0xe0f602828928048, 0xa4c505381307c00, 0x100a818e10c6342, 0x15604c238050540, 0xcc80578cd0ad027, 0x38b262716094e21, 0x2064c2b005059bd, 0x80478070ae4a01, 0x900261023282b0, 0x20282b808058b10, 0x544900a0b14a012, 0xb519515603629c0, 0x6362e4c545b8cd8, 0x2424d4bb496174]) 23 (i - 314)) else (unpack (packDigits [0xc70bd61c178942, 0x415802824c0385b, 0xa00384a0040b819, 0xca09600e16c31c2, 0x17e01e2600505c0, 0xc654630c78c2015, 0xd04b31499462031, 0xa064233cc6a6598, 0x206924d4d14961, 0xc300e182334300, 0x8010310050628cd, 0x68618070c000818, 0xc40081926343206, 0x31e330054628078, 0x6724b0cd310190]) 23 (i - 353))) else (if Nat.blt i 431 then (unpack (packDigits [0x8ca0cd31a18201c, 0xb1320281f403864, 0x552806a0d00ad01, 0x134d662094294c3, 0x93a6401f802059b, 0x92985700d0b14a0, 0x47f0088c600828, 0xb031c2fc0845a81, 0xc846e0cd8db1951, 0xdf61c1bc942374, 0xc035190010703d1, 0x706ca4b0c001b16, 0xd918e1820343698, 0x111940106d18a0, 0x5780a49a00e900]) 23 (i - 392)) else (unpack (packDigits [0xc78c202116e041, 0xb1d632a38c65071, 0xb8c52769880ec19, 0xe0f14961de6423, 0x1e8f443cd884793, 0x40524d804466004, 0x50c301b17003520, 0xce62039466c720c, 0x87074a4b0e831b1, 0xe61941880283a9, 0xa034390638730ca, 0x387824d0e518e18, 0xe81941ce3283986, 0x83a8c687818d0, 0xa4e0074820088ce, 0x35006]) 23 (i - 431)))) else (if Nat.blt i 549 then (if Nat.blt i 510 then (unpack (packDigits [0x8ca8f818f1ec042, 0xa0aa6293ecc407c, 0x78c828018d4fc31, 0x505024962026423, 0x1ee32840de8879a, 0x8650741900fa19a, 0xa8830088d000839, 0xf431e27406a7b80, 0x2587818a4fd3101, 0xfd31a1fec383f9, 0x201d1a40107f250, 0x845c81048601495, 0x51951b031c3180, 0xc383e0684710cd9, 0x6c8c71077a220c]) 23 (i - 471)) else (unpack (packDigits [0x80746a0041b4628, 0x117404121c06a4f, 0x8c6506e0c78c702, 0xd090919b1d632a3, 0x216629428c407c8, 0xd2848724b10c321, 0x71117a2220c3843, 0xca31c320068720c, 0x6688698d0fa19a1, 0xe81a0192034398, 0x46343a46508698d, 0x824480746b0041d, 0xed1951940422ec0, 0x92c428c547d8d08, 0x770cd1147a2226]) 23 (i - 510))) else (if Nat.blt i 588 then (unpack (packDigits [0x746c004216634, 0xa9960342c005645, 0xbc654508104d501, 0x8a9171a11f83343, 0x232935461258861, 0x40686600a11a7a2, 0x4a201a9fa33433, 0x1a6283c06805881, 0x807f9900ce1a02, 0x1001a01ba32833c, 0x601d1b40106f0d3, 0x845e8104a301491, 0x21a11be32a3440, 0x94244d2588318a9, 0x788cd11d7a2230]) 23 (i - 549)) else (unpack (packDigits [0xd4a4014a1c634, 0x69ac04134808059, 0x3cc68798d30b302, 0xa46e0042329404, 0x1c063629406a460, 0x528483a4d8f4321, 0x105d620a28c3844, 0x4801d4880108ebd, 0x829701012a014a, 0x93b02705204d4e4, 0x434e5006809e8ca, 0x6aa6a4b14b31529, 0x2301a0be94d5392, 0x4c49c0809280a1, 0x89300d1281a000a, 0x49803]) 23 (i - 588)))))) else (if Nat.blt i 942 then (if Nat.blt i 785 then (if Nat.blt i 706 then (if Nat.blt i 667 then (unpack (packDigits [0x80712902100c034, 0x82583404ac08092, 0xbc03c9681092600, 0x8813418f2640364, 0x986354dcc529b1, 0x465098004138321, 0xa1300082663424c, 0x6a31c4c40389a8c, 0x50938071330152, 0x13c01a27494e4ac, 0xe6344f863897810, 0x109880d13001a27, 0x2c00ea5001148c0, 0x424f006c1500d5, 0xa20c7943021a82]) 23 (i - 628)) else (unpack (packDigits [0x18d547314a8c620, 0x1292f44520c842b, 0xb4038948041421a, 0xd14518e28a3284, 0x27c31c4d0080990, 0x4068a618d1441a0, 0x13602028a3344d, 0x7e3284dc080a30d, 0x54a618a1471a02, 0x9220210c40340dc, 0xa62a54c684a80ca, 0x84ac24d5574962a, 0x6301a2b4f445652, 0x28548c68a88c70, 0x9180d0670140c8]) 23 (i - 667))) else (if Nat.blt i 745 then (unpack (packDigits [0x80d06800e2a8634, 0x42ac63454463834, 0x486501c00d06b01, 0xcd06c0142ac6285, 0x40101b8080aa0, 0x9c3781003901b, 0x396519b2b833449, 0xe864e5c8c6cb30d, 0x26cbea4d57b4962, 0x1814a7afe94d5f9, 0xac4e611882c1b0e, 0x54c4c94188627b0, 0x250210e00345740, 0x641580c40af0d09, 0xb1a509624962c2]) 23 (i - 706)) else (unpack (packDigits [0xd0730142c8f44, 0x40e801c57cc6893, 0xe00503b80d07501, 0x1015f19a0f20281, 0x60340e80503d8, 0x40681d80a87c020, 0x380502624e0401f, 0xdc6205a4680b381, 0x298b825056f4962, 0x96801a2e294e58d, 0xc0401f80501e007, 0x40b50c516802100, 0x6c3212be6405acc, 0x3405a8680b6b0e1, 0xb60cd03d0142d6, 0x1c02]) 23 (i - 745)))) else (if Nat.blt i 863 then (if Nat.blt i 824 then (unpack (packDigits [0x41734a00fe040, 0xa07c02a02402004, 0x786509401008201, 0x881751a72d23405, 0x2f092c5dcc82bb1, 0x4068bd4941794a0, 0xa0082d43404a, 0x602802c020b58d, 0x20b699315f1a01, 0x960194108034030, 0x894e5d8c9cb70d3, 0x804281000d0082f, 0x8802001c0102180, 0x1060189cb08cd0, 0xbb99301000801e]) 23 (i - 785)) else (unpack (packDigits [0x4011008304c4c, 0x72de34e22406809, 0x800980417832, 0xd0140082e66341, 0x2c634c61809c450, 0x9282be24b179320, 0x303f01a30f25060, 0x1804c054020b80d, 0x80c580d9641a01, 0x15c19425404e234, 0xe64e65069cc80d3, 0x9cceb0e19c49b32, 0xa2928342c4f6798, 0x4e630098ae8071, 0xc7a5398e1a731a]) 23 (i - 824))) else (if Nat.blt i 902 then (unpack (packDigits [0x81089201a31802a, 0xa32692c648c54c8, 0x340544b80a09501, 0x1392b0201320346, 0x31c02a659258ca8, 0x86389601009c01a, 0x19949633034e57, 0x5a03466e4a0cd25, 0x80af8c709d0142, 0xa001a32434c278, 0xc34e64c698b10ca, 0x9c5080d19932732, 0x9a3202c632867c0, 0x4c63c068d04941, 0x2080d16419a14a]) 23 (i - 863)) else (unpack (packDigits [0x8ca0a602604e040, 0xd34c35a6906b0b2, 0xf9280d524d1a932, 0xa1ac7ad356c5a5, 0x14e040064068210, 0xc0505400d1a5314, 0x71a84a634e34c10, 0x4e34c1140502200, 0x698d28d30a90203, 0x81600808c0346a0, 0xc04e2d00802380d, 0x6cd20cd99019a35, 0xb461c3649366bcc, 0x286d989cdab105, 0x5a81001a008322, 0x6c0c5]) 23 (i - 902))))) else (if Nat.blt i 1099 then (if Nat.blt i 1020 then (if Nat.blt i 981 then (unpack (packDigits [0xd01b008362940, 0x3a0100700205b, 0xc0c50d28ca0b902, 0x401e0083669406, 0x400102ec0680f8, 0xd268d898d048020, 0xa8bc01a0420106c, 0x5c0402f80682480, 0xc54dd0ca9b80272, 0x1c149ab8092c6f8, 0xe94e719282e1250, 0x805f80d1b931a38, 0xbc31a37631c4bc0, 0x34300050de9901, 0x6080a13101a260]) 23 (i - 942)) else (unpack (packDigits [0x8c713402018c034, 0x426a0346fcc68dd, 0x2c0689b0100ca01, 0x8a1bc19426e0401, 0x38603632c050df9, 0x5870e20cd9b9021, 0xa0ce01a19801c71, 0x9804033c0682500, 0x686800a1bd1940, 0x4d01b0440104e0, 0x20584e409869810, 0x68b30ca1c902d05, 0xcd32634c3366506, 0xc4d749898e8b0e1, 0xd631659e62c3aa]) 23 (i - 981))) else (if Nat.blt i 1059 then (unpack (packDigits [0x80a16700e3acc5a, 0x6396940728680ca, 0x8c020b40041cc4a, 0x130d401a09c02a0, 0x2d231c72809c150, 0x9298e724b1a7195, 0x71d07a239e94e66, 0xda6285b0638b58c, 0x20e719316f1942, 0x9d30211aa034090, 0xe034751e88e5813, 0x20d40cd17019409, 0xcc0262740400940, 0x1273cc80b88ca1, 0x9e8138d7020056]) 23 (i - 1020)) else (unpack (packDigits [0x8d357218eaa0314, 0xb3b06286e869cd7, 0x7d29cee2501da31, 0x49e19283c0c4e7, 0x27c042360068160, 0xc684d80d055118a, 0xda0203b2f446e, 0x5a01276cc806d81, 0x6289f8109dd01b0, 0x9b11a0ae631d548, 0xcf4476cc54de0d0, 0x68de8d00dd01a3b, 0xd949a1c004c3780, 0x2a0b8024ef3131, 0x8a00100f501a0a6, 0x54c62]) 23 (i - 1059)))) else (if Nat.blt i 1177 then (if Nat.blt i 1138 then (unpack (packDigits [0x8cad97194ae831d, 0x7bc634e734682d4, 0xa5258f398a9e61a, 0x505eb4a03d49357, 0x3e094e78129af7a, 0x40687b00a1f1928, 0x71e53273c863450, 0x860405080507b80, 0x68cc0ca17518e2, 0x1e831a2880403e0, 0xc0403ec050a280d, 0x68e70d057818ea8, 0xe831428e0401540, 0x423f0050178049, 0xbc8c755418a3d8]) 23 (i - 1099)) else (unpack (packDigits [0xb0e19a1a0bc8336, 0xa1fc0347b9e88f6, 0x682a00a0ff01, 0xd1010140ac04c4, 0xa9204c40c080a40, 0xc9acd98d57a314, 0x300093dac4c74, 0xaa31452c09c8201, 0x69abf0cd5aa194a, 0x9d831437c34e6c8, 0xa94079cc9cf998d, 0x80828101f89283e, 0xf601b0620127d0c, 0x341558628a60109, 0xfa18a9bf1a1366]) 23 (i - 1138))) else (if Nat.blt i 1216 then (unpack (packDigits [0x8131f77a23d0642, 0x93eec4c76526883, 0x3409c8900d03200, 0xd3583194aae3145, 0x3a234f70069cda0, 0x80fd4941e9327, 0x85b02006601245, 0xb031453809cfe01, 0x69cda8d3584194a, 0x1ea3273b8634704, 0xa3287f64a0faa4d, 0x802e8131f63143b, 0x340093eec407792, 0x3147fc09c8b00d0, 0xe10d0185194ab2]) 23 (i - 1177)) else (unpack (packDigits [0x8d3d9e1a6ba4341, 0x840464e7acc8100, 0xc068c300760392, 0xcd200020ba60357, 0x22e028800098f60, 0xcc6a8d0101c419a, 0x31d4326b8a64c61, 0x36040164068f725, 0x66ac40ca45f02c2, 0x5d51a6b8c34c6ac, 0xe64c77cc68d60d6, 0x841a8049e032c3d, 0x5a18a24004c1800, 0x942688682c48cd5, 0xafd3d11f86213c2, 0x7f5e9]) 23 (i - 1216))))))) 5 13 6
def m33554431root := rootAt 33554431 10788068 m33554431stock 10 518 m33554431bounds m33554431forest m33554431links
def m33554431node := nodeAt 33554431 10788068 m33554431stock 10 518 m33554431bounds m33554431forest m33554431links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_0 : treeBlock 0 256 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_256 : treeBlock 256 256 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_512 : treeBlock 512 256 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots_768 : treeBlock 768 256 m33554431root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431roots : treeBlock 0 1024 m33554431root = true := (@treeBlock_merge 0 512 512 m33554431root (@treeBlock_merge 0 256 256 m33554431root m33554431roots_0 m33554431roots_256) (@treeBlock_merge 512 256 256 m33554431root m33554431roots_512 m33554431roots_768))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_0 : treeBlock 0 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_8 : treeBlock 8 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_16 : treeBlock 16 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_24 : treeBlock 24 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_32 : treeBlock 32 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_40 : treeBlock 40 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_48 : treeBlock 48 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_56 : treeBlock 56 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_64 : treeBlock 64 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_72 : treeBlock 72 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_80 : treeBlock 80 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_88 : treeBlock 88 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_96 : treeBlock 96 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_104 : treeBlock 104 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_112 : treeBlock 112 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_120 : treeBlock 120 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_129 : treeBlock 129 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_137 : treeBlock 137 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_145 : treeBlock 145 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_153 : treeBlock 153 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_161 : treeBlock 161 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_169 : treeBlock 169 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_177 : treeBlock 177 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_185 : treeBlock 185 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_194 : treeBlock 194 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_202 : treeBlock 202 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_210 : treeBlock 210 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_218 : treeBlock 218 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_226 : treeBlock 226 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_234 : treeBlock 234 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_242 : treeBlock 242 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_250 : treeBlock 250 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_259 : treeBlock 259 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_267 : treeBlock 267 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_275 : treeBlock 275 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_283 : treeBlock 283 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_291 : treeBlock 291 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_299 : treeBlock 299 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_307 : treeBlock 307 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_315 : treeBlock 315 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_323 : treeBlock 323 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_331 : treeBlock 331 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_339 : treeBlock 339 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_347 : treeBlock 347 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_355 : treeBlock 355 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_363 : treeBlock 363 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_371 : treeBlock 371 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_379 : treeBlock 379 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_388 : treeBlock 388 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_396 : treeBlock 396 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_404 : treeBlock 404 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_412 : treeBlock 412 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_420 : treeBlock 420 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_428 : treeBlock 428 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_436 : treeBlock 436 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_444 : treeBlock 444 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_453 : treeBlock 453 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_461 : treeBlock 461 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_469 : treeBlock 469 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_477 : treeBlock 477 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_485 : treeBlock 485 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_493 : treeBlock 493 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_501 : treeBlock 501 8 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_509 : treeBlock 509 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes : treeBlock 0 518 m33554431node = true := (@treeBlock_merge 0 259 259 m33554431node (@treeBlock_merge 0 129 130 m33554431node (@treeBlock_merge 0 64 65 m33554431node (@treeBlock_merge 0 32 32 m33554431node (@treeBlock_merge 0 16 16 m33554431node (@treeBlock_merge 0 8 8 m33554431node m33554431nodes_0 m33554431nodes_8) (@treeBlock_merge 16 8 8 m33554431node m33554431nodes_16 m33554431nodes_24)) (@treeBlock_merge 32 16 16 m33554431node (@treeBlock_merge 32 8 8 m33554431node m33554431nodes_32 m33554431nodes_40) (@treeBlock_merge 48 8 8 m33554431node m33554431nodes_48 m33554431nodes_56))) (@treeBlock_merge 64 32 33 m33554431node (@treeBlock_merge 64 16 16 m33554431node (@treeBlock_merge 64 8 8 m33554431node m33554431nodes_64 m33554431nodes_72) (@treeBlock_merge 80 8 8 m33554431node m33554431nodes_80 m33554431nodes_88)) (@treeBlock_merge 96 16 17 m33554431node (@treeBlock_merge 96 8 8 m33554431node m33554431nodes_96 m33554431nodes_104) (@treeBlock_merge 112 8 9 m33554431node m33554431nodes_112 m33554431nodes_120)))) (@treeBlock_merge 129 65 65 m33554431node (@treeBlock_merge 129 32 33 m33554431node (@treeBlock_merge 129 16 16 m33554431node (@treeBlock_merge 129 8 8 m33554431node m33554431nodes_129 m33554431nodes_137) (@treeBlock_merge 145 8 8 m33554431node m33554431nodes_145 m33554431nodes_153)) (@treeBlock_merge 161 16 17 m33554431node (@treeBlock_merge 161 8 8 m33554431node m33554431nodes_161 m33554431nodes_169) (@treeBlock_merge 177 8 9 m33554431node m33554431nodes_177 m33554431nodes_185))) (@treeBlock_merge 194 32 33 m33554431node (@treeBlock_merge 194 16 16 m33554431node (@treeBlock_merge 194 8 8 m33554431node m33554431nodes_194 m33554431nodes_202) (@treeBlock_merge 210 8 8 m33554431node m33554431nodes_210 m33554431nodes_218)) (@treeBlock_merge 226 16 17 m33554431node (@treeBlock_merge 226 8 8 m33554431node m33554431nodes_226 m33554431nodes_234) (@treeBlock_merge 242 8 9 m33554431node m33554431nodes_242 m33554431nodes_250))))) (@treeBlock_merge 259 129 130 m33554431node (@treeBlock_merge 259 64 65 m33554431node (@treeBlock_merge 259 32 32 m33554431node (@treeBlock_merge 259 16 16 m33554431node (@treeBlock_merge 259 8 8 m33554431node m33554431nodes_259 m33554431nodes_267) (@treeBlock_merge 275 8 8 m33554431node m33554431nodes_275 m33554431nodes_283)) (@treeBlock_merge 291 16 16 m33554431node (@treeBlock_merge 291 8 8 m33554431node m33554431nodes_291 m33554431nodes_299) (@treeBlock_merge 307 8 8 m33554431node m33554431nodes_307 m33554431nodes_315))) (@treeBlock_merge 323 32 33 m33554431node (@treeBlock_merge 323 16 16 m33554431node (@treeBlock_merge 323 8 8 m33554431node m33554431nodes_323 m33554431nodes_331) (@treeBlock_merge 339 8 8 m33554431node m33554431nodes_339 m33554431nodes_347)) (@treeBlock_merge 355 16 17 m33554431node (@treeBlock_merge 355 8 8 m33554431node m33554431nodes_355 m33554431nodes_363) (@treeBlock_merge 371 8 9 m33554431node m33554431nodes_371 m33554431nodes_379)))) (@treeBlock_merge 388 65 65 m33554431node (@treeBlock_merge 388 32 33 m33554431node (@treeBlock_merge 388 16 16 m33554431node (@treeBlock_merge 388 8 8 m33554431node m33554431nodes_388 m33554431nodes_396) (@treeBlock_merge 404 8 8 m33554431node m33554431nodes_404 m33554431nodes_412)) (@treeBlock_merge 420 16 17 m33554431node (@treeBlock_merge 420 8 8 m33554431node m33554431nodes_420 m33554431nodes_428) (@treeBlock_merge 436 8 9 m33554431node m33554431nodes_436 m33554431nodes_444))) (@treeBlock_merge 453 32 33 m33554431node (@treeBlock_merge 453 16 16 m33554431node (@treeBlock_merge 453 8 8 m33554431node m33554431nodes_453 m33554431nodes_461) (@treeBlock_merge 469 8 8 m33554431node m33554431nodes_469 m33554431nodes_477)) (@treeBlock_merge 485 16 17 m33554431node (@treeBlock_merge 485 8 8 m33554431node m33554431nodes_485 m33554431nodes_493) (@treeBlock_merge 501 8 9 m33554431node m33554431nodes_501 m33554431nodes_509))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431lower : Lower 33554431 m33554431stock 10788068 11 :=
  checkedBound (bounds := m33554431bounds) (count := 518) (fuel := 10) (forest := m33554431forest) (links := m33554431links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m24871671lower) m33522656lower) m32506879lower) m1016831lower) m15139278lower) m14057901lower) m29224827lower) m1048575lower) m32538623lower) m24895223lower) m31389629lower) m32472030lower) m33554400lower) m16236015lower) m33522687lower) m33553439lower) (by decide +kernel) m33554431roots m33554431nodes

end PEqualNP.Outside.V_meta_123689__k11

open PEqualNP.Outside.V_meta_123689__k11 in
theorem PEqualNP.Outside.V_meta_123689__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788068 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788068 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  constructor
  ·
    refine ⟨{ gates := [
      ⟨.or, [1, 2]⟩,
      ⟨.or, [10, 8]⟩,
      ⟨.or, [3, 6]⟩,
      ⟨.or, [5, 4]⟩,
      ⟨.and, [12, 13]⟩,
      ⟨.or, [14, 11]⟩,
      ⟨.or, [12, 13]⟩,
      ⟨.or, [7, 16]⟩,
      ⟨.not, [16]⟩,
      ⟨.or, [18, 15]⟩,
      ⟨.and, [19, 17]⟩], output := 20 }, ?_, by decide, by decide, by decide +kernel⟩
    simp [PEqualNP.MetaComplexity.FanInTwo]
  ·
    intro C hfan _ hrep
    by_contra! hsmall
    let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000,
      0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
    let goal : BitVec 25 := 10788068
    have checked : Lower (fullMask 25) (raw.map BitVec.toNat) goal.toNat 11 := by
      apply promiseLowerStock (stock := m33554431stock) (by decide +kernel)
      exact m33554431lower
    exact promiseLower raw goal (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788068 (5*i.val+j.val))
      (by decide +kernel) (by decide +kernel) checked (by decide : 10 < 11)
      ⟨C, hfan, (by omega), hrep⟩
