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
def rootAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (moves : MoveTable) (links : LinksFn) (token : Nat) : Bool :=
  let state := rootState stock fuel token
  dagLocal mask goal none (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state
def nodeAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (moves : MoveTable) (links : LinksFn) : Nat → Bool :=
  dagCheckNode mask goal none (dagKnownCloses goal bounds) count
    (dagTrace mask stock fuel forest) moves links (0,0) (fun _ => [])
def inputsOK (mask goal : Nat) (stock : List Nat) (bounds : BoundsList) : Bool :=
  (mask &&& fullMask 25 == mask) && (goal &&& mask == goal) &&
    (goal != 0 && goal != mask) && stock.all (fun w => w &&& mask == w) &&
    decide stock.Nodup && bounds.all (fun b => mask &&& b.1 == b.1)
theorem checkedBound {mask goal fuel count : Nat} {stock : List Nat} {bounds : BoundsList}
    {forest : ForestFn} {moves : MoveTable} {links : LinksFn} (known : Known bounds)
    (autoOK : DagMovesOK mask goal 25 moves)
    (ok : inputsOK mask goal stock bounds = true)
    (roots : treeBlock 0 (2^stock.length) (rootAt mask goal stock fuel count bounds forest moves links) = true)
    (nodes : treeBlock 0 count (nodeAt mask goal stock fuel count bounds forest moves links) = true) :
    Lower mask stock goal (fuel+1) := by
  simp only [inputsOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hm,hg⟩,proper⟩,hs⟩,nd⟩,sub⟩ := ok
  apply lowerDag (width := 25) (chart := none) (moves := moves) (witnesses := [])
    (sample := (0,0)) (tags := fun _ => []) (forest := forest) (links := links)
    hm hg proper (by simp) autoOK (stockMaskedOfCheck hs) nd
    (by rfl) known (fun b hb => beq_iff_eq.mp (List.all_eq_true.mp sub b hb)) _ nodes
  exact roots

def m473088stock : List Nat := [14336, 67584, 135168, 270336, 458752]
def m473088fact : Nat × List Nat × Nat × Nat := (473088, m473088stock, 4, 268288)
def m473088bounds : BoundsList := []
def m473088forest : ForestFn := fun i => decodeNode 1 6 0xc12 i
def m473088links : LinksFn := dagLookupLinks 0x882 0x1c09 4 2 5 1 1 3
def m473088root := rootAt 473088 268288 m473088stock 3 2 m473088bounds m473088forest #[] m473088links
def m473088node := nodeAt 473088 268288 m473088stock 3 2 m473088bounds m473088forest #[] m473088links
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
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) m473088roots m473088nodes
def m15153152stock : List Nat := [14336, 458752, 2164736, 4329472, 8658944, 14680064]
def m15153152fact : Nat × List Nat × Nat × Nat := (15153152, m15153152stock, 6, 10754048)
def m15153152bounds : BoundsList := [m473088fact]
def m15153152forest : ForestFn := fun i => decodeNode 4 16 (packDigits [0x1b001c2017000f0, 0x8702e002d031c40, 0xb03900360035032, 0x34e03f003a0628, 0x1ce634f01cf010f, 0x940e328e3]) i
def m15153152links : LinksFn := dagLookupLinks (packDigits [0x180b158285400a, 0xe068b41a0d060b, 0xa8d42a15091b91c, 0x2e361]) (packDigits [0xb4301b0405c000f, 0x36200d4602e140, 0x340fcc03a280e49, 0xa0732810c70201c, 0x32848c70e0342d8, 0x40070f010525013, 0xa100283c0a11634, 0x440]) 9 4 12 5 1 5
def m15153152root := rootAt 15153152 10754048 m15153152stock 5 21 m15153152bounds m15153152forest #[] m15153152links
def m15153152node := nodeAt 15153152 10754048 m15153152stock 5 21 m15153152bounds m15153152forest #[] m15153152links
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
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m473088lower) (by intro i v hv; simp at hv) (by decide +kernel) m15153152roots m15153152nodes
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
def m15138830root := rootAt 15138830 10747908 m15138830stock 5 24 m15138830bounds m15138830forest #[] m15138830links
def m15138830node := nodeAt 15138830 10747908 m15138830stock 5 24 m15138830bounds m15138830forest #[] m15138830links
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
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14680078lower) (by intro i v hv; simp at hv) (by decide +kernel) m15138830roots m15138830nodes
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
def m12988428root := rootAt 12988428 8654852 m12988428stock 4 0 m12988428bounds m12988428forest #[] m12988428links
def m12988428node := nodeAt 12988428 8654852 m12988428stock 4 0 m12988428bounds m12988428forest #[] m12988428links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12595212lower) m12988416lower) (by intro i v hv; simp at hv) (by decide +kernel) m12988428roots m12988428nodes
def m15153166stock : List Nat := [14, 14336, 458752, 2164738, 4329476, 8658952, 14680064]
def m15153166fact : Nat × List Nat × Nat × Nat := (15153166, m15153166stock, 8, 10754052)
def m15153166bounds : BoundsList := [m15153152fact, m15138830fact, m14694414fact, m473102fact, m12988428fact, m473088fact, m12988416fact]
def m15153166forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 51 then (if Nat.blt i 25 then (unpack (packDigits [0x2c6808ca8080f80, 0x64b00b14046360, 0xc061c019360326a, 0xb32a16650280b, 0x2c14c6c28ca8531, 0xc50480dc049b0a9, 0x18d893151262026, 0x19a183282e07e0]) 19 i) else (unpack (packDigits [0x80b601900bb1a17, 0x75880e98a1d01c3, 0x4e3101c01e38c52, 0xa9c92c38c54718a, 0x1c500549c178049, 0xc549d881398f273, 0x250168142d05f00, 0x949a30635600e60, 0x24b1]) 19 (i - 25))) else (if Nat.blt i 77 then (unpack (packDigits [0xc068d41dc049ab0, 0x24d1c1943531c6, 0x1d31a3b01c740f6, 0x43f07f01880ea50, 0x4080c8104caa001, 0x283018c2219b439, 0x404240204702a7f, 0x398e4794090c692, 0x3132]) 19 (i - 51)) else (unpack (packDigits [0xcc8138cd2701a3f, 0x48ca290203fc409, 0xab4a052640a8655, 0x13f941a4c615ccd, 0x4cb4c816c0d2d02, 0x8817ccd1f9943f9, 0x98c3101b613407f, 0xfca0e1940c2c818, 0xd09]) 19 (i - 77)))) i; (w &&& 127, w >>> 7)
def m15153166cert : MoveCertificate := [([([(8192, 9), (2048, 10), (4096, 11), (8, 14), (2, 15), (4, 16)], [(262144, 16), (65536, 15), (131072, 14), (8388608, 11), (2097152, 10), (4194304, 9)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xaa928398a48ca00, 0x63574988617bad7, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xaa928398a48ca00, 0x63574988617bad7, 0x18]) 5 i.val)))]
def m15153166links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 52 then (if Nat.blt i 26 then (unpack (packDigits [0x611b00d0450c014, 0x3a11c08e007003, 0xa005002518f1c78, 0x9ca405202809400, 0x9900c8064030114, 0xd806a1321]) 13 i) else (unpack (packDigits [0x203e19b9cd826c0, 0x82041020810408, 0xcc841410a08104, 0x852c09414a02485, 0x271d3809c04c125, 0x15c0aa2550]) 13 (i - 26))) else (if Nat.blt i 78 then (unpack (packDigits [0x815c02d855c8ae0, 0x2c20600ae8d740b, 0xdc2e83629310184, 0x5e80f21780bc01, 0xc082002fc27b1bd, 0x2105042810]) 13 (i - 52)) else (unpack (packDigits [0x2489044822410c3, 0x31c18e046863411, 0x547224900c8023c, 0x2685321980cc02, 0x5482a034849c44e, 0x2b895a1a92]) 13 (i - 78)))) (fun i : Nat => if Nat.blt i 89 then (if Nat.blt i 44 then (unpack (packDigits [0x110370902f0001f, 0x8905d1b05b1603f, 0xa606b2c05f2605e, 0xac06f9b06e8006d, 0xaf076910752f073, 0x9607d3907b34077, 0x132a3e07fb907e, 0x69350592c03636, 0x263408c3807936, 0x46280232804628, 0xe6360d32a0a328, 0x10936089350f92c, 0xc6200b32a06c38, 0x126280b31c0292c, 0x156361462a]) 20 i) else (unpack (packDigits [0xf936059351092c, 0x492c1362007c38, 0x1a6401963417328, 0x1c01c1831c18334, 0x22629216202001e, 0x259352492c2362a, 0x1f6291e6201d314, 0x2702a1f01c1e01c, 0xa46292a6202931e, 0x2831ca292c2b62a, 0x2d0282801c9e328, 0x21629ab6202e940, 0x2392c30635aa62a, 0xa86203393531934, 0x37328350343292c]) 20 (i - 44))) else (if Nat.blt i 133 then (unpack (packDigits [0x3631cb7c40b5628, 0x3c9403a01c38934, 0x3b01c3b6343dc40, 0x4d0344602a3f028, 0x5d3285904251040, 0x66342603405e334, 0xd1634c662abf628, 0xdd94ccd640d9636, 0xdef4ce6c4de0c4c, 0x45941429404032a, 0x446304333641640, 0x4b31c4704041328, 0x4a940480104cc4c, 0x480344901049634, 0x4a034c8940]) 20 (i - 89)) else (unpack (packDigits [0x4f6404e334c831c, 0x5332a5232850c40, 0x546405894155940, 0x543285763056336, 0xd3328c031c5a034, 0xd401cc10105c94c, 0xcf3345b0285b640, 0x4701e5fc40d0334, 0xcc31ec231c61036, 0x64940dc32ad5328, 0xd601cc301065941, 0xc431c6364062630, 0xca31e6302a4a01e, 0x5a034db328e3336, 0xe594cd8328c531c]) 20 (i - 133)))) 5 12 6 p t).map (fun q => (q.1 &&& 127, q.1 >>> 7))
def m15153166root := rootAt 15153166 10754052 m15153166stock 7 103 m15153166bounds m15153166forest (dagMoves m15153166cert) m15153166links
def m15153166node := nodeAt 15153166 10754052 m15153166stock 7 103 m15153166bounds m15153166forest (dagMoves m15153166cert) m15153166links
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
theorem m15153166nodes_12 : treeBlock 12 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_18 : treeBlock 18 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_25 : treeBlock 25 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_31 : treeBlock 31 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_38 : treeBlock 38 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_44 : treeBlock 44 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_51 : treeBlock 51 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_57 : treeBlock 57 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_64 : treeBlock 64 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_70 : treeBlock 70 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_77 : treeBlock 77 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_83 : treeBlock 83 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_90 : treeBlock 90 6 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes_96 : treeBlock 96 7 m15153166node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166nodes : treeBlock 0 103 m15153166node = true := (@treeBlock_merge 0 51 52 m15153166node (@treeBlock_merge 0 25 26 m15153166node (@treeBlock_merge 0 12 13 m15153166node m15153166nodes_0 (@treeBlock_merge 12 6 7 m15153166node m15153166nodes_12 m15153166nodes_18)) (@treeBlock_merge 25 13 13 m15153166node (@treeBlock_merge 25 6 7 m15153166node m15153166nodes_25 m15153166nodes_31) (@treeBlock_merge 38 6 7 m15153166node m15153166nodes_38 m15153166nodes_44))) (@treeBlock_merge 51 26 26 m15153166node (@treeBlock_merge 51 13 13 m15153166node (@treeBlock_merge 51 6 7 m15153166node m15153166nodes_51 m15153166nodes_57) (@treeBlock_merge 64 6 7 m15153166node m15153166nodes_64 m15153166nodes_70)) (@treeBlock_merge 77 13 13 m15153166node (@treeBlock_merge 77 6 7 m15153166node m15153166nodes_77 m15153166nodes_83) (@treeBlock_merge 90 6 7 m15153166node m15153166nodes_90 m15153166nodes_96))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153166lower : Lower 15153166 m15153166stock 10754052 8 :=
  checkedBound (bounds := m15153166bounds) (count := 103) (fuel := 7) (forest := m15153166forest) (links := m15153166links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12988416lower) m473088lower) m12988428lower) m473102lower) m14694414lower) m15138830lower) m15153152lower) (dagMovesOfCheck (cert := m15153166cert) (by decide +kernel)) (by decide +kernel) m15153166roots m15153166nodes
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
def m16235535root := rootAt 16235535 10787844 m16235535stock 8 0 m16235535bounds m16235535forest #[] m16235535links
def m16235535node := nodeAt 16235535 10787844 m16235535stock 8 0 m16235535bounds m16235535forest #[] m16235535links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14070797lower) m15153166lower) (by intro i v hv; simp at hv) (by decide +kernel) m16235535roots m16235535nodes
def m28141568stock : List Nat := [26624, 851968, 2164736, 8658944, 17317888, 27262976]
def m28141568fact : Nat × List Nat × Nat × Nat := (28141568, m28141568stock, 5, 10749952)
def m28141568bounds : BoundsList := []
def m28141568forest : ForestFn := fun i => decodeNode 2 12 0xc720430a20bc03c i
def m28141568links : LinksFn := dagLookupLinks 0x2b48a902 (packDigits [0x4c7082810bc00f, 0x3070c1]) 5 2 10 3 1 3
def m28141568root := rootAt 28141568 10749952 m28141568stock 4 5 m28141568bounds m28141568forest #[] m28141568links
def m28141568node := nodeAt 28141568 10749952 m28141568stock 4 5 m28141568bounds m28141568forest #[] m28141568links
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
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) m28141568roots m28141568nodes
def m23812096stock : List Nat := [22528, 720896, 2164736, 4329472, 17317888, 23068672]
def m23812096fact : Nat × List Nat × Nat × Nat := (23812096, m23812096stock, 4, 2103296)
def m23812096bounds : BoundsList := []
def m23812096forest : ForestFn := fun i => decodeNode 1 12 0xc5105a i
def m23812096links : LinksFn := dagLookupLinks 0x119 0x1c5002d 3 1 11 1 1 2
def m23812096root := rootAt 23812096 2103296 m23812096stock 3 2 m23812096bounds m23812096forest #[] m23812096links
def m23812096node := nodeAt 23812096 2103296 m23812096stock 3 2 m23812096bounds m23812096forest #[] m23812096links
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
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) m23812096roots m23812096nodes
def m32471040stock : List Nat := [30720, 983040, 2164736, 4329472, 8658944, 17317888, 31457280]
def m32471040fact : Nat × List Nat × Nat × Nat := (32471040, m32471040stock, 7, 10754048)
def m32471040bounds : BoundsList := [m15153152fact, m28141568fact, m23812096fact]
def m32471040forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0xca010350407c0, 0xa0602814024405d, 0x640158d0533418c, 0x18d046342c0a44, 0x4100343c17c005e, 0x1140ca91011440, 0x580716012400714, 0x69a01c418d1631c, 0x1d400a1b0106cc, 0x400aa063440c750, 0xa2331c8c0d4f636, 0x109c0d8f9408cc, 0xacc70f6409c0727, 0x74f636ac062c31d, 0x328c4c78f328bcc, 0x3cca0f940c58a31, 0xf024dd8a4f329, 0x2508f336e65]) i
def m32471040links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 30 then (unpack (packDigits [0x98630c018021004, 0x3c4708e01c03084, 0x92b854099121204, 0x682c1580b015121, 0x4c0d80300600b4d, 0x1a835066]) 11 i) else (unpack (packDigits [0x9ba3740e09b1351, 0xc201c00801001e, 0x194120a1ac30861, 0xa0d229c9346594a, 0xb846ea5b2acb546, 0x342671c4]) 11 (i - 30))) (fun i : Nat => if Nat.blt i 54 then (if Nat.blt i 27 then (unpack (packDigits [0x7cd05e0c174001f, 0x908ca01035381, 0x140a0c634280a44, 0xd06328259008634, 0x81c070601c1cc, 0x2002460082d8d05, 0xda20353c0d0b01d, 0x31eb8c76a31c980, 0x30]) 18 i) else (unpack (packDigits [0xa44342d4ca74328, 0x10ea50b8940d98, 0x6407150124c0450, 0xd1e31d140d9d01d, 0x32a4404616367d8, 0x5cc71601c500712, 0xa9a31a5c0458634, 0x10700a1b0101cc, 0x14]) 18 (i - 27))) else (if Nat.blt i 81 then (unpack (packDigits [0xa980125c0716010, 0x34180a12010800, 0x9650243288cc707, 0xa29640a00727010, 0x31d9c0aa3029400, 0x440a2c018b58dab, 0xa2f3284c0d1201c, 0x628c4ca15034500, 0x32]) 18 (i - 54)) else (unpack (packDigits [0xa16028b00633940, 0x29640a180285c0, 0x258db231da00aa4, 0xd37024bcc71d034, 0x31cc8ca3131c780, 0xa40aa50297c0a2c, 0xa2001ce4cdb331e, 0x34020cd2d31c840, 0x9]) 18 (i - 81)))) 4 12 5
def m32471040root := rootAt 32471040 10754048 m32471040stock 6 59 m32471040bounds m32471040forest #[] m32471040links
def m32471040node := nodeAt 32471040 10754048 m32471040stock 6 59 m32471040bounds m32471040forest #[] m32471040links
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
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23812096lower) m28141568lower) m15153152lower) (by intro i v hv; simp at hv) (by decide +kernel) m32471040roots m32471040nodes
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
def m33553408root := rootAt 33553408 10787840 m33553408stock 7 0 m33553408bounds m33553408forest #[] m33553408links
def m33553408node := nodeAt 33553408 10787840 m33553408stock 7 0 m33553408bounds m33553408forest #[] m33553408links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m31388672lower) m32471040lower) (by intro i v hv; simp at hv) (by decide +kernel) m33553408roots m33553408nodes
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
def m15744015root := rootAt 15744015 10492932 m15744015stock 6 0 m15744015bounds m15744015forest #[] m15744015links
def m15744015node := nodeAt 15744015 10492932 m15744015stock 6 0 m15744015bounds m15744015forest #[] m15744015links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m13644813lower) m14694414lower) (by intro i v hv; simp at hv) (by decide +kernel) m15744015roots m15744015nodes
def m32537631stock : List Nat := [31, 31744, 1049601, 2099202, 4198404, 8396808, 16793616, 32505856]
def m32537631fact : Nat × List Nat × Nat × Nat := (32537631, m32537631stock, 8, 10492932)
def m32537631bounds : BoundsList := [m31488030fact, m15744015fact]
def m32537631forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32537631links : LinksFn := fun _ _ => none
def m32537631root := rootAt 32537631 10492932 m32537631stock 7 0 m32537631bounds m32537631forest #[] m32537631links
def m32537631node := nodeAt 32537631 10492932 m32537631stock 7 0 m32537631bounds m32537631forest #[] m32537631links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744015lower) m31488030lower) (by intro i v hv; simp at hv) (by decide +kernel) m32537631roots m32537631nodes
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32471070lower : Lower 32471070 m32471070stock 10754052 8 :=
  inheritedLower (cut := 15153166) (by decide +kernel) (by decide +kernel) (by decide +kernel) m15153166lower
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
def m24894464root := rootAt 24894464 2137088 m24894464stock 5 3 m24894464bounds m24894464forest #[] m24894464links
def m24894464node := nodeAt 24894464 2137088 m24894464stock 5 3 m24894464bounds m24894464forest #[] m24894464links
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
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20564992lower) (by intro i v hv; simp at hv) (by decide +kernel) m24894464roots m24894464nodes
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
def m20565011stock : List Nat := [19, 19456, 622592, 1082369, 2164738, 17317904, 19922944]
def m20565011fact : Nat × List Nat × Nat × Nat := (20565011, m20565011stock, 5, 2132992)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20565011lower : Lower 20565011 m20565011stock 2132992 5 :=
  inheritedLower (cut := 20564992) (by decide +kernel) (by decide +kernel) (by decide +kernel) m20564992lower
def m709653stock : List Nat := [21, 21504, 33793, 135172, 540688, 688128]
def m709653fact : Nat × List Nat × Nat × Nat := (709653, m709653stock, 5, 37892)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m709653lower : Lower 709653 m709653stock 37892 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x104210842108421, 0x505819bc3109001, 0xe]) 5 i.val)) m28141568lower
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
def m24894487stock : List Nat := [23, 23552, 753664, 1082369, 2164738, 4329476, 17317904, 24117248]
def m24894487fact : Nat × List Nat × Nat × Nat := (24894487, m24894487stock, 8, 2137092)
def m24894487bounds : BoundsList := [m24894464fact, m24140823fact, m777239fact, m20565011fact, m709653fact, m20564992fact, m23091222fact]
def m24894487forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0xf019a080a0207e0, 0x32010cd0a668405, 0x20ca12050806f0, 0x8049a17e00bd002, 0x22c68e640780e3, 0x66940286b20399, 0x6980fd019a58374, 0x40c19a6804320, 0x40f99a780a3a1fe, 0x1a674133be99ec]) i
def m24894487cert : MoveCertificate := [([([(20500, 0), (1025, 1), (65536, 4), (655360, 5), (32768, 6)], [(2097152, 6), (20971520, 5), (1048576, 4), (2050, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28398a418801, 0xbc5f0c4ad4ab9ac, 0x13]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28398a418801, 0xbc5f0c4ad4ab9ac, 0x13]) 5 i.val))), ([([(18892800, 0), (1049600, 2), (4, 13), (18, 15), (1, 17)], [(131072, 17), (589824, 15), (32768, 13), (4198400, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5b128398b31be11, 0xbd2b624801139aa, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5b128398b31be11, 0xbd2b624801139aa, 0x18]) 5 i.val))), ([([(574464, 0), (67584, 1), (4, 19), (17, 20), (2, 21)], [(4194304, 21), (17825792, 20), (2097152, 19), (135168, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x62928398b81d6d4, 0xb84409ca117b9ab, 0x4]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x62928398b81d6d4, 0xb84409ca117b9ab, 0x4]) 5 i.val))), ([([(16384, 0), (3072, 1), (131072, 3), (524288, 5), (98304, 6), (4, 13), (16, 15), (3, 16)], [(4194304, 22), (16777216, 20), (3145728, 19), (4096, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x53128398b81d696, 0xbc1f124820139ab, 0x13]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x62d28398b31be30, 0xb8041c4a96ab9aa, 0x4]) 5 i.val))), ([([(16384, 0), (1024, 2), (6, 19), (16, 20), (1, 22)], [(196608, 16), (524288, 15), (32768, 13), (6291456, 6), (16777216, 5), (1048576, 3), (6144, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x62d28398b31be30, 0xb8041c4a96ab9aa, 0x4]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x53128398b81d696, 0xbc1f124820139ab, 0x13]) 5 i.val)))]
def m24894487links : LinksFn := dagLookupLinks (packDigits [0x2c22c02a1262013, 0x3c1344321320301, 0x5063e93e03e03e0, 0x6416406026005c2, 0x7267206e26c1663, 0x84a8408408217e2, 0xa029e19e09c1982, 0xa40]) (packDigits [0xe06f01817c0003f, 0x2f4800bb4181dc0, 0xb0602fd800be058, 0x8e0de0a8374860d, 0x83b9aa0ed8183ad, 0xf64a83d48e0f361, 0x380ff0b83f6860, 0x10cd1026400080a, 0x334031900083340, 0x10028028ca00a, 0x451901106340501, 0x602806804812328, 0xd351a31d2980d02, 0xc499902a6634668, 0x1c01c89bd31a694, 0x190020634270130, 0x40293d30a094c09, 0x9e04047b1001e6, 0x900461e04008990, 0x350a0cd2200414, 0xd0acc400b0cd1a2, 0x4c0c70360400c00, 0x6f4c6c253136340, 0xcd0b26400c8041b, 0xc2e80d03a0280d0, 0xba634110d304204, 0xa5614264c4e9902, 0x3470c9623af586e, 0x3ec40103d303c3, 0x1932c03280f8cd, 0x7]) 12 5 13 6 3 6
def m24894487root := rootAt 24894487 2137092 m24894487stock 7 35 m24894487bounds m24894487forest (dagMoves m24894487cert) m24894487links
def m24894487node := nodeAt 24894487 2137092 m24894487stock 7 35 m24894487bounds m24894487forest (dagMoves m24894487cert) m24894487links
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
theorem m24894487nodes_8 : treeBlock 8 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_17 : treeBlock 17 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes_26 : treeBlock 26 9 m24894487node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487nodes : treeBlock 0 35 m24894487node = true := (@treeBlock_merge 0 17 18 m24894487node (@treeBlock_merge 0 8 9 m24894487node m24894487nodes_0 m24894487nodes_8) (@treeBlock_merge 17 9 9 m24894487node m24894487nodes_17 m24894487nodes_26))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24894487lower : Lower 24894487 m24894487stock 2137092 8 :=
  checkedBound (bounds := m24894487bounds) (count := 35) (fuel := 7) (forest := m24894487forest) (links := m24894487links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23091222lower) m20564992lower) m709653lower) m20565011lower) m777239lower) m24140823lower) m24894464lower) (dagMovesOfCheck (cert := m24894487cert) (by decide +kernel)) (by decide +kernel) m24894487roots m24894487nodes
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
def m16220175root := rootAt 16220175 10780676 m16220175stock 6 0 m16220175bounds m16220175forest #[] m16220175links
def m16220175node := nodeAt 16220175 10780676 m16220175stock 6 0 m16220175bounds m16220175forest #[] m16220175links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14057485lower) m15138830lower) (by intro i v hv; simp at hv) (by decide +kernel) m16220175roots m16220175nodes
def m33521695stock : List Nat := [31, 1015808, 1081345, 2162690, 4325380, 8650760, 17301520, 32505856]
def m33521695fact : Nat × List Nat × Nat × Nat := (33521695, m33521695stock, 7, 10780676)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33521695lower : Lower 33521695 m33521695stock 10780676 7 :=
  inheritedLower (cut := 16220175) (by decide +kernel) (by decide +kernel) (by decide +kernel) m16220175lower
def m11906048stock : List Nat := [11264, 360448, 1082368, 2164736, 8658944, 11534336]
def m11906048fact : Nat × List Nat × Nat × Nat := (11906048, m11906048stock, 6, 10783744)
def m11906048bounds : BoundsList := []
def m11906048forest : ForestFn := fun i => decodeNode 5 16 (packDigits [0x383036002e001e0, 0xc005a0650303840, 0xc5086389020805, 0xc50c638d020c06a, 0x7e00740072006c0, 0x940515039406930, 0xc8136698651366]) i
def m11906048links : LinksFn := dagLookupLinks (packDigits [0x340c1288a02800a, 0x44510404e2380d1, 0x581605455050522, 0x705c06c59258d60, 0x2027c5d2]) (packDigits [0x168406c102e000f, 0x9e0d8b06a382e18, 0x71207e883a401c, 0x4020201c159406, 0x204b1c2b141004, 0x6b1c3b14180409, 0xe405d94260d0d02, 0x54142ccd14038c, 0x40e30cd14050a81, 0x18638b0285]) 10 4 11 5 1 5
def m11906048root := rootAt 11906048 10783744 m11906048stock 5 26 m11906048bounds m11906048forest #[] m11906048links
def m11906048node := nodeAt 11906048 10783744 m11906048stock 5 26 m11906048bounds m11906048forest #[] m11906048links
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
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) m11906048roots m11906048nodes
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
def m29223936root := rootAt 29223936 10783744 m29223936stock 6 23 m29223936bounds m29223936forest #[] m29223936links
def m29223936node := nodeAt 29223936 10783744 m29223936stock 6 23 m29223936bounds m29223936forest #[] m29223936links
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
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20564992lower) m27059200lower) m28141568lower) m11906048lower) (by intro i v hv; simp at hv) (by decide +kernel) m29223936roots m29223936nodes
def m29223963stock : List Nat := [27, 27648, 884736, 1082369, 2164738, 8658952, 17317904, 28311552]
def m29223963fact : Nat × List Nat × Nat × Nat := (29223963, m29223963stock, 7, 10783744)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29223963lower : Lower 29223963 m29223963stock 10783744 7 :=
  inheritedLower (cut := 29223936) (by decide +kernel) (by decide +kernel) (by decide +kernel) m29223936lower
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
def m33553439bounds : BoundsList := [m16235535fact, m33553408fact, m32537631fact, m1047583fact, m32471070fact, m31388701fact, m24894487fact, m33521695fact, m29223963fact, m11906059fact, m29223936fact, m32471040fact]
def m33553439forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 111 then (if Nat.blt i 55 then (if Nat.blt i 27 then (unpack (packDigits [0x1c020120107f00, 0x640023340404c02, 0x28080080702801, 0x3340b0410701107, 0x92c0d62a0d33407, 0x31d013341031401, 0x640016401334d01, 0x17d00c381593615, 0x3281a3361904018]) 20 i) else (unpack (packDigits [0x81d17e00c3819, 0x111d0341f01c1e, 0x361d64c2104c21, 0x3282601c2501c24, 0x934256282804025, 0xc40246342b32824, 0x1e2f01c2e0401d, 0x1131008310342f, 0x2835c383402b31, 0x31431]) 20 (i - 27))) else (if Nat.blt i 83 then (unpack (packDigits [0x31d2f3142f62031, 0x32a2e92c2f6202f, 0xc382e92c2e31c3d, 0x34042328410411d, 0x6344532a443281d, 0x31d473144734044, 0x62047f444a33747, 0x629446204462947, 0x6361d9354492c44, 0x62852]) 20 (i - 55)) else (unpack (packDigits [0xc411dc381d94052, 0x4c580125717f00, 0x334593405a32859, 0x2a5e3345d34c58, 0x634586406034d58, 0x36646405864c62, 0x28670086602857, 0x2a6a3346904166, 0x92c6c02b6c33466, 0x92d6c]) 20 (i - 83)))) else (if Nat.blt i 166 then (if Nat.blt i 138 then (unpack (packDigits [0x28710087004c57, 0x92c740287304270, 0x3347704370c3873, 0x92c7902b7933470, 0x107d9337992d79, 0x34c7d3287d31c7d, 0xc3979c387993779, 0x31457f4570f4470, 0x334873408832887]) 20 (i - 111)) else (unpack (packDigits [0x1c8c0428b34c57, 0x6298f0288c0408d, 0x3288b010916318f, 0x315943149434093, 0x328970109732794, 0xc3c9b32b9434097, 0x3289d0109d33394, 0x6409d334a03349d, 0x92d9492c9433794, 0x62093]) 20 (i - 138))) else (if Nat.blt i 194 then (unpack (packDigits [0x10a86339362193, 0x34ca8334a831ca8, 0xc3993c389363793, 0x92db092cb03348b, 0x10b4933b0040b2, 0x34cb4328b431cb4, 0xc39b0c38b0937b0, 0x34d57f458bf448b, 0x34cc0328bf04ebe, 0x334bf]) 20 (i - 166)) else (unpack (packDigits [0x34cc432ac3634be, 0x336c7640be64cc3, 0x658ca32bc963457, 0x621cc620cc64cc9, 0x31ccf01ccf63fcc, 0x640cf634cf640d1, 0x643cc94ccf640d4, 0x6405792dc992cc9, 0xc39dac38da337da, 0x4cdd]) 20 (i - 194))))) i; (w &&& 255, w >>> 8)
def m33553439cert : MoveCertificate := [([([(28700, 0), (1025, 1), (65536, 4), (917504, 5), (32768, 6)], [(2097152, 6), (29360128, 5), (1048576, 4), (2050, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28398a418801, 0x945f0c5ed4ab9ac, 0x13]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28398a418801, 0x945f0c5ed4ab9ac, 0x13]) 5 i.val)))]
def m33553439links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 111 then (if Nat.blt i 55 then (if Nat.blt i 27 then (unpack (packDigits [0xe107002cc0ac005, 0x14108203c41e00, 0x2c81600a885402a, 0x483821a20d00680, 0x8a8448c2220f987, 0xc045a62c1158]) 13 i) else (unpack (packDigits [0xf11e90c70620310, 0xa42021010088003, 0x9624b025091cc84, 0x50a024e22611300, 0x1920c625c72ab94, 0x701b44d826c0360, 0x3]) 13 (i - 27))) else (if Nat.blt i 83 then (unpack (packDigits [0x13789b84dc06e0, 0x47523a81c8ce227, 0xf967c03d89e48ee, 0xc52c28bb450a1cc, 0x27053629a14c125, 0x32a8cd4249f24e9, 0x5]) 13 (i - 55)) else (unpack (packDigits [0x6b58aab8d584ab1, 0xcd0660b21182eb, 0xa04d00678b3499a, 0x45aa8d416913481, 0xb785bc0dd16d1b6, 0x303945c0ae006f8, 0x7]) 13 (i - 83)))) else (if Nat.blt i 167 then (if Nat.blt i 139 then (unpack (packDigits [0x37803b89cd0e60, 0xf627a13d01e62f, 0x81040818be2df0, 0x21010808404112, 0xc24a10308084042, 0xb145822a30e7859, 0x8]) 13 (i - 111)) else (unpack (packDigits [0x4292048c63e9187, 0xb27893849864c12, 0x7e13c39e04f025f, 0x128013f19f84fc2, 0xd142883440a2050, 0x38d1c28e1461a28, 0xa]) 13 (i - 139))) else (if Nat.blt i 195 then (unpack (packDigits [0x1a78d38692b481, 0xf541a98d486a235, 0xba95d0ae0d702aa, 0x46c21610b085842, 0xd992c49620b1058, 0xc05e02ee3734b54, 0xb]) 13 (i - 167)) else (unpack (packDigits [0x15bea5f42f83784, 0x9921c8162230c58, 0x4e3a16d00e7c727, 0x87585ab1d50ea0b, 0xed8b685b22d79eb, 0x60f2138a7c14dc4, 0xe]) 13 (i - 195))))) (fun i : Nat => if Nat.blt i 230 then (if Nat.blt i 115 then (if Nat.blt i 57 then (if Nat.blt i 28 then (unpack (packDigits [0x5c5f6002f60007f, 0x20245617f0e0bf0, 0x31d0798a0180a00, 0xe0519002469a11, 0xd00ac800304c010, 0x20700802020010c, 0x619a0281041202, 0x200201666808028, 0xd2580d62a0581a8, 0x819a01c0701]) 21 i) else (unpack (packDigits [0x240a00402008010, 0x6c800a028018080, 0x120580e0100402, 0xa0840c501803805, 0x702d87015936099, 0xc180400700e0340, 0xde1c4658d83266, 0x800443a0101a328, 0x822d0401181b0, 0x636219944801348, 0x51]) 21 (i - 28))) else (if Nat.blt i 86 then (unpack (packDigits [0x530e2a326d4364c, 0xc6801e01c2ae209, 0x64c1082607c0d23, 0xa60a8ca04803822, 0x70598812a628921, 0x29934138200940, 0x1300e0a18a04c65, 0xad8d04a02028034, 0x66502901c130080, 0x1c95b144a4d005, 0x2e]) 21 (i - 57)) else (unpack (packDigits [0xf18aa5c6803c32a, 0xf8702c9351f4964, 0x3141801a0bc0787, 0x148e98807263a38, 0x204c6503b92c14b, 0x83302b190088c40, 0x991950a0c746c62, 0xd30e26325837620, 0x4068310341a8140, 0x101b81a0d80d06, 0x2f]) 21 (i - 86)))) else (if Nat.blt i 172 then (if Nat.blt i 143 then (unpack (packDigits [0xe807056c683d31c, 0x66803b01c9d1a00, 0x340a0b26104ca27, 0x1a0900a83c01042, 0xaa4408241035170, 0x24d620231a0110c, 0x2849a93e4b09cc5, 0x158d05e0682501c, 0xe03c1f008130141, 0x210148c00a04]) 21 (i - 115)) else (unpack (packDigits [0x24cdc9063a47314, 0xc6c4c62925b101, 0x281880e51f0e29, 0x9a12bd106605032, 0xa0500503601c1a1, 0x39034239a00e00, 0x259a00e80a09068, 0x30d008a65029034, 0x86383c040150141, 0x3429ca01498a08, 0x3d]) 21 (i - 143))) else (if Nat.blt i 201 then (unpack (packDigits [0xf80d08a6382b034, 0x80814f64c279940, 0x64c29b1a140ca05, 0x1415c04aa726950, 0x50de09965034328, 0x8bd34d451a6218c, 0xe44ac36590190c6, 0x70d30b0099d9f58, 0x6c80616342f9a69, 0x328b1fac586560c, 0x59]) 21 (i - 172)) else (unpack (packDigits [0x6f132b2c985b334, 0xb8985d3342d1a05, 0xf58303201780aab, 0x1a189930b208160, 0xb6080640362d0, 0x5e040301a0974d, 0x3599a1a0104cc01, 0xa80a8d266867028, 0x206a6c02b338041, 0x40374969b64b0d, 0x6a]) 21 (i - 201))))) else (if Nat.blt i 345 then (if Nat.blt i 287 then (if Nat.blt i 258 then (unpack (packDigits [0xc8108b808270008, 0x1898783343b0219, 0x2842fa2a13d12f, 0xa61cc0a2e328071, 0xa0e925875c38b9c, 0x77334ba4a61d00, 0x3c8159c4022ef8b, 0xdc0dce606c5d035, 0x92667b92d3d4961, 0x4161c2064dcf]) 21 (i - 230)) else (unpack (packDigits [0xf4040bc08083c39, 0x6987f3283f18e1, 0xc4c4119a1d00d10, 0x2c20ccd0ea08182, 0x2cc0506601cc1e, 0x889334439941c01, 0x441a06271330ec9, 0x2c108e206867010, 0x4c98af334491942, 0xf455dfa26bf1332, 0xbc]) 21 (i - 258))) else (if Nat.blt i 316 then (unpack (packDigits [0x30d311c0508c01c, 0xec528d040c74a66, 0x36488082418c51, 0x10a95881266808c, 0xe158c6ea7633533, 0x88d02a5761cab70, 0x4b193a54c552862, 0x88cdd386669a32b, 0xd266a492d51c962, 0xc39ca61c66a4df2, 0x195]) 21 (i - 287)) else (unpack (packDigits [0x64d013065097010, 0xc6509d0104de1e2, 0x33450b2027ccd13, 0xa0284cc140650a0, 0x71500209534c4a1, 0x8ab34c5519a2a4c, 0x4c9a025cd012cc9, 0x68d313268098340, 0xc06ca434c519a02, 0x93358c96ac24b11, 0xb3]) 21 (i - 316)))) else (if Nat.blt i 403 then (if Nat.blt i 374 then (unpack (packDigits [0xeb0e573870b8937, 0xa638b4010590202, 0x345b9a62d8ca16, 0x262e4cd15a6508f, 0xd15c651b9c4cd6b, 0x1bac58d732c2e8c, 0xb401a1a00a0b002, 0x98d17c09c5c04c, 0xdeb1c2958633203, 0x6586099a2fcca38, 0x1bf]) 21 (i - 345)) else (unpack (packDigits [0x6404180699c1c58, 0xac98c332a5f8211, 0x362d008310d318, 0x8710d098863cc0, 0x8ba0806901c2d8, 0x6a0106399b3041, 0x4398a184048bc08, 0x8d0524680c932b, 0x125ad792c65b263, 0x3406532c30cd31b, 0xc4]) 21 (i - 374))) else (if Nat.blt i 432 then (unpack (packDigits [0x28c7d1062862012, 0x4686c53354999a3, 0x63f66b10b318839, 0xa2f33d11acc86ce, 0x712a66894328e6f, 0x89c3406818e33c0, 0x6aca634d901a4c6, 0x459013e6689d034, 0xe6689e334501943, 0x31c501943519013, 0xd1]) 21 (i - 403)) else (unpack (packDigits [0x88cd1a8c68a1334, 0x8c98a53346ab1e2, 0x1266b2c298d019, 0x8a1e0100d603863, 0x55e680da337449, 0xdcc396de1c318d, 0x3c8261b0070c802, 0xe80d0da038c734c, 0x60806e01c5819a1, 0x34589a0374130f, 0xb2]) 21 (i - 432)))))) 4 12 5 p t).map (fun q => (q.1 &&& 255, q.1 >>> 8))
def m33553439root := rootAt 33553439 10787844 m33553439stock 9 222 m33553439bounds m33553439forest (dagMoves m33553439cert) m33553439links
def m33553439node := nodeAt 33553439 10787844 m33553439stock 9 222 m33553439bounds m33553439forest (dagMoves m33553439cert) m33553439links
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
theorem m33553439nodes_0 : treeBlock 0 6 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_6 : treeBlock 6 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_13 : treeBlock 13 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_20 : treeBlock 20 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_27 : treeBlock 27 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_34 : treeBlock 34 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_41 : treeBlock 41 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_48 : treeBlock 48 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_55 : treeBlock 55 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_62 : treeBlock 62 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_69 : treeBlock 69 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_76 : treeBlock 76 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_83 : treeBlock 83 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_90 : treeBlock 90 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_97 : treeBlock 97 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_104 : treeBlock 104 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_111 : treeBlock 111 6 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_117 : treeBlock 117 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_124 : treeBlock 124 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_131 : treeBlock 131 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_138 : treeBlock 138 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_145 : treeBlock 145 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_152 : treeBlock 152 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_159 : treeBlock 159 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_166 : treeBlock 166 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_173 : treeBlock 173 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_180 : treeBlock 180 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_187 : treeBlock 187 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_194 : treeBlock 194 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_201 : treeBlock 201 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_208 : treeBlock 208 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes_215 : treeBlock 215 7 m33553439node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439nodes : treeBlock 0 222 m33553439node = true := (@treeBlock_merge 0 111 111 m33553439node (@treeBlock_merge 0 55 56 m33553439node (@treeBlock_merge 0 27 28 m33553439node (@treeBlock_merge 0 13 14 m33553439node (@treeBlock_merge 0 6 7 m33553439node m33553439nodes_0 m33553439nodes_6) (@treeBlock_merge 13 7 7 m33553439node m33553439nodes_13 m33553439nodes_20)) (@treeBlock_merge 27 14 14 m33553439node (@treeBlock_merge 27 7 7 m33553439node m33553439nodes_27 m33553439nodes_34) (@treeBlock_merge 41 7 7 m33553439node m33553439nodes_41 m33553439nodes_48))) (@treeBlock_merge 55 28 28 m33553439node (@treeBlock_merge 55 14 14 m33553439node (@treeBlock_merge 55 7 7 m33553439node m33553439nodes_55 m33553439nodes_62) (@treeBlock_merge 69 7 7 m33553439node m33553439nodes_69 m33553439nodes_76)) (@treeBlock_merge 83 14 14 m33553439node (@treeBlock_merge 83 7 7 m33553439node m33553439nodes_83 m33553439nodes_90) (@treeBlock_merge 97 7 7 m33553439node m33553439nodes_97 m33553439nodes_104)))) (@treeBlock_merge 111 55 56 m33553439node (@treeBlock_merge 111 27 28 m33553439node (@treeBlock_merge 111 13 14 m33553439node (@treeBlock_merge 111 6 7 m33553439node m33553439nodes_111 m33553439nodes_117) (@treeBlock_merge 124 7 7 m33553439node m33553439nodes_124 m33553439nodes_131)) (@treeBlock_merge 138 14 14 m33553439node (@treeBlock_merge 138 7 7 m33553439node m33553439nodes_138 m33553439nodes_145) (@treeBlock_merge 152 7 7 m33553439node m33553439nodes_152 m33553439nodes_159))) (@treeBlock_merge 166 28 28 m33553439node (@treeBlock_merge 166 14 14 m33553439node (@treeBlock_merge 166 7 7 m33553439node m33553439nodes_166 m33553439nodes_173) (@treeBlock_merge 180 7 7 m33553439node m33553439nodes_180 m33553439nodes_187)) (@treeBlock_merge 194 14 14 m33553439node (@treeBlock_merge 194 7 7 m33553439node m33553439nodes_194 m33553439nodes_201) (@treeBlock_merge 208 7 7 m33553439node m33553439nodes_208 m33553439nodes_215)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439lower : Lower 33553439 m33553439stock 10787844 10 :=
  checkedBound (bounds := m33553439bounds) (count := 222) (fuel := 9) (forest := m33553439forest) (links := m33553439links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m32471040lower) m29223936lower) m11906059lower) m29223963lower) m33521695lower) m24894487lower) m31388701lower) m32471070lower) m1047583lower) m32537631lower) m33553408lower) m16235535lower) (dagMovesOfCheck (cert := m33553439cert) (by decide +kernel)) (by decide +kernel) m33553439roots m33553439nodes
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
def m16235520root := rootAt 16235520 10787840 m16235520stock 6 0 m16235520bounds m16235520forest #[] m16235520links
def m16235520node := nodeAt 16235520 10787840 m16235520stock 6 0 m16235520bounds m16235520forest #[] m16235520links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14070784lower) m15153152lower) (by intro i v hv; simp at hv) (by decide +kernel) m16235520roots m16235520nodes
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
def m14694848root := rootAt 14694848 10492096 m14694848stock 4 3 m14694848bounds m14694848forest #[] m14694848links
def m14694848node := nodeAt 14694848 10492096 m14694848stock 4 3 m14694848bounds m14694848forest #[] m14694848links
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
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12595584lower) (by intro i v hv; simp at hv) (by decide +kernel) m14694848roots m14694848nodes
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
def m10824000root := rootAt 10824000 10750016 m10824000stock 4 0 m10824000bounds m10824000forest #[] m10824000links
def m10824000node := nodeAt 10824000 10750016 m10824000stock 4 0 m10824000bounds m10824000forest #[] m10824000links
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
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m338240lower) (by intro i v hv; simp at hv) (by decide +kernel) m10824000roots m10824000nodes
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
def m15153600root := rootAt 15153600 10754240 m15153600stock 6 6 m15153600bounds m15153600forest #[] m15153600links
def m15153600node := nodeAt 15153600 10754240 m15153600stock 6 6 m15153600bounds m15153600forest #[] m15153600links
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
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m405888lower) m338240lower) m10824000lower) m12988800lower) m14694848lower) m15139264lower) m15153152lower) (by intro i v hv; simp at hv) (by decide +kernel) m15153600roots m15153600nodes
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
def m16236000root := rootAt 16236000 10788064 m16236000stock 7 0 m16236000bounds m16236000forest #[] m16236000links
def m16236000node := nodeAt 16236000 10788064 m16236000stock 7 0 m16236000bounds m16236000forest #[] m16236000links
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
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14071200lower) m15153600lower) m16220640lower) m16235520lower) (by intro i v hv; simp at hv) (by decide +kernel) m16236000roots m16236000nodes
def m15153614stock : List Nat := [14, 448, 14336, 458752, 2164802, 4329604, 8659208, 14680064]
def m15153614fact : Nat × List Nat × Nat × Nat := (15153614, m15153614stock, 8, 10754244)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153614lower : Lower 15153614 m15153614stock 10754244 8 :=
  inheritedLower (cut := 15153166) (by decide +kernel) (by decide +kernel) (by decide +kernel) m15153166lower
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495lower : Lower 15744495 m15744495stock 10493156 7 :=
  inheritedLower (cut := 15744015) (by decide +kernel) (by decide +kernel) (by decide +kernel) m15744015lower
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906411lower : Lower 11906411 m11906411stock 10783840 7 :=
  inheritedLower (cut := 11906059) (by decide +kernel) (by decide +kernel) (by decide +kernel) m11906059lower
def m7576807stock : List Nat := [7, 224, 7168, 229376, 1082401, 2164802, 4329604, 7340032]
def m7576807fact : Nat × List Nat × Nat × Nat := (7576807, m7576807stock, 7, 2137316)
def m7576807bounds : BoundsList := []
def m7576807forest : ForestFn := fun i => decodeNode 4 16 (packDigits [0xf900e900d900b90, 0x453286010503440, 0x9404634931c463]) i
def m7576807links : LinksFn := dagLookupLinks (packDigits [0x1a125d234081004, 0xe5a6d5]) (packDigits [0x7c883a421b200b9, 0x2a5010638403418, 0x40c65076342808, 0xc0389634281418, 0x498e1c0a]) 7 3 12 4 1 4
def m7576807root := rootAt 7576807 2137316 m7576807stock 6 11 m7576807bounds m7576807forest #[] m7576807links
def m7576807node := nodeAt 7576807 2137316 m7576807stock 6 11 m7576807bounds m7576807forest #[] m7576807links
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
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) m7576807roots m7576807nodes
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
def m16236015bounds : BoundsList := [m16235535fact, m16220655fact, m16236000fact, m15153614fact, m14071213fact, m15744495fact, m507375fact, m11906411fact, m7576807fact, m492015fact, m14071200fact, m15729135fact, m16220175fact, m16220640fact]
def m16236015forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 324 then (if Nat.blt i 162 then (if Nat.blt i 81 then (if Nat.blt i 40 then (unpack (packDigits [0x20120045e400, 0xc0a80301100c1, 0x362a00cc700632a, 0x8d00a04200a4b00, 0x30d000c31d009, 0x264003ccd80294, 0x98a012636008d04, 0x4000a4d80264004, 0x1692c0580d8169, 0xb0e00294200b0e, 0x80740d801f440, 0x2020010074cd01e, 0x8c074200340840, 0x6334080ca820334, 0x6200980ac2]) 22 i) else (unpack (packDigits [0xd8203280a4cd820, 0xb40441d92c0818, 0xd0400bc0a41d028, 0xca0323360741041, 0xa0d4c5001c38074, 0x353340d8c703632, 0x98803a6340d58a8, 0x2c0d58d835c380e, 0x4031c0070e0359, 0xccd04131e104c5, 0x3361064b0433141, 0x4831510188041, 0x1298a04a32b1019, 0xc328134cd84c640, 0x8d0503371018d84, 0x1]) 22 (i - 40))) else (if Nat.blt i 121 then (unpack (packDigits [0xd0409361498a840, 0x158040553271518, 0x5328160ca055328, 0x8805432b1518d05, 0x91758805d636101, 0x4092c1030e05d62, 0xcd86331d0064dc, 0x34198d086362819, 0x6963618d880636, 0x8e5086393618d8a, 0x34c1b8cdc01c381, 0x4019341b98a06f, 0x1d18d8720421c8d, 0x1c381ca4d872628, 0x636004d0c0]) 22 (i - 81)) else (unpack (packDigits [0xe0016361e58a079, 0x1f80487d1b90030, 0xf01c2000a87f028, 0xcd87f32a1fc0d47, 0xc1fd8d47f6201fc, 0x890401fb0e07f92, 0xca88901c2280a8, 0x2c2258a88931c23, 0x87e3342401087e9, 0xf8d047e328248cd, 0x6421f98a0956361, 0x107ec381fa4d87e, 0x2700209b0361f7d, 0xf01d26cc709c01c, 0x8a09f32827c0a09, 0x1]) 22 (i - 121)))) else (if Nat.blt i 243 then (if Nat.blt i 202 then (unpack (packDigits [0x49b04028c0a49b, 0x26d8a0a53282941, 0xb6202a0ca8a8328, 0xca8ac3141f70e09, 0xa2b0cd8ac31c2b4, 0x7dc382b24b0ac62, 0xcca0b43362ccca4, 0x362cccd0b63422c, 0xb36422cd8a0b86, 0xce504b39362ce4b, 0x34c2fccdc7dc382, 0x47d6342fcca0c0, 0x3158d8c304230cd, 0xdc3830e4d8c3628, 0x6361f4d0c7]) 22 (i - 162)) else (unpack (packDigits [0xe07d6363298a0ca, 0x33c048ce1d90030, 0x202a340078d0040, 0xca0d431e340070d, 0x340c70d632a340, 0xd062a3418a4d062, 0xe4d0dc04233e4b0, 0x2837ccd8cf32a33, 0xe262a33cd04cf3, 0x3d8a0e463633d8d, 0x93633e4d4cf92c3, 0x10cfc4233f0e0cf, 0x3b4020ec02a33bd, 0xc0403bc074ec628, 0x108ec9343c4104e]) 22 (i - 202))) else (if Nat.blt i 283 then (unpack (packDigits [0xa0f56283cccd0f3, 0x3b24d0f36343cd8, 0xb3363b18d0f932a, 0x8d8ec6283ecca0f, 0xc3b24d0ff6423b1, 0x293640a4d0ec92, 0x24d8ec9353b30e1, 0x423b30e0ec9423b, 0x10b03433bd10ecc, 0x300790c01243002, 0x62a4318810c3144, 0xa91301d42e4b10c, 0x4580d11301c4500, 0x3620458c511601e, 0x32a44c0d91]) 22 (i - 243)) else (unpack (packDigits [0xd91392c44d88113, 0x48007d0bc3844e4, 0x30404880ad0b040, 0xd50b3284880712, 0x498ca92631e498, 0x2b03642e4b12662, 0xd8a12c0284b0049, 0x284c0c512b01e4a, 0x12b3294acc61313, 0xd4c69356284ad88, 0x6294ac071376204, 0x790b9344e80dd0b, 0x4f24b13c3364f0c, 0x132a42f0e13c936, 0x8814131d504c514, 0x1]) 22 (i - 283))))) else (if Nat.blt i 486 then (if Nat.blt i 405 then (if Nat.blt i 364 then (unpack (packDigits [0x814662042f0e141, 0x5198c1486365198, 0xb63742d8ad0bc38, 0xe14d9365364b10, 0x25464d90b92d42f, 0x54c385440715263, 0xb0e10b93742c0a1, 0x1c5640215803633, 0x15b02856c075580, 0x60ca15b01c57410, 0x41560101600295, 0x7164042560ca162, 0x5624d1646345900, 0xa328560ca16831e, 0xc385a98816]) 22 (i - 324)) else (unpack (packDigits [0xa558620560cd958, 0x5630e1589425618, 0x404233bd1158c42, 0xd17601d5d00217, 0xc5e4049780345d0, 0x780105ec0797801, 0xc75786245f4c51, 0x205e0c997831e5e, 0x9740355d18a9786, 0xd0ca18631e5d010, 0x6205d0c718832a5, 0xa9746295d24f18a, 0x5d00718e63e5d18, 0x231433a5097492c, 0xca99232864cc799]) 22 (i - 364))) else (if Nat.blt i 445 then (unpack (packDigits [0xa592620648c7195, 0x64a4b19262a6498, 0xd32933b0e192936, 0xcd99d0406780a99, 0x6688d019d328680, 0xa231c690ca9a203, 0x64b1a262a689881, 0x286a98d99d34267, 0x19d9366764b19d6, 0x3bd119dc426770e, 0x337338d31b132b3, 0xd1b33286d0d31b3, 0x6dc109b73413398, 0xb6366dd8d1b962a, 0x92c6dd8a1b]) 22 (i - 405)) else (unpack (packDigits [0xe1b79366de4d5b7, 0x708109c134233b0, 0x5328710c79c1628, 0x4d1c43347118a1c, 0x704c71c932a706, 0xcd6297058d1cb62, 0x58d5c162a7064d1, 0x2a74a4d1c192c70, 0xcce9357064b1d20, 0x618a8cec40758d0, 0x9367640a9d96347, 0x9d86367630e1d9, 0x763109d89347799, 0x36287898d8cef44, 0x8a5e2c3878c0a9e, 0x1]) 22 (i - 445)))) else (if Nat.blt i 567 then (if Nat.blt i 526 then (unpack (packDigits [0xb1e892c33bd11e2, 0x33bd11e89427a24, 0xcc427b00d9ec935, 0xd9f093633bd11e, 0x333a4dccef447c0, 0xf6c3833b101f494, 0x109f8c4233bd11, 0x4433b10ccef447e, 0x1fe0127f47e400f, 0xfccd2000287fc0a, 0x2880c131fe6407, 0x2063347f80d203, 0x7f6531fe3407f99, 0xa33482c0220a034, 0x88340420]) 22 (i - 486)) else (unpack (packDigits [0xd2100298340d20e, 0x84c0de0d036834c, 0xd31c854caa0d334, 0xc521702b85ccd20, 0x68358821731e85c, 0xd6208358a21c33, 0xa4da0d92c8358aa, 0x428880d22201182, 0xa22642888cd2240, 0xa40d60a01d82b10, 0xc428a410a290408, 0xda0a0438281060a, 0x8298a22f3288bcc, 0xdc3882a4da0a92c, 0xd02360108d40d9f]) 22 (i - 526))) else (if Nat.blt i 608 then (unpack (packDigits [0x22390407f710235, 0x8f0076390118e40, 0x90408f80a639028, 0xcaa390438e41063, 0x8910cda3931c908, 0xfdc388e64b23932, 0x4ca249010920109, 0x147f4cd24834092, 0x24f31c7f59024d3, 0x48cd64f340940c5, 0x634950d0a4f6409, 0xaa4f640958d0e4f, 0x9698da4f6349618, 0xc3379719024f628, 0x8aa5c6299718825, 0x1]) 22 (i - 567)) else (unpack (packDigits [0xd26264293e4b25c, 0x93e4d64f92c93e4, 0xfc3893e50a4f936, 0xd026a31d7f710a4, 0xe9a99026c34e9a8, 0x703297f7d3a6a94, 0xd027234e9c0cd2, 0x357f713a7064e9c, 0xa7634e9d8d32763, 0xe8d327a3417f713, 0x34d7f7d3a7a34e9, 0xa2806367f4d3dfd, 0xa0d909fd940a018, 0xdc387f64d283634, 0xd11fdc427f7105f, 0x3]) 22 (i - 608)))))) i; (w &&& 1023, w >>> 10)
def m16236015cert : MoveCertificate := [([([(12684, 0), (1057, 1), (65536, 4), (393216, 5), (32768, 6)], [(2097152, 6), (12582912, 5), (1048576, 4), (2114, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28394c418801, 0x945f09ded4ab9ac, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28394c418801, 0x945f09ded4ab9ac, 0x18]) 5 i.val)))]
def m16236015links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 325 then (if Nat.blt i 162 then (if Nat.blt i 81 then (if Nat.blt i 40 then (unpack (packDigits [0x42502cb00b10005, 0xe004c104c004c00, 0x501050004e104, 0x58005800523052, 0x5e305c105c00582, 0xa60662066006410, 0x107600760076006, 0x7cf07c00782076, 0xae109c909c009a1, 0x200b200b010b000, 0xbe00b260b]) 16 i) else (unpack (packDigits [0xc010c000be10be0, 0xa30c810c420c210, 0xd420d020d000c, 0xec20dc80d820d8, 0xf240f010f000f00, 0xa10fa00fa00fa00, 0x11470fcc0fc00f, 0x128012801223122, 0x2c012a112811280, 0x811323132012c31, 0x13c213a113a013]) 16 (i - 40))) else (if Nat.blt i 121 then (unpack (packDigits [0x4aa14a014051400, 0x611660164115e31, 0x216c41682168016, 0x186118601787174, 0x9ab192418851880, 0xa01b621b601b031, 0x21c001bc21ba11b, 0x1c871c611c411c0, 0xe271dc31dc01d63, 0x631f411f021f001, 0x1fe41fc11f]) 16 (i - 81)) else (unpack (packDigits [0x2ea22e021e8206c, 0x412748260a242f2, 0x28612860286028, 0x288028802880288, 0x920290128842880, 0x802961296029222, 0x229a329a0298129, 0x2ae12a642a412a0, 0xbc12b822b422b02, 0xc02dc02d822bed2, 0x2e412e402dc42d]) 16 (i - 121)))) else (if Nat.blt i 243 then (if Nat.blt i 202 then (unpack (packDigits [0xec42ec02e632e60, 0x802f692f602f412, 0x230c73082308030, 0x320231e131e031a, 0x3c3324c32403240, 0x843480344234213, 0x235613503350034, 0x360635e135c1358, 0x7c73744372136c3, 0x43392138a438a03, 0x39c439a139]) 16 (i - 162)) else (unpack (packDigits [0xce83cc13bc83a4c, 0x60426840cd3df73, 0x43814380436143, 0x43e043e043a243a, 0x4214420440143e1, 0xa14462444144404, 0x3450144c244c044, 0x45c245a14581452, 0x680466146414602, 0xc148c048a146914, 0x494048e348e048]) 16 (i - 202))) else (if Nat.blt i 284 then (unpack (packDigits [0x9e049c149c04944, 0x404a214a0149e14, 0x14a804a804a424a, 0x4ae04ae04aa24a8, 0xba14ba04b814ae5, 0x234c204be24bc14, 0x4ee74cb24c814c, 0x4fc04fc04fc04fc, 0xc14fc84fc04fc0, 0x40514050e350e05, 0x51425140514051]) 16 (i - 243)) else (unpack (packDigits [0x1c051c051a15181, 0x4151e351e051c15, 0x52a85262526052, 0x53e153e053a253a, 0x540554055025408, 0x805561554155405, 0x55c555c0558255, 0x568056805661566, 0x7a156c756c05682, 0xe957e057c157c05, 0x59005900590057]) 16 (i - 284))))) else (if Nat.blt i 487 then (if Nat.blt i 406 then (if Nat.blt i 365 then (unpack (packDigits [0x9e259e059075900, 0x635a415a405a215, 0x15bc05bc05ac85a, 0x5d405d025be95bc, 0xdc75da15d815d42, 0xc360c060a15eb05, 0x161406121612060, 0x61a461a06162614, 0x2c062c062636222, 0xe962e062c162c06, 0x6400640062]) 16 (i - 325)) else (unpack (packDigits [0x441642164016400, 0xd064a1648164616, 0xb672066e266c164, 0x68c168c06882672, 0x942692168e268e0, 0xc169c069a169816, 0x16a236a2069e269, 0x6b036ae16aa26a8, 0xc436c026ba36b62, 0x2c6ce26cc16ca16, 0x6ee26ee06ea26d]) 16 (i - 365))) else (if Nat.blt i 446 then (unpack (packDigits [0xf816f426f216f20, 0xed6fc16fa16fa06, 0x71a271a071816f, 0x72e272e071e871e, 0x360734173217320, 0x42742173a473627, 0x174e174c1748274, 0x760675a37524750, 0x80e7784774276c4, 0x657a4179e379c17, 0x7b427b027a]) 16 (i - 406)) else (unpack (packDigits [0xc8e7c427be37b83, 0x27e657e607e417, 0x37f827f427f407f, 0x80a1804380217fc, 0x1c58182814280c4, 0x808380828882618, 0xd846283c5838283, 0x87418740864884a, 0x800878487618760, 0x6888cd888288048, 0x8b628b608b608a]) 16 (i - 446)))) else (if Nat.blt i 568 then (if Nat.blt i 527 then (unpack (packDigits [0xd428d408beb8ba2, 0x38ee18daa8d818, 0x190c18fa98f628f, 0x928291a7910590e, 0x5a1940d940092ca, 0xdd964c95e395c19, 0x9c419c029b6597, 0x9ce19c839c619c6, 0xd819d619d039d00, 0x80a0619df49da29, 0xa221a08da0]) 16 (i - 487)) else (unpack (packDigits [0x261a260a241a240, 0xc0a2a1a2a0a281a, 0xa3c0a3c0a2c8a2, 0xa400a3c2a3c0a3c, 0x481a461a422a401, 0x80a561a541a4a5a, 0x6a5a2a5a0a581a5, 0xa6a0a6a0a6a0a5e, 0x800a7a3a705a6a3, 0xe2a864a822a801a, 0xa9a0a981a923a8]) 16 (i - 527))) else (if Nat.blt i 609 then (unpack (packDigits [0xc20ac20a9b4a9a0, 0x80ac42ac40ac21a, 0xacc1acc0ac82ac, 0xad00ad00ace1ace, 0xe01ada3ad05ad00, 0xe1ae83ae42ae21a, 0x2b1a1b162af13ae, 0xb281b223b201b1c, 0x320b301b2e1b2a2, 0x21b3acb381b323b, 0xb541b540b540b5]) 16 (i - 568)) else (unpack (packDigits [0x601b5e1b583b561, 0x2b6c2b663b622b, 0x2b862b787b742b7, 0xb941b902b8e1b8a, 0xae0bac1ba63b968, 0x3bb08bb00bae1b, 0x2bc68bc60bc60bc, 0xbde6bdc1bda1bd6, 0xc1c0a1c024beac, 0xe3c1a2c181c0e5c, 0xc383c2e5c245c1]) 16 (i - 609)))))) (fun i : Nat => if Nat.blt i 783 then (if Nat.blt i 391 then (if Nat.blt i 195 then (if Nat.blt i 97 then (if Nat.blt i 48 then (unpack (packDigits [0x1d90f81b9000179, 0x3f81f999a1e919a, 0x42038036002012, 0x7e31c068314802, 0x3410da3370c431d, 0xee3438e23420e2, 0x9408f09360f0636, 0xf6c388c494287e, 0x40868f448dac43, 0x1631d012042004, 0x63602034101c336, 0x2a940028936022, 0xf44034c38032942, 0x802a006011036, 0x92c00e62a00a32a, 0xc31c00c31c010, 0x340006040014634, 0x804001a940018, 0x4001831c01e640, 0xa]) 24 i) else (if Nat.blt i 72 then (unpack (packDigits [0x34026640024628, 0x2462800e04000c, 0x32a01a31d02c036, 0x2e92c02662a01e, 0x40014034030c38, 0x3a00802e940010, 0x2905801103e010, 0x6004101c03505c, 0x636062336860042, 0x83e640862]) 24 (i - 48)) else (unpack (packDigits [0xc3885c942858642, 0x83af4481cc42066, 0x1d04000803c334, 0x4a33404832a044, 0x92c054636050336, 0x83cc3881e936056, 0x8046334042034, 0x4c02b046011042, 0x92c04e62084632a, 0x52328052328842]) 24 (i - 72)))) else (if Nat.blt i 146 then (if Nat.blt i 121 then (unpack (packDigits [0x64005a02804e334, 0x5a010852334850, 0x2885464005e040, 0x6432800803405e, 0x640056010848340, 0x83603603a02a856, 0x63407062a06a32a, 0x7a92c078636072, 0x33406c31c07cc38, 0x6c31c06e]) 24 (i - 97)) else (unpack (packDigits [0x62006e31e03c01e, 0x74634076c38074, 0x31482a03603e02a, 0x9232b08e315080, 0x6340a262a09e337, 0xc092c0b86360a6, 0x1e872c380c2937, 0x8231e830036040, 0x62008a336084334, 0x42012876c3808c]) 24 (i - 121))) else (if Nat.blt i 170 then (unpack (packDigits [0x33408892c086314, 0x44028090640086, 0x1c096640094628, 0x9c636098336046, 0x3409a32809a328, 0x8260360a063482c, 0x93609431d082314, 0x4a01e86ec380a4, 0x31f090315084314, 0xa8327096]) 24 (i - 146)) else (unpack (packDigits [0x62b0b66200b432b, 0x89092d88492c896, 0x6340ae3280aa010, 0xb03280ac3280b2, 0x1e0b031c0ac010, 0xb232409831e04c, 0x92c086314898629, 0x8a31405001e886, 0x6290ba6200a0329, 0xbec380a46350bc]) 24 (i - 170))))) else (if Nat.blt i 293 then (if Nat.blt i 244 then (if Nat.blt i 219 then (unpack (packDigits [0x31482e03605201c, 0xba6360b663408c, 0x40054028874c38, 0xa46400bc63481e, 0x336832042058036, 0xce6200ca3420c6, 0x9400d49360d0636, 0xd8c380d69428b8, 0x62805a028878f44, 0x8bc6400c8]) 24 (i - 195)) else (unpack (packDigits [0x6400cc634814034, 0x8a46400d26288be, 0x3340d26280c8328, 0x5c0348ba9400cc, 0x34c0c631c01c040, 0xe09340d06400dc, 0x3405e0288c294c, 0xc831c0de628008, 0x100d26280de340, 0xe4042060036004]) 24 (i - 219))) else (if Nat.blt i 268 then (unpack (packDigits [0x9360e66360dc336, 0xa0100ecc380ea, 0x1000c0100e8628, 0xe86280de32800e, 0x40012010010010, 0x8ca9400ca31c812, 0x314828042022012, 0xe63410d033506a, 0x6360f26288ea342, 0x8a26400f4]) 24 (i - 244)) else (unpack (packDigits [0xf448e09428d4642, 0x824036024012870, 0x3350d231d06c314, 0x8d29368e83360e8, 0x4203401286cc38, 0xc031c07a314834, 0x3420ec3410d831d, 0x8d89428c09408ec, 0x360fa01287af44, 0x1563148fa042134]) 24 (i - 268)))) else (if Nat.blt i 342 then (if Nat.blt i 317 then (unpack (packDigits [0x34117c337164329, 0x190343984342184, 0x936964642192636, 0x97cc43198c38992, 0x400fc028956f44, 0x12233611e042110, 0x642128636126341, 0x130c3812e93612c, 0x350fe02a132f44, 0x10432a102]) 24 (i - 293)) else (unpack (packDigits [0x635108620106336, 0x10ec3810c92c10a, 0x2a10001c10001c, 0x11a62a11632a112, 0x1c11401c11c92c, 0x11831c11831c114, 0x400fe01c120334, 0x100010124328112, 0x1c102028114034, 0x124328116040104]) 24 (i - 317))) else (if Nat.blt i 366 then (unpack (packDigits [0x1c11803412a628, 0x11a040120034106, 0x4010c02812a628, 0x13600810e03411c, 0x3514402913c01d, 0x948042148041122, 0x62893c34214e328, 0x154c3894494294e, 0x1c936f44922c42, 0x13a31c138]) 24 (i - 342)) else (unpack (packDigits [0x3280fe03413e028, 0x10001c142628140, 0x63414604013e01c, 0x112034146028142, 0x1c14c62814a328, 0x140011138008114, 0x3614a03512401d, 0x15262015032a94c, 0x33493ac38942936, 0x13602a952634152]) 24 (i - 366)))))) else (if Nat.blt i 587 then (if Nat.blt i 489 then (if Nat.blt i 440 then (if Nat.blt i 415 then (unpack (packDigits [0x33615832a932036, 0x16092c15e62a15c, 0x31c13801c162c38, 0x13a01c90e02815a, 0x360fc01015a31c, 0x16633692c04213c, 0x64216e63616a342, 0x17693617492c172, 0xf4417ac38178941, 0x13e02895c]) 24 (i - 391)) else (unpack (packDigits [0x1c1683280fe034, 0x16c334920034100, 0x328140028104010, 0x106010170628168, 0x1016c334906034, 0x170628142028108, 0x3410c01010a010, 0x166328122040144, 0x94018263417e34c, 0x112034146028176]) 24 (i - 415))) else (if Nat.blt i 464 then (unpack (packDigits [0x2811401c180328, 0x18034016831c124, 0x36110010170628, 0x17e336186042148, 0xc3818c936188636, 0x14a02811601018e, 0x1018a628180328, 0x14c02811a010118, 0x1011c01018a628, 0x91e04011e]) 24 (i - 440)) else (unpack (packDigits [0x1296a64016a328, 0x92e04214e028128, 0x32916e31d158314, 0x98c342188341182, 0xc42196636194628, 0x12a01295ef44976, 0x32915a31492a036, 0x98a33618a335170, 0x1c95ac38970636, 0x930042130012150]) 24 (i - 464)))) else (if Nat.blt i 538 then (if Nat.blt i 513 then (unpack (packDigits [0x34117a329160314, 0x97a64298e34218e, 0x2a19c012960f44, 0x2ae0362140341d6, 0x3293223142e6042, 0x36433736032b338, 0x34338034236c341, 0x3c26363ae62a3aa, 0x9363d69353ce92c, 0x3e49373de]) 24 (i - 489)) else (unpack (packDigits [0xc423eac383e6943, 0x3f6f443f4c433ee, 0x32a1b604219e040, 0x1c03411bc3361ba, 0x92c1c66361c262a, 0x1ce9361cc9351ca, 0xf441d2c421d0c38, 0x1a202a1a001e1d4, 0x6201aa32a1a631e, 0x1b262a1b06291ae]) 24 (i - 513))) else (if Nat.blt i 562 then (unpack (packDigits [0x3281a401c1b492c, 0x1ac31c1a401c1a8, 0x9341ac31c1a831c, 0x1a20401a00401b8, 0x401a40341be328, 0x1a80341c46341a6, 0x6281be3281aa040, 0x1ae0401ac0341c8, 0x401c46281b0040, 0x1c86281b2]) 24 (i - 538)) else (unpack (packDigits [0x81b80341b4040, 0x1ba0291dc01d1d8, 0x32a1e40421e0041, 0x1fa6361f43361f0, 0x93420092c1fc642, 0x20a936208935202, 0xc4220ec3820c942, 0x1da628212f44210, 0x281de01c1de040, 0x1e63341e29341a0]) 24 (i - 562))))) else (if Nat.blt i 685 then (if Nat.blt i 636 then (if Nat.blt i 611 then (unpack (packDigits [0x9341ec6341e8628, 0x1ea6281ea6281ee, 0x3281f26341ea628, 0x1f63281f86281f6, 0x81fe9341e6034, 0x1e80361e20351da, 0x28206c38204936, 0x1f83281f23281ea, 0x342049401ec034, 0x1fe6341ee]) 24 (i - 587)) else (unpack (packDigits [0x8206c40204940, 0x23e01f22401d216, 0x3624a03524202b, 0x27631e272037254, 0x62928a62028032a, 0x29663729462b202, 0x93629e92d29892c, 0x2acc382aa9372a0, 0x31421a01e218012, 0x21e6201da31d21c]) 24 (i - 611))) else (if Nat.blt i 660 then (unpack (packDigits [0x2a22292c22062a, 0x23203622a034226, 0x92c23662023432a, 0x23cc3823a936238, 0x31422c01e22801c, 0x22801c23062022e, 0x3422e03422c034, 0x22601c240040230, 0x1c248328244040, 0x228010246]) 24 (i - 636)) else (unpack (packDigits [0x1e22a01c246034, 0x24c31e24402a240, 0x62925062024e32a, 0x22c01025292c1e2, 0x1223001c24601c, 0x25e31425c01e256, 0x6202643291e831d, 0x270629268628266, 0x32825a628258028, 0x258010262318260]) 24 (i - 660)))) else (if Nat.blt i 734 then (if Nat.blt i 709 then (unpack (packDigits [0x31425a0121ea628, 0x1ea31d26a31a260, 0x1c26e01c26c620, 0x218008274934232, 0x33625603624c035, 0x27c93627a92c278, 0x2825802827ec38, 0x23401121a00825a, 0x3624e03524801d, 0x28231425c]) 24 (i - 685)) else (unpack (packDigits [0xc3828662028431d, 0x25003521c008288, 0x62028231e25e036, 0x292c3828e63628c, 0x28290630260028, 0x264034284328262, 0x820494027831c, 0x25203523801d21e, 0x62027a31e266036, 0x29cc3829a93628c]) 24 (i - 709))) else (if Nat.blt i 758 then (unpack (packDigits [0x1d220008286334, 0x27402926802823a, 0x63228e62027c31e, 0x2a6c382046352a2, 0x2826a0282a401c, 0x26e02826c3342a8, 0x29222008270034, 0x28863627e62a23c, 0xc3820693529292c, 0x2b000829c]) 24 (i - 734)) else (unpack (packDigits [0x352be0292b401d, 0x2c60422c20411bc, 0x3362d23282ce31e, 0x2dc6292da6202d8, 0xc382de94220a635, 0x2e4f442e2c422e0, 0x402b60282b201c, 0x2ba01c2bc3282b8, 0x402b601c2ba034, 0x2c00282b801c2c0]) 24 (i - 758))))))) else (if Nat.blt i 1175 then (if Nat.blt i 979 then (if Nat.blt i 881 then (if Nat.blt i 832 then (if Nat.blt i 807 then (unpack (packDigits [0x102c43281a2034, 0x2c801c1a401c2ba, 0x3282cc9342ca634, 0x2bc0112b20082d0, 0x362c40351be01d, 0x1f831d1503142c8, 0x31c2d6c382d4620, 0x2ca0342d031c150, 0x6342cc0342d4334, 0x2e80082d6]) 24 (i - 783)) else (unpack (packDigits [0x352ee0342ea01d, 0x30a31e308042306, 0x62931262030e32a, 0x31a63e31862a316, 0x94031e92c20c641, 0x3209422e29412a0, 0x9402ec034220634, 0x2f401e2f001223a, 0x31e2fc31d2f8314, 0x1ec3293003262fe]) 24 (i - 807))) else (if Nat.blt i 856 then (unpack (packDigits [0x629268628302620, 0x2f201c30462a2cc, 0x3282f601025a628, 0x26231c2fa624260, 0x101ea6282f2010, 0x26a31826a6282f6, 0x342749342ec01c, 0x27c94030c3282f0, 0x31c2f40342f2028, 0x2f6028310]) 24 (i - 832)) else (unpack (packDigits [0x93c28e6402f8034, 0x2906282fa034314, 0x94030c31c2fc034, 0x31031c2fe034204, 0x94030003431c01c, 0x3020342a46342a2, 0x1e2a2630304028, 0x2b002a2160281d8, 0x32a32431e2e8036, 0x32e62932c620328]) 24 (i - 856)))) else (if Nat.blt i 930 then (if Nat.blt i 905 then (unpack (packDigits [0x93633292c33062a, 0x218028336c38334, 0x31c2b201c326328, 0x1da02821c01c32a, 0x4032a31c32631c, 0x33a02a222034220, 0x422b4036224034, 0x34234033e3362ea, 0x92c352636350342, 0x358936356]) 24 (i - 881)) else (unpack (packDigits [0xf4435cc4235ac38, 0x2b602833c04035e, 0x2833c01e340328, 0x3440362b802a22a, 0x62a34a62034632a, 0x2ba01c34e92c34c, 0x31c22e01c34831c, 0x2ec034232028348, 0x3403403282bc028, 0x348334354628346]) 24 (i - 905))) else (if Nat.blt i 954 then (unpack (packDigits [0x34034a340236028, 0x34e34035462834c, 0x2823c04023a040, 0x23e0401ba0341dc, 0x281de01c36234c, 0x2be0342400341a0, 0x34c33e3281bc040, 0x35894036a634366, 0x3281a20342c0028, 0x34c634368]) 24 (i - 930)) else (unpack (packDigits [0x2834831c1a401c, 0x36834034031c1be, 0x2a19e010354628, 0x2c203624a0341e0, 0x32a34232836e042, 0x37062a366336362, 0x93537892c374636, 0x37ec3837c93637a, 0x341a601034401c, 0x1a801037263424c]) 24 (i - 954))))) else (if Nat.blt i 1077 then (if Nat.blt i 1028 then (if Nat.blt i 1003 then (unpack (packDigits [0x31c2c40281aa010, 0x376628368328346, 0x103483281ac010, 0x1b00102500281ae, 0x103726281e2034, 0x37662834c3341b2, 0x1e34e3281b4010, 0x2c602a2540281e4, 0x31e3820422ee034, 0x39032a386]) 24 (i - 979)) else (unpack (packDigits [0x62a398629394620, 0x3a092c39e63539c, 0x6283a89353a2934, 0x2f0034256028384, 0x93438c334388328, 0x38a6282f202838e, 0x2838a62825801c, 0x2c801c38a32825a, 0x2839231c2f4034, 0x2f803425e01c2f6]) 24 (i - 1003))) else (if Nat.blt i 1052 then (unpack (packDigits [0x28260028396634, 0x38831c2fc0341e8, 0x31c1ea02839a934, 0x39231c2fe03438a, 0x342640281e601c, 0x39a93438c31c1ec, 0x281ee01e302034, 0x3840363a402a268, 0x62939662038e31e, 0x3a692c39a]) 24 (i - 1028)) else (unpack (packDigits [0x102cc0342ca028, 0x3060402720341b6, 0x103acc40350328, 0x1c20122740341b8, 0x422ce036276034, 0x37034132431430a, 0x6363b0634386342, 0xf4c383ba6423b8, 0x123c0f443bec42, 0x30c0363b202a1c4]) 24 (i - 1052)))) else (if Nat.blt i 1126 then (if Nat.blt i 1101 then (unpack (packDigits [0x336372335326314, 0x3b6c383b4936388, 0x282d002838a328, 0x3bc93438c334278, 0x33427c0403b4940, 0x3b46403bc63438e, 0x123b694027e040, 0x2d20281f401e1c6, 0x31d32831430e042, 0x36a329352]) 24 (i - 1077)) else (unpack (packDigits [0x620390342374341, 0x3ca6293c4628196, 0x2a1c80123ccf44, 0x32a3143100363c6, 0x336376335354329, 0x1f601c3c8c38392, 0x9342d60341f8034, 0x28a0281ca0123c8, 0x3143120422da02a, 0x39434237834132c]) 24 (i - 1101))) else (if Nat.blt i 1150 then (unpack (packDigits [0x9423d092c19662a, 0x28e0403d4f443d2, 0x12292034396334, 0x3d80362020341cc, 0x34132e314316042, 0x3b062839834237a, 0x31c3dcf443dac42, 0x39a3342040403b2, 0x9342060403b4628, 0x1ce0123b6]) 24 (i - 1126)) else (unpack (packDigits [0x3143180423e0036, 0x37c341358335330, 0xf443c462839c342, 0x3c89343c631c3e2, 0x402dc0341fa028, 0x3ca6343b862820a, 0x4c2960341fc028, 0x3ba62839e34020c, 0x283dac4c3e8c40, 0x1d00123bc6281fe]) 24 (i - 1150)))))) else (if Nat.blt i 1371 then (if Nat.blt i 1273 then (if Nat.blt i 1224 then (if Nat.blt i 1199 then (unpack (packDigits [0x31431e04220e02a, 0x37e34135a329332, 0x92c0f462a3a0342, 0x1d20123ecf443d0, 0x422a004021002a, 0x35c3293343143f0, 0x62a3ac3353a2334, 0x3e89353d292c3be, 0x283f2f443da941, 0x3a66403a4]) 24 (i - 1175)) else (unpack (packDigits [0x3402e204c2de034, 0x2120361d40123a8, 0x3142e40422ac040, 0x3c093635e335336, 0xc413d4c383cc942, 0x3ecf443e2c423dc, 0x364120343fa012, 0x48e042470040468, 0x31c498314bfa04e, 0x4de3294d231d49c]) 24 (i - 1199))) else (if Nat.blt i 1248 then (unpack (packDigits [0x34d4f23414ea335, 0x4fc34fcfa34e4fa, 0x64e5046424fe636, 0xd04942cfe936cde, 0xc38cd294ec9c94c, 0x50ec4250cc4150a, 0xf4e510f44ceac4e, 0x3fc028c99250cf2, 0x34040a33440404c, 0x41094c40e]) 24 (i - 1224)) else (unpack (packDigits [0x3344026403fe028, 0x40602840001c400, 0x334402640408034, 0x4060403fe01c400, 0x4040003440c640, 0x40c328402040408, 0x11418010414008, 0x40a02944e01d442, 0x42458041450035, 0x45c33645a043c58]) 24 (i - 1248)))) else (if Nat.blt i 1322 then (if Nat.blt i 1297 then (unpack (packDigits [0x640c5c636c4e342, 0x46292cc42642c18, 0xc38c0a942464936, 0xc14f44c50c42466, 0x2941a008416334, 0x42403742203641e, 0x33642c33442832a, 0x43c62a43a620436, 0x93643e92cc0c636, 0xc16c38440]) 24 (i - 1273)) else (unpack (packDigits [0x32842033441c034, 0x42a31c426334c00, 0x2b42001d41c008, 0x43231e43031442e, 0x92cc2062a434620, 0x438628426029c1c, 0x33442a31c430334, 0x438328434334432, 0x640446042444034, 0x44cc4244a642c36]) 24 (i - 1297))) else (if Nat.blt i 1346 then (unpack (packDigits [0x34448334c38334, 0xc226403fe028448, 0x42452040444010, 0xc4c642c40640454, 0x34406028456c42, 0x446010c22640452, 0xc40c46640454034, 0x45e328456c4cc54, 0x334460628c28340, 0x43a010c2a]) 24 (i - 1322)) else (unpack (packDigits [0x32843c010c3a640, 0xc3c640c60628460, 0x10c3e64043e010, 0x46ec40c6a64c46a, 0x1147200846c340, 0x47a02947601d474, 0x4247e04140e035, 0x48232a480043c7e, 0x62ac76342486336, 0xc74642c86636c82]) 24 (i - 1346))))) else (if Nat.blt i 1469 then (if Nat.blt i 1420 then (if Nat.blt i 1395 then (unpack (packDigits [0x94246e93548a92c, 0xc0ec4248cc38c7a, 0x1c478028c72f44, 0x47c02847c040478, 0x32848431c408034, 0x496334490010488, 0x940c9064cc96634, 0x494340492328464, 0x32842a31c43c634, 0xc92340432]) 24 (i - 1371)) else (unpack (packDigits [0x34414028460628, 0x41601c49a640472, 0x3646a02a418028, 0x49e314c10042490, 0x3434a63424a2335, 0x4b26364ae62a4aa, 0x92c4c26424b6640, 0x4ca9364c89354c6, 0xc424cec384cc942, 0x41a01cc9af444d0]) 24 (i - 1395))) else (if Nat.blt i 1444 then (unpack (packDigits [0x2841c0104a0340, 0x42001c4a464041e, 0x634c0203442201c, 0x424028c000284a8, 0x63442601c4ac640, 0x49202842801c4b0, 0x1c42a0284b4628, 0x49402a46c01e42c, 0x3374a43294a0314, 0x4ba6204b8]) 24 (i - 1420)) else (unpack (packDigits [0x92c4be62a4bc629, 0xca0c38ca49364c0, 0x1c43202842e01c, 0x4ac33543601c434, 0x64043801c4c4934, 0x4bc6404b06284ba, 0x6404b462843c034, 0x4a8334c0c0404be, 0x284c064043e028, 0x4420344c4634440]) 24 (i - 1444)))) else (if Nat.blt i 1518 then (if Nat.blt i 1493 then (unpack (packDigits [0x34e4d4340474040, 0x4da94ecc294c4d6, 0x6404440284dcf4e, 0x4d8640446028cc4, 0x34044a02844801c, 0x3fc01044c0344d8, 0x33447604044e034, 0x4e664e4e234e4e0, 0x284e8c4eca694c, 0x4780343fe]) 24 (i - 1469)) else (unpack (packDigits [0x3404e4340ca8640, 0x47a04040a0344e4, 0x34e4ec34c4e0328, 0xccc94cce864e4ee, 0x344060284f0c4e, 0x450034ca864047c, 0x34c4d431c40e040, 0xcd094c4f634e4f4, 0x284f8f4ecdc94e, 0x454028408034452]) 24 (i - 1493))) else (if Nat.blt i 1542 then (unpack (packDigits [0x34404010456034, 0x4ec33447e040458, 0x34ca694c4f4340, 0x4d631c48004045a, 0x3404ee3344e2328, 0xcd694cce264c4f6, 0xf4c4f0c58ceec4c, 0x4820404f8f58cf6, 0x940cae64c500628, 0x484034502]) 24 (i - 1518)) else (unpack (packDigits [0x3445c028cb0640, 0xcb264c506634496, 0x3445e01c508934, 0x48a034cb4640460, 0x40cc694c4c631c, 0x5026344c831c46e, 0x40cc894cd02934, 0x5086344ca31c464, 0x34cca94cd08934, 0xcce94c4ce31c466]) 24 (i - 1542)))))))) 5 13 6 p t).map (fun q => (q.1 &&& 1023, q.1 >>> 10))
def m16236015root := rootAt 16236015 10788068 m16236015stock 9 649 m16236015bounds m16236015forest (dagMoves m16236015cert) m16236015links
def m16236015node := nodeAt 16236015 10788068 m16236015stock 9 649 m16236015bounds m16236015forest (dagMoves m16236015cert) m16236015links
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
theorem m16236015nodes_0 : treeBlock 0 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_10 : treeBlock 10 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_20 : treeBlock 20 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_30 : treeBlock 30 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_40 : treeBlock 40 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_50 : treeBlock 50 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_60 : treeBlock 60 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_70 : treeBlock 70 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_81 : treeBlock 81 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_91 : treeBlock 91 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_101 : treeBlock 101 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_111 : treeBlock 111 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_121 : treeBlock 121 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_131 : treeBlock 131 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_141 : treeBlock 141 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_151 : treeBlock 151 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_162 : treeBlock 162 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_172 : treeBlock 172 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_182 : treeBlock 182 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_192 : treeBlock 192 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_202 : treeBlock 202 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_212 : treeBlock 212 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_222 : treeBlock 222 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_232 : treeBlock 232 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_243 : treeBlock 243 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_253 : treeBlock 253 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_263 : treeBlock 263 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_273 : treeBlock 273 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_283 : treeBlock 283 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_293 : treeBlock 293 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_303 : treeBlock 303 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_313 : treeBlock 313 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_324 : treeBlock 324 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_334 : treeBlock 334 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_344 : treeBlock 344 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_354 : treeBlock 354 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_364 : treeBlock 364 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_374 : treeBlock 374 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_384 : treeBlock 384 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_394 : treeBlock 394 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_405 : treeBlock 405 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_415 : treeBlock 415 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_425 : treeBlock 425 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_435 : treeBlock 435 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_445 : treeBlock 445 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_455 : treeBlock 455 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_465 : treeBlock 465 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_475 : treeBlock 475 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_486 : treeBlock 486 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_496 : treeBlock 496 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_506 : treeBlock 506 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_516 : treeBlock 516 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_526 : treeBlock 526 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_536 : treeBlock 536 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_546 : treeBlock 546 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_556 : treeBlock 556 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_567 : treeBlock 567 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_577 : treeBlock 577 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_587 : treeBlock 587 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_597 : treeBlock 597 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_608 : treeBlock 608 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_618 : treeBlock 618 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_628 : treeBlock 628 10 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes_638 : treeBlock 638 11 m16236015node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015nodes : treeBlock 0 649 m16236015node = true := (@treeBlock_merge 0 324 325 m16236015node (@treeBlock_merge 0 162 162 m16236015node (@treeBlock_merge 0 81 81 m16236015node (@treeBlock_merge 0 40 41 m16236015node (@treeBlock_merge 0 20 20 m16236015node (@treeBlock_merge 0 10 10 m16236015node m16236015nodes_0 m16236015nodes_10) (@treeBlock_merge 20 10 10 m16236015node m16236015nodes_20 m16236015nodes_30)) (@treeBlock_merge 40 20 21 m16236015node (@treeBlock_merge 40 10 10 m16236015node m16236015nodes_40 m16236015nodes_50) (@treeBlock_merge 60 10 11 m16236015node m16236015nodes_60 m16236015nodes_70))) (@treeBlock_merge 81 40 41 m16236015node (@treeBlock_merge 81 20 20 m16236015node (@treeBlock_merge 81 10 10 m16236015node m16236015nodes_81 m16236015nodes_91) (@treeBlock_merge 101 10 10 m16236015node m16236015nodes_101 m16236015nodes_111)) (@treeBlock_merge 121 20 21 m16236015node (@treeBlock_merge 121 10 10 m16236015node m16236015nodes_121 m16236015nodes_131) (@treeBlock_merge 141 10 11 m16236015node m16236015nodes_141 m16236015nodes_151)))) (@treeBlock_merge 162 81 81 m16236015node (@treeBlock_merge 162 40 41 m16236015node (@treeBlock_merge 162 20 20 m16236015node (@treeBlock_merge 162 10 10 m16236015node m16236015nodes_162 m16236015nodes_172) (@treeBlock_merge 182 10 10 m16236015node m16236015nodes_182 m16236015nodes_192)) (@treeBlock_merge 202 20 21 m16236015node (@treeBlock_merge 202 10 10 m16236015node m16236015nodes_202 m16236015nodes_212) (@treeBlock_merge 222 10 11 m16236015node m16236015nodes_222 m16236015nodes_232))) (@treeBlock_merge 243 40 41 m16236015node (@treeBlock_merge 243 20 20 m16236015node (@treeBlock_merge 243 10 10 m16236015node m16236015nodes_243 m16236015nodes_253) (@treeBlock_merge 263 10 10 m16236015node m16236015nodes_263 m16236015nodes_273)) (@treeBlock_merge 283 20 21 m16236015node (@treeBlock_merge 283 10 10 m16236015node m16236015nodes_283 m16236015nodes_293) (@treeBlock_merge 303 10 11 m16236015node m16236015nodes_303 m16236015nodes_313))))) (@treeBlock_merge 324 162 163 m16236015node (@treeBlock_merge 324 81 81 m16236015node (@treeBlock_merge 324 40 41 m16236015node (@treeBlock_merge 324 20 20 m16236015node (@treeBlock_merge 324 10 10 m16236015node m16236015nodes_324 m16236015nodes_334) (@treeBlock_merge 344 10 10 m16236015node m16236015nodes_344 m16236015nodes_354)) (@treeBlock_merge 364 20 21 m16236015node (@treeBlock_merge 364 10 10 m16236015node m16236015nodes_364 m16236015nodes_374) (@treeBlock_merge 384 10 11 m16236015node m16236015nodes_384 m16236015nodes_394))) (@treeBlock_merge 405 40 41 m16236015node (@treeBlock_merge 405 20 20 m16236015node (@treeBlock_merge 405 10 10 m16236015node m16236015nodes_405 m16236015nodes_415) (@treeBlock_merge 425 10 10 m16236015node m16236015nodes_425 m16236015nodes_435)) (@treeBlock_merge 445 20 21 m16236015node (@treeBlock_merge 445 10 10 m16236015node m16236015nodes_445 m16236015nodes_455) (@treeBlock_merge 465 10 11 m16236015node m16236015nodes_465 m16236015nodes_475)))) (@treeBlock_merge 486 81 82 m16236015node (@treeBlock_merge 486 40 41 m16236015node (@treeBlock_merge 486 20 20 m16236015node (@treeBlock_merge 486 10 10 m16236015node m16236015nodes_486 m16236015nodes_496) (@treeBlock_merge 506 10 10 m16236015node m16236015nodes_506 m16236015nodes_516)) (@treeBlock_merge 526 20 21 m16236015node (@treeBlock_merge 526 10 10 m16236015node m16236015nodes_526 m16236015nodes_536) (@treeBlock_merge 546 10 11 m16236015node m16236015nodes_546 m16236015nodes_556))) (@treeBlock_merge 567 41 41 m16236015node (@treeBlock_merge 567 20 21 m16236015node (@treeBlock_merge 567 10 10 m16236015node m16236015nodes_567 m16236015nodes_577) (@treeBlock_merge 587 10 11 m16236015node m16236015nodes_587 m16236015nodes_597)) (@treeBlock_merge 608 20 21 m16236015node (@treeBlock_merge 608 10 10 m16236015node m16236015nodes_608 m16236015nodes_618) (@treeBlock_merge 628 10 11 m16236015node m16236015nodes_628 m16236015nodes_638))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015lower : Lower 16236015 m16236015stock 10788068 10 :=
  checkedBound (bounds := m16236015bounds) (count := 649) (fuel := 9) (forest := m16236015forest) (links := m16236015links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16220640lower) m16220175lower) m15729135lower) m14071200lower) m492015lower) m7576807lower) m11906411lower) m507375lower) m15744495lower) m14071213lower) m15153614lower) m16236000lower) m16220655lower) m16235535lower) (dagMovesOfCheck (cert := m16236015cert) (by decide +kernel)) (by decide +kernel) m16236015roots m16236015nodes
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
def m32472000root := rootAt 32472000 10754240 m32472000stock 7 29 m32472000bounds m32472000forest #[] m32472000links
def m32472000node := nodeAt 32472000 10754240 m32472000stock 7 29 m32472000bounds m32472000forest #[] m32472000links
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
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12988800lower) m10824000lower) m15153600lower) m32441280lower) m32471040lower) (by intro i v hv; simp at hv) (by decide +kernel) m32472000roots m32472000nodes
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
def m33554400root := rootAt 33554400 10788064 m33554400stock 8 0 m33554400bounds m33554400forest #[] m33554400links
def m33554400node := nodeAt 33554400 10788064 m33554400stock 8 0 m33554400bounds m33554400forest #[] m33554400links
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
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m31389600lower) m32472000lower) m33522656lower) m33553408lower) (by intro i v hv; simp at hv) (by decide +kernel) m33554400roots m33554400nodes
def m32472030stock : List Nat := [30, 960, 30720, 983040, 2164802, 4329604, 8659208, 17318416, 31457280]
def m32472030fact : Nat × List Nat × Nat × Nat := (32472030, m32472030stock, 9, 10754244)
def m32472030bounds : BoundsList := [m32472000fact, m32471070fact]
def m32472030forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32472030links : LinksFn := fun _ _ => none
def m32472030root := rootAt 32472030 10754244 m32472030stock 8 0 m32472030bounds m32472030forest #[] m32472030links
def m32472030node := nodeAt 32472030 10754244 m32472030stock 8 0 m32472030bounds m32472030forest #[] m32472030links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m32471070lower) m32472000lower) (by intro i v hv; simp at hv) (by decide +kernel) m32472030roots m32472030nodes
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895200lower : Lower 24895200 m24895200stock 2137312 6 :=
  inheritedLower (cut := 24894464) (by decide +kernel) (by decide +kernel) (by decide +kernel) m24894464lower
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
def m23812118stock : List Nat := [22, 22528, 720896, 2164738, 4329476, 17317904, 23068672]
def m23812118fact : Nat × List Nat × Nat × Nat := (23812118, m23812118stock, 5, 2103300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23812118lower : Lower 23812118 m23812118stock 2103300 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x62c000001300230, 0x41c0016ab800, 0x4]) 5 i.val)) m20565011lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m23091926stock : List Nat := [22, 704, 22528, 2099266, 4198532, 16794128, 23068672]
def m23091926fact : Nat × List Nat × Nat × Nat := (23091926, m23091926stock, 5, 2103492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091926lower : Lower 23091926 m23091926stock 2103492 5 :=
  inheritedLower (cut := 23091222) (by decide +kernel) (by decide +kernel) (by decide +kernel) m23091222lower
def m23812822stock : List Nat := [22, 704, 22528, 720896, 2164802, 4329604, 17318416, 23068672]
def m23812822fact : Nat × List Nat × Nat × Nat := (23812822, m23812822stock, 6, 2103492)
def m23812822bounds : BoundsList := [m23812118fact, m23091926fact]
def m23812822forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m23812822links : LinksFn := fun _ _ => none
def m23812822root := rootAt 23812822 2103492 m23812822stock 5 0 m23812822bounds m23812822forest #[] m23812822links
def m23812822node := nodeAt 23812822 2103492 m23812822stock 5 0 m23812822bounds m23812822forest #[] m23812822links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23091926lower) m23812118lower) (by intro i v hv; simp at hv) (by decide +kernel) m23812822roots m23812822nodes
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
def m24895223forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 68 then (if Nat.blt i 34 then (unpack (packDigits [0x8020080117900, 0x1d020120292c03, 0x92c023140202902, 0x6350b0280a01101, 0x280e013010400a, 0x6340e0340e0340f, 0x36130281301d01, 0x335133291331e13, 0x9411392c1362013, 0x31c1d01f01c3813, 0x28200121f03601, 0x3141f]) 20 i) else (unpack (packDigits [0xc381f3361f3291f, 0x620276200103701, 0x62b016342962901, 0x282d0082c1b900, 0xc402f0402f0112c, 0x93433028320122c, 0x40329343503432, 0x934393142cc4032, 0x3343c32a3b31e2c, 0x6403c6343c3343d, 0x635426343bc403c, 0x9353b]) 20 (i - 34))) else (if Nat.blt i 102 then (unpack (packDigits [0x3292cc403b9413b, 0x3342cc404733447, 0x6344b31c4b02a4a, 0x31e4a31d4a3144a, 0x62a4a6204a31f4a, 0x9364a9354a92c4a, 0x3412c340573352c, 0x6345b6292c6202c, 0x6352c6405d62b2c, 0x1061008601f900, 0x1d600346133462, 0x2865]) 20 (i - 68)) else (unpack (packDigits [0xf4c653406504065, 0x86b0106a03460, 0x3296b3146b0346c, 0x3356b3346b9346f, 0x116a9346b3366b, 0x346a334760126a, 0x92c6a3356a3146a, 0x407d0366003560, 0x3148004060c407d, 0x92c803288233680, 0x416093485c3880, 0x6416062060]) 20 (i - 102)))) i; (w &&& 255, w >>> 8)
def m24895223cert : MoveCertificate := [([([(21140, 0), (1057, 1), (65536, 4), (655360, 5), (32768, 6)], [(2097152, 6), (20971520, 5), (1048576, 4), (2114, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28394c418801, 0xbc5f0c4ad4ab9ac, 0x13]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28394c418801, 0xbc5f0c4ad4ab9ac, 0x13]) 5 i.val))), ([([(18893376, 0), (1049632, 2), (4, 13), (18, 15), (1, 17)], [(131072, 17), (589824, 15), (32768, 13), (4198528, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5b128298f31be11, 0xbd2b624801139aa, 0x18]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5b128298f31be11, 0xbd2b624801139aa, 0x18]) 5 i.val))), ([([(575008, 0), (67648, 1), (4, 19), (17, 20), (2, 21)], [(4194304, 21), (17825792, 20), (2097152, 19), (135296, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6292831cb81d6d4, 0xb84409ca117b9ab, 0x4]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6292831cb81d6d4, 0xb84409ca117b9ab, 0x4]) 5 i.val))), ([([(16896, 0), (3168, 1), (131072, 3), (524288, 5), (98304, 6), (4, 13), (16, 15), (3, 16)], [(4194304, 22), (16777216, 20), (3145728, 19), (4224, 2)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x53128314f81d696, 0xbc1f124820139ab, 0x13]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x62d2829cd31be30, 0xb8041c4a96ab9aa, 0x4]) 5 i.val))), ([([(16896, 0), (1056, 2), (6, 19), (16, 20), (1, 22)], [(196608, 16), (524288, 15), (32768, 13), (6291456, 6), (16777216, 5), (1048576, 3), (6336, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x62d2829cd31be30, 0xb8041c4a96ab9aa, 0x4]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x53128314f81d696, 0xbc1f124820139ab, 0x13]) 5 i.val)))]
def m24895223links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 69 then (if Nat.blt i 34 then (unpack (packDigits [0x1d022f2c0b50005, 0x1d803b007600ec0, 0x1e823b087600ec0, 0x21823e147c00f80, 0x222044008801100, 0x2a805404a801500, 0x2b005600ac01541, 0x2b9e5700ac09580, 0xce01981]) 15 i) else (unpack (packDigits [0x34006800ce099c0, 0x3a827500d459a02, 0x48047860ec11d80, 0x4a0094012412480, 0x4c829901300a504, 0x4e829b09340a680, 0x5382a3113c2a780, 0x5582a909500aa00, 0xaf095c0ab02]) 15 (i - 34))) else (if Nat.blt i 103 then (unpack (packDigits [0x5c80b60d6812c43, 0x6680cb09748ae41, 0x6680cd019a03340, 0x6800cf059e03342, 0x6b00d211a20b401, 0x6f00db0db213583, 0x753ce611c813786, 0x86810d02180c204, 0x22204344]) 15 (i - 69)) else (unpack (packDigits [0x889f11022204440, 0x95012a02520c809, 0x97032b0e5604a81, 0x988530065e0cbc0, 0x9b8536066814cc1, 0xa1013d167614e42, 0xaa835502888d082, 0xab815606ac05580, 0x15e0eb22d5c2]) 15 (i - 103)))) (fun i : Nat => if Nat.blt i 176 then (if Nat.blt i 88 then (if Nat.blt i 44 then (unpack (packDigits [0x1d90561b9000179, 0xbe1f94561e9656, 0x12012011002008, 0x2401d01a013412, 0x2b22402903801f, 0x4a03703c036238, 0x43812042212041, 0x43c31e40231421a, 0x32ba2432944a31f, 0x438337424335a38, 0x343612342a12341, 0x5062904c62061a, 0x63505462b25062a, 0x654637850636650, 0x92c638643624642, 0x450936a5093524c, 0x94363c941454937, 0x44cc3864a]) 24 i) else (unpack (packDigits [0xf44838c43824c42, 0x8012004008602, 0x31400c02900a01d, 0x20e62020a33600e, 0x93601092c208635, 0x692c204c3820c, 0x635018040014028, 0x2003401c028016, 0x63441c340420334, 0x1c01201e034022, 0x40028036026028, 0x40c314220042214, 0x33502c32902a31e, 0x22264203062002e, 0xc3803494103292c, 0x80af4482cc42036, 0x31c01e010216040, 0x40800803a]) 24 (i - 44))) else (if Nat.blt i 132 then (unpack (packDigits [0x29a3401d03e012, 0x4432904231443a, 0x620634342046336, 0x246636244629242, 0xc3883a94223e641, 0x40028808f44048, 0x2802801c040010, 0x23201d00e008228, 0x31d41031404202a, 0x4e620436329a36, 0x94264e92c642641, 0x5263460ef44832, 0x864494ca4431c, 0x6201205c011058, 0x31426204225c041, 0x8c32907431e070, 0x3410ac335092334, 0x2b03420b0]) 24 (i - 88)) else (unpack (packDigits [0x62a0b46290b2620, 0xbc6350b862b2b4, 0x9352b292c28c642, 0x292c402749412bc, 0x28270f442acc42, 0x5e04025a93405a, 0x34064028060c40, 0x6ec4006c040068, 0x93406a934066934, 0x6a03406602806a, 0x63407632a072934, 0x88941086935082, 0x63407833408ac40, 0x80c4007e64007c, 0x32827a93407a334, 0x27a63427a93407a, 0x31c08463507831e, 0x7c32807a]) 24 (i - 132)))) else (if Nat.blt i 264 then (if Nat.blt i 220 then (unpack (packDigits [0x63407e328284c40, 0x8032a284c40084, 0x334064010284935, 0x66010090c4008e, 0x3509402a05a008, 0x9a31426e036260, 0x31f09e31e09c31d, 0x2903360823290a0, 0x6350a462a0a2620, 0xa89350a692c28a, 0x31c272c380aa936, 0x78334098634096, 0x2809601c280640, 0x6801026a028098, 0xc400ae34008e328, 0xae33406c0102aa, 0x94009a3282aac40, 0x9c3342a2]) 24 (i - 176)) else (unpack (packDigits [0x31c29ec400b6634, 0xba6400a0340076, 0xf4c27694c2ba940, 0x27c6400783342a0, 0x62a0b6628082334, 0xc00082869410ba, 0x342c80290c801d, 0xf80360f60350d2, 0x31410c0410fe040, 0x4f631d4d231c4c0, 0x335ac83294f831e, 0x50c3414fe3404c8, 0x64e11064110e620, 0x31094130e92c6c8, 0x94e6f894d6d294c, 0x510c4150ec386f6, 0xf4e6fef4c8c8c4e, 0x6c125070c]) 24 (i - 220))) else (if Nat.blt i 308 then (unpack (packDigits [0x6400c60340c2010, 0xc43342c6c402c2, 0x3400cc0400ca028, 0x4c20080d0f4c0ce, 0x120e80110d4010, 0xf03140ee0340ea, 0x6352f06200f2335, 0x2ea6412d46402f2, 0xc400f492c2e8642, 0xd60088c2f442ee, 0x3340dc3290da314, 0xe43360e23350e0, 0xc380e69344d6620, 0xde9340d80346c4, 0x92c4d83140d8008, 0xde3290de9342d8, 0x6400ec3342e4640, 0x2de3342e2]) 24 (i - 264)) else (unpack (packDigits [0x3402e63340ec029, 0x2dc6400ec0342da, 0x31c8d66404d6010, 0x4ea0108e894c4e8, 0xc408ea64c0fa040, 0x4ec0102faf4c0fc, 0x104c60088ec640, 0xad001d4fa0124ee, 0x3361003144ce029, 0x3006206d0342102, 0x6418ee640302636, 0xfc93510692c8fa, 0xf44108c388ce942, 0x10a9341043288c6, 0x282cc0280cc01c, 0x5063341000340f0, 0x34700c4c6f064c, 0x6f294c4fc3400f2]) 24 (i - 308))))) 6 13 7 p t).map (fun q => (q.1 &&& 255, q.1 >>> 8))
def m24895223root := rootAt 24895223 2137316 m24895223stock 8 137 m24895223bounds m24895223forest (dagMoves m24895223cert) m24895223links
def m24895223node := nodeAt 24895223 2137316 m24895223stock 8 137 m24895223bounds m24895223forest (dagMoves m24895223cert) m24895223links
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
theorem m24895223nodes_0 : treeBlock 0 8 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_8 : treeBlock 8 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_17 : treeBlock 17 8 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_25 : treeBlock 25 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_34 : treeBlock 34 8 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_42 : treeBlock 42 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_51 : treeBlock 51 8 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_59 : treeBlock 59 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_68 : treeBlock 68 8 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_76 : treeBlock 76 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_85 : treeBlock 85 8 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_93 : treeBlock 93 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_102 : treeBlock 102 8 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_110 : treeBlock 110 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_119 : treeBlock 119 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes_128 : treeBlock 128 9 m24895223node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223nodes : treeBlock 0 137 m24895223node = true := (@treeBlock_merge 0 68 69 m24895223node (@treeBlock_merge 0 34 34 m24895223node (@treeBlock_merge 0 17 17 m24895223node (@treeBlock_merge 0 8 9 m24895223node m24895223nodes_0 m24895223nodes_8) (@treeBlock_merge 17 8 9 m24895223node m24895223nodes_17 m24895223nodes_25)) (@treeBlock_merge 34 17 17 m24895223node (@treeBlock_merge 34 8 9 m24895223node m24895223nodes_34 m24895223nodes_42) (@treeBlock_merge 51 8 9 m24895223node m24895223nodes_51 m24895223nodes_59))) (@treeBlock_merge 68 34 35 m24895223node (@treeBlock_merge 68 17 17 m24895223node (@treeBlock_merge 68 8 9 m24895223node m24895223nodes_68 m24895223nodes_76) (@treeBlock_merge 85 8 9 m24895223node m24895223nodes_85 m24895223nodes_93)) (@treeBlock_merge 102 17 18 m24895223node (@treeBlock_merge 102 8 9 m24895223node m24895223nodes_102 m24895223nodes_110) (@treeBlock_merge 119 9 9 m24895223node m24895223nodes_119 m24895223nodes_128))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24895223lower : Lower 24895223 m24895223stock 2137316 9 :=
  checkedBound (bounds := m24895223bounds) (count := 137) (fuel := 8) (forest := m24895223forest) (links := m24895223links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20565619lower) m22730421lower) m23812822lower) m777975lower) m24141559lower) m24895200lower) m7576807lower) m24871671lower) m24894487lower) (dagMovesOfCheck (cert := m24895223cert) (by decide +kernel)) (by decide +kernel) m24895223roots m24895223nodes
def m32538623stock : List Nat := [31, 992, 31744, 1049633, 2099266, 4198532, 8397064, 16794128, 32505856]
def m32538623fact : Nat × List Nat × Nat × Nat := (32538623, m32538623stock, 8, 10493156)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623lower : Lower 32538623 m32538623stock 10493156 8 :=
  inheritedLower (cut := 32537631) (by decide +kernel) (by decide +kernel) (by decide +kernel) m32537631lower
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224800lower : Lower 29224800 m29224800stock 10783840 7 :=
  inheritedLower (cut := 29223936) (by decide +kernel) (by decide +kernel) (by decide +kernel) m29223936lower
def m29224827stock : List Nat := [27, 864, 27648, 884736, 1082401, 2164802, 8659208, 17318416, 28311552]
def m29224827fact : Nat × List Nat × Nat × Nat := (29224827, m29224827stock, 8, 10783840)
def m29224827bounds : BoundsList := [m29224800fact, m29223963fact]
def m29224827forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m29224827links : LinksFn := fun _ _ => none
def m29224827root := rootAt 29224827 10783840 m29224827stock 7 0 m29224827bounds m29224827forest #[] m29224827links
def m29224827node := nodeAt 29224827 10783840 m29224827stock 7 0 m29224827bounds m29224827forest #[] m29224827links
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
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m29223963lower) m29224800lower) (by intro i v hv; simp at hv) (by decide +kernel) m29224827roots m29224827nodes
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
def m33554431stock : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def m33554431fact : Nat × List Nat × Nat × Nat := (33554431, m33554431stock, 11, 10788068)
def m33554431bounds : BoundsList := [m33553439fact, m33522687fact, m16236015fact, m33554400fact, m32472030fact, m31389629fact, m24895223fact, m32538623fact, m1048575fact, m29224827fact, m14057901fact, m15139278fact, m1016831fact, m33522656fact, m24871671fact]
def m33554431forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 143 then (if Nat.blt i 71 then (if Nat.blt i 35 then (unpack (packDigits [0x50020090045f200, 0xc0820301500c0, 0x819500c06806021, 0x66a0a1a100cc680, 0x480cc400331a028, 0x34a103cc820331, 0xd258034a0044c86, 0xa200d2840349a80, 0x41800e85c098027, 0x6c6541701505d28, 0x31505cc681b18e0, 0x6a1749605cc681e, 0x9c024a105d2]) 22 i) else (unpack (packDigits [0x9c234a008c68023, 0x80866c021948092, 0xb31b00869c021a6, 0xc9c024a00acc502, 0xc126c024a00b8, 0x2620809870024a, 0x806c0192800989c, 0xe8d9268370040d, 0x3b0270e4050390, 0xe469c393200ec08, 0x148d9880394a70, 0x9c4102710409841, 0x8d9880450268d98, 0x27]) 22 (i - 35))) else (if Nat.blt i 107 then (unpack (packDigits [0x804819412066c36, 0x1318803661c0d92, 0xf0200058823661c, 0x205100f1400104, 0xb14003853015140, 0x5018f1406505501, 0xc6c50310140654, 0xe93d8705049614, 0x85f0151780505d0, 0x786506101b17803, 0x19a9786545e18a1, 0x585e31b178c405e, 0x1a80845d0151752, 0x1a]) 22 (i - 71)) else (unpack (packDigits [0x506d19b1746545d, 0x974c405d1a11746, 0xd31b174c545d314, 0x2845d496174c825, 0xb1e00524f61c175, 0x793211e40507901, 0x80547d0201e1884, 0x951f463c7d00e1f, 0x4784961f4c407d1, 0xe06508519b1e008, 0x4961e0c6c783151, 0x867861c1e128478, 0x2380988d01593d8, 0x18e]) 22 (i - 107)))) else (if Nat.blt i 215 then (if Nat.blt i 179 then (unpack (packDigits [0x989101b93cc508d, 0x25009c910142480, 0x1627244668914a0, 0x6549902093de9c9, 0x427066c9918e268, 0x9931b264c549919, 0xd870994a1265258, 0x8e2906544f02193, 0xca4195291258a51, 0xa866c4f61c29066, 0x3102ac628ab1942, 0x40aa19b2a8654aa, 0x2a9258aa314aa8c, 0x61c]) 22 (i - 143)) else (unpack (packDigits [0x6e4f4962d12584f, 0x58724f61c13d2, 0xa18e2e8654b918a, 0xc68bd1a12e4c68b, 0x62e4c68bf3152e4, 0xb94a12e526ab949, 0x8668c5194805e88, 0x1a320684c601531, 0x8c6320b18c40c63, 0x1466cc54a131925, 0x1a34009ccf1a73, 0x40d218a348680cf, 0x33cc40cf321348c, 0x496]) 22 (i - 179))) else (if Nat.blt i 251 then (unpack (packDigits [0x6cc54a733d282cf, 0x370c9cc54a0368c, 0x5496370c40dc1a7, 0x26ac54a7381258c, 0x739129ac549b315, 0xc562639929ec562, 0x989cc5620b15870, 0x27b164a0ea0273a, 0x8ef01b3b866a016, 0xb929cef0273bc09, 0x3153cc084f31a63, 0x9cf71a73b9258f3, 0x3b926cee4963dc0, 0x61c]) 22 (i - 215)) else (unpack (packDigits [0xa0fc0273f189cee, 0x40066e01627bba4, 0x31ad400c51011ac, 0x8b50049a4012990, 0x742069a017ad401, 0xa314428c6d0802, 0x12810d49b421281, 0x274218830861c42, 0x91302d44869e016, 0x58b51261c44929, 0x31b45cc511731b0, 0x6d1b4a045cc8119, 0x4798820161c0040, 0x21]) 22 (i - 251))))) i; (w &&& 511, w >>> 9)
def m33554431cert : MoveCertificate := [([([(29596, 0), (1057, 1), (65536, 4), (917504, 5), (32768, 6)], [(2097152, 6), (29360128, 5), (1048576, 4), (2114, 1)])], (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28394c418801, 0x945f0c5ed4ab9ac, 0x13]) 5 i.val)), (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x52d28394c418801, 0x945f0c5ed4ab9ac, 0x13]) 5 i.val)))]
def m33554431links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 144 then (if Nat.blt i 72 then (if Nat.blt i 36 then (unpack (packDigits [0x89a0a380198001, 0xc0017842f005e0, 0xd00188c3100601, 0xd021a003400680, 0xdc01b8035106a0, 0xe8e1d0038106e1, 0x108421004200821, 0x118022084400880, 0x1246240446108c0]) 15 i) else (unpack (packDigits [0x130226004c00980, 0x148828084f089a2, 0x17422c905710ac1, 0x190831086108bc3, 0x1f0236406b08d03, 0x20c441807d30fa0, 0x2182428485010a0, 0x2302460087290e0, 0x240a48008d191a0]) 15 (i - 36))) else (if Nat.blt i 108 then (unpack (packDigits [0x25c04b8097012a2, 0x282c4f089e012e7, 0x30426080c0096ca, 0x30c26180c209840, 0x31806284c501881, 0x37c26b24c6818c0, 0x38407080e009c00, 0x38827100e201c21, 0x39427188e301c60]) 15 (i - 72)) else (unpack (packDigits [0x3a467404e611cc0, 0x3b447680ed01d81, 0x3c827808f001de1, 0x414082050021e6d, 0x42c08505052a0a0, 0x430086010b0a160, 0x44c288890d22181, 0x47448c911712283, 0x4980928521223e2]) 15 (i - 108)))) else (if Nat.blt i 216 then (if Nat.blt i 180 then (unpack (packDigits [0x4c00978527424c1, 0x4d42990d3202602, 0x5100a185385a6c2, 0x5284a409470a883, 0x5350a6054c02980, 0x5940b281602aaab, 0x5dd6b345650aca0, 0x6080c1018203040, 0x60c2c1818303041]) 15 (i - 144)) else (unpack (packDigits [0x63d6c6898d03089, 0x6a42d30d9c53342, 0x6b86d685aa1b540, 0x6d44d90db10b620, 0x7500e5a5b89b6e1, 0x7642ec05d70ba83, 0x7816ee8ddb13b41, 0x7d40f625ec03d61, 0x7d82fa85f503ea0]) 15 (i - 180))) else (if Nat.blt i 252 then (unpack (packDigits [0x7f02fc8df80bee1, 0x82c30506090bfac, 0x8503090a1204186, 0x87430d0e190c2a4, 0x8b4112a2221c3c4, 0x8ecb17b22d145a0, 0x900b20024004800, 0x91cb2306450c8a0, 0x938b260a4c04980]) 15 (i - 216)) else (unpack (packDigits [0x96032c025804a65, 0x9a4734066424b2b, 0x9bc337066c14d80, 0xa0053e127b0ce0b, 0xa2454406832d041, 0xa84b48c28f15164, 0xab5b5416a6154c0, 0xb0d36182c115747, 0xb8856b32cc55980]) 15 (i - 252))))) (fun i : Nat => if Nat.blt i 370 then (if Nat.blt i 185 then (if Nat.blt i 92 then (if Nat.blt i 46 then (unpack (packDigits [0x80d8010090002f9, 0xa40204e1380801a, 0xb466a620ca4b818, 0xd39071a69fe3373, 0x22c63644469f838, 0x18718b24dac4327, 0x3eed62723ac4147, 0x4028ae24a17fb1, 0x652110138160260, 0x8281a684e336098, 0xa64e0a8c6c148d3, 0x8218b0e02f49b05, 0x34928066c4e0c98, 0x420100820180a8, 0x48d080719500a, 0xe32081a629030c4, 0x3504925808190c0, 0x144a10269]) 23 i) else (unpack (packDigits [0x18d00601a02af44, 0xa01433501806804, 0x2868007a5080b31, 0xcd0081940229400, 0x2e01d044c6a058, 0x4c540d0ca819015, 0x82049a83e92c07, 0x3631c06128410a5, 0xc680d8c701c31a0, 0x41e314038328078, 0x894008c6800c007, 0x380b8130254a704, 0x401403204c00c0, 0x1c814680028070, 0x1598a01a02600e, 0x800e0360400b128, 0x400240380e01000, 0x2051a00460]) 23 (i - 46))) else (if Nat.blt i 138 then (unpack (packDigits [0x81300b00e05c940, 0x609400acc500e, 0x7c0980900a01e02, 0x8d0200260260280, 0x280280c1268161, 0x406817190024020, 0xa43800e86c00805, 0x8804d09c06a2000, 0x66c23013e440270, 0xa4731b47034e11c, 0x6c4012987120253, 0xa113b1384d62089, 0x3901406e9348da4, 0x34e0e809c0180d0, 0x1fb1003e4a707a, 0xb0200786400ec08, 0x4c0e40381e01003, 0x420270820]) 23 (i - 92)) else (unpack (packDigits [0x1004362747c34e, 0x320341040511e, 0x80501d00704562, 0x562424a647434c1, 0x9294012065021a, 0x40821f807437004, 0xe23f1a148a04211, 0x923348dde882630, 0x3a2780224931a0, 0xc8c0158ee029170, 0x422600824800d, 0x6c518ca8a2021d3, 0xa33154b83422a46, 0x9352cd2595498da, 0x73ba508b549b896, 0x761c96cc38a3128, 0x1e93de8948310cb, 0x2a00d8520150a00]) 23 (i - 138)))) else (if Nat.blt i 277 then (if Nat.blt i 231 then (unpack (packDigits [0x1880571950ac31e, 0x60b26360dcc522c, 0x440202db0e05a49, 0x40551940a601c1, 0xaa02814c038288, 0x40843400a85d014, 0x86c19b0d632a1a, 0xe06291bcc40370d, 0xc823918d8713150, 0x83f49a8e892c1cc, 0x8f441d98703aa50, 0x283000d85e0154a, 0x6419a8c632a1886, 0x92c198c6c329880, 0x2f80725561c0ce, 0x10140be01c18465, 0x34198c803500d06, 0x5e00e0c23]) 23 (i - 185)) else (unpack (packDigits [0x705f0080da328, 0xe4c06341a806830, 0xb46503180706200, 0xcd0660200c80281, 0xba01c19c051300, 0xc0843e01007801b, 0xaa751a110833620, 0x1092c21cc6c4318, 0x8864530e0894a11, 0x790144b2f4422d, 0x6c421e8c84318cd, 0x3c3e80a85f00e0f, 0x8131010032a1fc6, 0x1c1f80384124b0, 0x2f00407b4a08fc, 0x51940fa0401e405, 0x401f80682f80a08, 0x6301a0fe0]) 23 (i - 231))) else (if Nat.blt i 323 then (unpack (packDigits [0x807085194100040, 0x50cc01c20408032, 0xe926b330cd07a01, 0x130820200ce01c9, 0xd001c9e92803d8, 0x4c684798a08d026, 0xa08e02011c31c1c, 0x2604e2440983c00, 0x29c3919009519a1, 0x977a712cc4ea2d, 0x89401e8c984900a, 0x504901007900e12, 0x7b0141280401b46, 0x2a1f00513da500, 0xc4c8ca89101b11a, 0xe31b13a62a26c66, 0x4211526a4fa4b09, 0xa161c1409]) 23 (i - 277)) else (unpack (packDigits [0xa07d00e13431c, 0xe0fc01027065049, 0x384d0c708e00, 0x70820141383282, 0x12603620c050348, 0x529941a502691a0, 0x2097626d26c4122, 0x320411ac0222800, 0x654520c729d0211, 0xa8f32114e336298, 0xcf442a187138a50, 0x6c4d00d4510044a, 0x5161c14a92ca680, 0x11148010528c72, 0x24a80a48400e8d8, 0x718f53c04226c08, 0x362b4654550ca2a, 0x5818a4af31015c3]) 23 (i - 323))))) else (if Nat.blt i 555 then (if Nat.blt i 462 then (if Nat.blt i 416 then (unpack (packDigits [0x30e0b149650e642, 0x44aef449c988459, 0xb40524280445300, 0xc529c01b1380351, 0x158620a1466c558, 0xd8715624b26d31b, 0x20ac19415631c94, 0x3e0411d003a2c00, 0x684578caa9f0211, 0xb449655e62a9d0, 0x6342c06692c3d1, 0x523b00745a00456, 0xa10211420412280, 0x62a9d8684540caa, 0x9452508b4496550, 0x131a162334969e8, 0x4213c0681b00aab, 0xb91954680]) 23 (i - 370)) else (unpack (packDigits [0x24b0be315178342, 0x218494230526a60, 0xe86382800d0c37a, 0xa0510141766342, 0x17a6348540682a0, 0x86382b00d05500e, 0xd05801417e6342e, 0x7e6282ec6501b80, 0x805e8cd0590141, 0x3801b00401016c, 0xa3348b409c2e010, 0x6c670d38cd19b18, 0xdf4961b664e364c, 0x94d38926c70a4d4, 0x273b0e0e54a79c6, 0xc6279d2c4e3a188, 0x343180555e4940e, 0x22e0210ba0]) 23 (i - 416))) else (if Nat.blt i 508 then (unpack (packDigits [0x1904c931018e342, 0x219894232d25865, 0x2c0683000a2bd7a, 0xa06100e1906348, 0xca028190068310, 0x4050640cd066014, 0xa8680200060340e, 0x460401a40681d00, 0x680678138050264, 0x4d64961aa620344, 0x94e3312986ba50, 0x501d8078d001a1b, 0xd002100c0401a80, 0x64034cc40690c50, 0x16930e0d4321190, 0xc0141a634034868, 0x4001c0206a0cd03, 0xda4a00d60]) 23 (i - 462)) else (unpack (packDigits [0x80a809008010010, 0x44120401b80681e, 0x7069c688d00c719, 0x4b2dc3209ba6203, 0x5bb250b1d2806f2, 0xc680690d020a01a, 0xa06f01a01801034, 0xba64e35469c648c, 0x80068040e04a71, 0xe0080e20401c0, 0x8c4e32866839810, 0x980800400f0081c, 0x110081ccc4cb70c, 0x34e1d0068090040, 0x98040de3271ac, 0x40081b46340fc08, 0x4c3a809c3a80d01, 0x7024b2c73201983]) 23 (i - 508)))) else (if Nat.blt i 647 then (if Nat.blt i 601 then (unpack (packDigits [0xd0eb9281cc941, 0x1dc03635c6981f, 0x146511981387702, 0x938f61a71e434c3, 0x1f4c383e526d749, 0xa4a07f313cfb627, 0x38ef02618c01cb0, 0xe294eba869c7801, 0x843e00d0ef0151, 0xf54961e862a3cc, 0x2a2040503f80d, 0x9d1201008301a1e, 0x860201f092c3dc0, 0x3282200687a0d30, 0xc7c0d38f51a6196, 0xc027112034bacc9, 0x50b30c80660ca0f, 0xf101a1fb2]) 23 (i - 555)) else (unpack (packDigits [0x13027020080034, 0xd20035833465046, 0x11269761969021a, 0xd690562d1c49404, 0x32034104050833, 0x80688098a08d020, 0x32d71a608402823, 0x234c23c08081a5, 0x202180d1031a62, 0x898020088036058, 0x3363c866884013, 0x708624d90931b20, 0x1062721ec414398, 0x400680207980a1, 0x85a5010a314132, 0xc00813403406c02, 0x282740800e80401, 0x10a3142023]) 23 (i - 601))) else (if Nat.blt i 693 then (unpack (packDigits [0x80401e00821a940, 0x4001027c0680f, 0x352688598d04502, 0x40a001a0420104, 0x14404011806c110, 0x80b414816222026, 0xd8f619a19c32844, 0x28c38b38c98810c, 0x8b1813136f66262, 0x11562d20cc593ed, 0xe3403dc05067807, 0x5089a532f74a059, 0x250085ac64c3586, 0x32844c099128100, 0x15004ad83201b0, 0x918a45e04e28c08, 0x4e42469a6c8c74b, 0x1173146183]) 23 (i - 647)) else (unpack (packDigits [0x25391a4a0230636, 0x957d250b8989d82, 0xac0845200d02b00, 0xd090a1a09743148, 0x14c040ae9e89850, 0xc06c16004919320, 0x74bb18a46004246, 0x1a34242c6826d0c, 0x255fbd11193156, 0x2310271660340c4, 0xc34d39c652600c5, 0x9c8a0d3f0e1a721, 0x32009581250b9cc, 0x4e478084258100, 0xa740ca4c118a464, 0xa31a61e34e43c69, 0x50c692697419391, 0x8d98a11b1945832, 0x1]) 23 (i - 693)))))) 5 13 6 p t).map (fun q => (q.1 &&& 511, q.1 >>> 9))
def m33554431root := rootAt 33554431 10788068 m33554431stock 10 287 m33554431bounds m33554431forest (dagMoves m33554431cert) m33554431links
def m33554431node := nodeAt 33554431 10788068 m33554431stock 10 287 m33554431bounds m33554431forest (dagMoves m33554431cert) m33554431links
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
theorem m33554431nodes_8 : treeBlock 8 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_17 : treeBlock 17 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_26 : treeBlock 26 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_35 : treeBlock 35 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_44 : treeBlock 44 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_53 : treeBlock 53 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_62 : treeBlock 62 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_71 : treeBlock 71 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_80 : treeBlock 80 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_89 : treeBlock 89 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_98 : treeBlock 98 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_107 : treeBlock 107 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_116 : treeBlock 116 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_125 : treeBlock 125 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_134 : treeBlock 134 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_143 : treeBlock 143 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_152 : treeBlock 152 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_161 : treeBlock 161 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_170 : treeBlock 170 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_179 : treeBlock 179 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_188 : treeBlock 188 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_197 : treeBlock 197 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_206 : treeBlock 206 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_215 : treeBlock 215 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_224 : treeBlock 224 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_233 : treeBlock 233 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_242 : treeBlock 242 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_251 : treeBlock 251 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_260 : treeBlock 260 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_269 : treeBlock 269 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_278 : treeBlock 278 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes : treeBlock 0 287 m33554431node = true := (@treeBlock_merge 0 143 144 m33554431node (@treeBlock_merge 0 71 72 m33554431node (@treeBlock_merge 0 35 36 m33554431node (@treeBlock_merge 0 17 18 m33554431node (@treeBlock_merge 0 8 9 m33554431node m33554431nodes_0 m33554431nodes_8) (@treeBlock_merge 17 9 9 m33554431node m33554431nodes_17 m33554431nodes_26)) (@treeBlock_merge 35 18 18 m33554431node (@treeBlock_merge 35 9 9 m33554431node m33554431nodes_35 m33554431nodes_44) (@treeBlock_merge 53 9 9 m33554431node m33554431nodes_53 m33554431nodes_62))) (@treeBlock_merge 71 36 36 m33554431node (@treeBlock_merge 71 18 18 m33554431node (@treeBlock_merge 71 9 9 m33554431node m33554431nodes_71 m33554431nodes_80) (@treeBlock_merge 89 9 9 m33554431node m33554431nodes_89 m33554431nodes_98)) (@treeBlock_merge 107 18 18 m33554431node (@treeBlock_merge 107 9 9 m33554431node m33554431nodes_107 m33554431nodes_116) (@treeBlock_merge 125 9 9 m33554431node m33554431nodes_125 m33554431nodes_134)))) (@treeBlock_merge 143 72 72 m33554431node (@treeBlock_merge 143 36 36 m33554431node (@treeBlock_merge 143 18 18 m33554431node (@treeBlock_merge 143 9 9 m33554431node m33554431nodes_143 m33554431nodes_152) (@treeBlock_merge 161 9 9 m33554431node m33554431nodes_161 m33554431nodes_170)) (@treeBlock_merge 179 18 18 m33554431node (@treeBlock_merge 179 9 9 m33554431node m33554431nodes_179 m33554431nodes_188) (@treeBlock_merge 197 9 9 m33554431node m33554431nodes_197 m33554431nodes_206))) (@treeBlock_merge 215 36 36 m33554431node (@treeBlock_merge 215 18 18 m33554431node (@treeBlock_merge 215 9 9 m33554431node m33554431nodes_215 m33554431nodes_224) (@treeBlock_merge 233 9 9 m33554431node m33554431nodes_233 m33554431nodes_242)) (@treeBlock_merge 251 18 18 m33554431node (@treeBlock_merge 251 9 9 m33554431node m33554431nodes_251 m33554431nodes_260) (@treeBlock_merge 269 9 9 m33554431node m33554431nodes_269 m33554431nodes_278)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431lower : Lower 33554431 m33554431stock 10788068 11 :=
  checkedBound (bounds := m33554431bounds) (count := 287) (fuel := 10) (forest := m33554431forest) (links := m33554431links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m24871671lower) m33522656lower) m1016831lower) m15139278lower) m14057901lower) m29224827lower) m1048575lower) m32538623lower) m24895223lower) m31389629lower) m32472030lower) m33554400lower) m16236015lower) m33522687lower) m33553439lower) (dagMovesOfCheck (cert := m33554431cert) (by decide +kernel)) (by decide +kernel) m33554431roots m33554431nodes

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
