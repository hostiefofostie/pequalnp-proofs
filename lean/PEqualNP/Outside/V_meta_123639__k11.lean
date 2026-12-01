import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123639__k11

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

def m14694400stock : List Nat := [14336, 2099200, 4198400, 8396800, 14680064]
def m14694400fact : Nat × List Nat × Nat × Nat := (14694400, m14694400stock, 4, 8394752)
def m14694400bounds : BoundsList := []
def m14694400forest : ForestFn := fun i => decodeNode 1 6 0xc12 i
def m14694400links : LinksFn := dagLookupLinks 0x882 0x1c09 4 2 5 1 1 3
def m14694400root := rootAt 14694400 8394752 m14694400stock 3 2 m14694400bounds m14694400forest m14694400links
def m14694400node := nodeAt 14694400 8394752 m14694400stock 3 2 m14694400bounds m14694400forest m14694400links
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
theorem m14694400lower : Lower 14694400 m14694400stock 8394752 4 :=
  checkedBound (bounds := m14694400bounds) (count := 2) (fuel := 3) (forest := m14694400forest) (links := m14694400links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m14694400roots m14694400nodes
def m14694848stock : List Nat := [448, 14336, 2099264, 4198528, 8397056, 14680064]
def m14694848fact : Nat × List Nat × Nat × Nat := (14694848, m14694848stock, 6, 8394880)
def m14694848bounds : BoundsList := [m14694400fact]
def m14694848forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0xb000b80070201e0, 0x1a800b8005a001, 0xe280e4065080360, 0x80fc0020c03a000, 0xd22068e930780e3, 0xcc693334999a398, 0xc3c74a039901]) i
def m14694848links : LinksFn := dagLookupLinks (packDigits [0xc160b0582c1420a, 0xd16830580b1582, 0xb1582a350a0b99c, 0x1b1c96070180]) (packDigits [0xb4301b0805c000f, 0x36180d4502e100, 0x340fcb03a240e47, 0x40a01c20ca0101c, 0x334400d0e01c300, 0x5f0f16940559012, 0xd13334458d0f930, 0x328440a13328518, 0x3c0714]) 9 4 12 5 1 5
def m14694848root := rootAt 14694848 8394880 m14694848stock 5 24 m14694848bounds m14694848forest m14694848links
def m14694848node := nodeAt 14694848 8394880 m14694848stock 5 24 m14694848bounds m14694848forest m14694848links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848roots_0 : treeBlock 0 64 m14694848root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848roots : treeBlock 0 64 m14694848root = true := m14694848roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848nodes_0 : treeBlock 0 12 m14694848node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848nodes_12 : treeBlock 12 12 m14694848node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848nodes : treeBlock 0 24 m14694848node = true := (@treeBlock_merge 0 12 12 m14694848node m14694848nodes_0 m14694848nodes_12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694848lower : Lower 14694848 m14694848stock 8394880 6 :=
  checkedBound (bounds := m14694848bounds) (count := 24) (fuel := 5) (forest := m14694848forest) (links := m14694848links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14694400lower) (by decide +kernel) m14694848roots m14694848nodes
def m13644800stock : List Nat := [13312, 1049600, 4198400, 8396800, 13631488]
def m13644800fact : Nat × List Nat × Nat × Nat := (13644800, m13644800stock, 4, 9441280)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13644800lower : Lower 13644800 m13644800stock 9441280 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa00000000000000, 0x6354000000002d7]) 5 i.val)) m14694400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m13645216stock : List Nat := [416, 13312, 1049632, 4198528, 8397056, 13631488]
def m13645216fact : Nat × List Nat × Nat × Nat := (13645216, m13645216stock, 6, 9441440)
def m13645216bounds : BoundsList := [m13644800fact]
def m13645216forest : ForestFn := fun i => decodeNode 5 17 (packDigits [0xb000e0805c001e0, 0x194180b8005a001, 0x8280e4006c00350, 0x80fc0038c03a000, 0xd22638e634781a3, 0x1280e634999a398]) i
def m13645216links : LinksFn := dagLookupLinks (packDigits [0xc560b058285400a, 0xd16830580c0602, 0xa0d02633090b91c, 0x2a750]) (packDigits [0xb4301b0405c000f, 0x361c0d4502e100, 0x340fcb03a240e48, 0x70a01018ca0201c, 0x33440c70e034300, 0x458d0f634525012, 0xa1131c3c0a13634, 0x4cc]) 9 4 12 5 1 5
def m13645216root := rootAt 13645216 9441440 m13645216stock 5 21 m13645216bounds m13645216forest m13645216links
def m13645216node := nodeAt 13645216 9441440 m13645216stock 5 21 m13645216bounds m13645216forest m13645216links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216roots_0 : treeBlock 0 64 m13645216root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216roots : treeBlock 0 64 m13645216root = true := m13645216roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216nodes_0 : treeBlock 0 10 m13645216node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216nodes_10 : treeBlock 10 11 m13645216node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216nodes : treeBlock 0 21 m13645216node = true := (@treeBlock_merge 0 10 11 m13645216node m13645216nodes_0 m13645216nodes_10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13645216lower : Lower 13645216 m13645216stock 9441440 6 :=
  checkedBound (bounds := m13645216bounds) (count := 21) (fuel := 5) (forest := m13645216forest) (links := m13645216links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m13644800lower) (by decide +kernel) m13645216roots m13645216nodes
def m11545952stock : List Nat := [352, 11264, 1049632, 2099264, 8397056, 11534336]
def m11545952fact : Nat × List Nat × Nat × Nat := (11545952, m11545952stock, 6, 9439264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545952lower : Lower 11545952 m11545952stock 9439264 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xb80062a00000000, 0x5a9a000000002b4]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m7347424stock : List Nat := [224, 7168, 1049632, 2099264, 4198528, 7340032]
def m7347424fact : Nat × List Nat × Nat × Nat := (7347424, m7347424stock, 6, 1054880)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7347424lower : Lower 7347424 m7347424stock 1054880 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5806280e000000, 0x5a80c00000002b4]) 5 i.val)) m13645216lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15744000stock : List Nat := [15360, 1049600, 2099200, 4198400, 8396800, 15728640]
def m15744000fact : Nat × List Nat × Nat × Nat := (15744000, m15744000stock, 5, 9443328)
def m15744000bounds : BoundsList := [m14694400fact, m13644800fact]
def m15744000forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15744000links : LinksFn := fun _ _ => none
def m15744000root := rootAt 15744000 9443328 m15744000stock 4 0 m15744000bounds m15744000forest m15744000links
def m15744000node := nodeAt 15744000 9443328 m15744000stock 4 0 m15744000bounds m15744000forest m15744000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744000roots_0 : treeBlock 0 64 m15744000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744000roots : treeBlock 0 64 m15744000root = true := m15744000roots_0
theorem m15744000nodes : treeBlock 0 0 m15744000node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744000lower : Lower 15744000 m15744000stock 9443328 5 :=
  checkedBound (bounds := m15744000bounds) (count := 0) (fuel := 4) (forest := m15744000forest) (links := m15744000links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m13644800lower) m14694400lower) (by decide +kernel) m15744000roots m15744000nodes
def m3148896stock : List Nat := [96, 3072, 1049632, 2099264, 3145728]
def m3148896fact : Nat × List Nat × Nat × Nat := (3148896, m3148896stock, 4, 1050656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m3148896lower : Lower 3148896 m3148896stock 1050656 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x280000000000000, 0x5d4c00000000154]) 5 i.val)) m14694400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m7347200stock : List Nat := [7168, 1049600, 2099200, 4198400, 7340032]
def m7347200fact : Nat × List Nat × Nat × Nat := (7347200, m7347200stock, 4, 1054720)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7347200lower : Lower 7347200 m7347200stock 1054720 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x580000000000000, 0xa5aa0000000014c]) 5 i.val)) m14694400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11545600stock : List Nat := [11264, 1049600, 2099200, 8396800, 11534336]
def m11545600fact : Nat × List Nat × Nat × Nat := (11545600, m11545600stock, 4, 9439232)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11545600lower : Lower 11545600 m11545600stock 9439232 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa00000000000000, 0x5b54000000002b7]) 5 i.val)) m14694400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15744480stock : List Nat := [480, 15360, 1049632, 2099264, 4198528, 8397056, 15728640]
def m15744480fact : Nat × List Nat × Nat × Nat := (15744480, m15744480stock, 8, 9443488)
def m15744480bounds : BoundsList := [m14694848fact, m13645216fact, m11545952fact, m7347424fact, m15744000fact, m3148896fact, m7347200fact, m11545600fact]
def m15744480forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 98 then (if Nat.blt i 49 then (if Nat.blt i 24 then (unpack (packDigits [0x11010080101f00, 0x8050280101201, 0x29016200501105, 0x2f0031d0131401, 0x120c0110c0080c, 0x1d100081001c0c, 0x3140c01d0c31410, 0x817037003290c]) 20 i) else (unpack (packDigits [0x12170341901117, 0x31417035170281b, 0x82003b0032917, 0x12200282201120, 0x314200292003424, 0x1c2903f0033520, 0x82c05d0002829, 0x282f0362c01d2c, 0x3362c]) 20 (i - 24))) else (if Nat.blt i 73 then (unpack (packDigits [0x334320113205e00, 0x5f003363292c34, 0x31c370103802837, 0x83c06d0064037, 0x3283f0363c0113c, 0x1d4206e006363c, 0x6364292c4463442, 0x1c4801c4706f00]) 20 (i - 49)) else (unpack (packDigits [0x75009404732847, 0x32a4e0284c0084c, 0x364c0294c6204e, 0x1c54076006364c, 0x6365401d5431455, 0x6345a0345907700, 0x79009405932859, 0x3146001c5e0085e, 0x62a60]) 20 (i - 73)))) else (if Nat.blt i 147 then (if Nat.blt i 122 then (unpack (packDigits [0x9365e0365e01d5e, 0x620670286607a00, 0x7b009366602966, 0x3346b9346c0286b, 0x287007d00c406b, 0x287307e0003470, 0x334760347303474, 0x7f006407334073]) 20 (i - 98)) else (unpack (packDigits [0x287a01c7b01c7a, 0x9307f0297e0107d, 0x357d034810117d, 0x1085040840297a, 0x31c849408563486, 0x347ac4c8494089, 0x6428e0407ac408c, 0x636919408e6348f, 0x3092]) 20 (i - 122))) else (if Nat.blt i 171 then (unpack (packDigits [0x31c950417a9428e, 0x31c7ac4c9594096, 0x9309b6409a33599, 0x64099c3c9a9409a, 0x94099634a064299, 0x31d7a94299636a2, 0x940a6640a6340a5, 0x3287ac4ca594ca5]) 20 (i - 147)) else (unpack (packDigits [0x3347ac40ab340ab, 0x3407ac40ae340ae, 0x634b3642b1640b1, 0x630b6636b5940b1, 0x94cb93417a942b1, 0x94c7a64c7ac4cb9, 0xc4c7a940be94e7a, 0xc4e7a33cc1942c0, 0xf4c7a]) 20 (i - 171))))) i; (w &&& 255, w >>> 8)
def m15744480links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 98 then (if Nat.blt i 49 then (if Nat.blt i 24 then (unpack (packDigits [0xd803600a1c014, 0xc00f003c00d8c36, 0x4070f843c10f003, 0x4e313804e01380, 0x45401500540150, 0x161856115]) 14 i) else (unpack (packDigits [0x19846601904640, 0xc61a846a01a0468, 0x7a11e807811e006, 0x87e11f807c11f00, 0x8462100840200, 0x940248490124]) 14 (i - 24))) else (if Nat.blt i 73 then (unpack (packDigits [0x2908a40259c941, 0x2b84a832a00a8, 0xbe02c98b202c04b, 0xcc213080c012f84, 0x80d603488d20311, 0x3704d6335]) 14 (i - 49)) else (unpack (packDigits [0x381ce003784de0, 0x403d00f403b8cee, 0x423d9cf413d00f, 0x508342010804201, 0x9d1014401100438, 0x1260480d20044]) 14 (i - 73)))) else (if Nat.blt i 147 then (if Nat.blt i 122 then (unpack (packDigits [0x749852604981260, 0xa04e813a04d8928, 0x42050814014e8d3, 0x148052014425085, 0x15215481501521, 0x558554155]) 14 (i - 98)) else (unpack (packDigits [0x15f8d7e05f05592, 0xa06205880618584, 0x96164898c362858, 0x99e166899816601, 0x5a636981a41680, 0x1b016b85ae06b]) 14 (i - 122))) else (if Nat.blt i 172 then (unpack (packDigits [0x16e89b436c85b20, 0xc17511c487009be, 0xe017785de07781d, 0x5ec07911e407885, 0x1fc07d8dee47b0, 0x20037f85fc17f]) 14 (i - 147)) else (unpack (packDigits [0x82820628182060, 0x40848612082920a, 0x181860216185061, 0x226289062218692, 0x124088e8e3248a9, 0x2623969258194]) 14 (i - 172))))) (fun i : Nat => if Nat.blt i 154 then (if Nat.blt i 77 then (if Nat.blt i 38 then (unpack (packDigits [0x160370b02f0001f, 0x2b05d2803f1f03b, 0x3b06d3605f3105e, 0x4b0754606f4106e, 0x5d0795807753076, 0x6f07d6a07b6507a, 0x10087907f7207e, 0x40280301202011, 0xa31d0931408029, 0x76200601105008, 0xc008060280501c, 0xf01c0e0120d011, 0x143141301d]) 20 i) else (unpack (packDigits [0x1101d1000815329, 0x1101c1001012314, 0x1a0121801117008, 0x1e3291d3141c035, 0x190101b02819034, 0x21011200081b010, 0x263142502923012, 0x240342202827335, 0x2901c2401022010, 0x2d01d2c0082a028, 0x303362e03609035, 0x2f0280503402c38, 0x320112e0082f028]) 20 (i - 38))) else (if Nat.blt i 115 then (unpack (packDigits [0x333342c03601035, 0x2f00803c3835336, 0x3931c370283492c, 0x3801c380103a640, 0x140353d0113c008, 0xdc38406363e036, 0x3f0283f32810034, 0xc0354201d3e008, 0x45636436343c036, 0x4492c3f0080ec38, 0x4a940493284701c, 0x4c008480104801c, 0x500294d028]) 20 (i - 77)) else (unpack (packDigits [0x52636510361d035, 0x4f6204e32a18c38, 0x510084e01c1992c, 0x170355601d5401c, 0x1ac38576364c036, 0x590341b92c55314, 0x5a6345c9405b328, 0x5f01c5e0085a028, 0x63036260356201d, 0x6031421c3864936, 0x6101c2292c6162a, 0x680296602863008, 0x699365e03620035]) 20 (i - 115)))) else (if Nat.blt i 231 then (if Nat.blt i 192 then (unpack (packDigits [0x2492c6762023c38, 0x6ec406d3346b028, 0x700286c0286c934, 0x750347302871034, 0x740347864077340, 0x760287401c76334, 0x830297c0287a01c, 0x940418d0408b034, 0xaa328a431d9831c, 0xb8341b0340ad334, 0xbd94ebc94cbb64c, 0xc3f4cc2c4ebfc4c, 0x7d0107b01c]) 20 (i - 154)) else (unpack (packDigits [0x7e0298203580011, 0x81010810347f930, 0x8ac4c8831c84040, 0x866348794085010, 0x899408503486010, 0x8931c8703486028, 0x909408e6428cc40, 0x916368f63493942, 0x840288f63492030, 0x8501c97c4c9531c, 0x870288601c96940, 0x8801d7d01c9631c, 0x9e6409933595035]) 20 (i - 192))) else (if Nat.blt i 269 then (unpack (packDigits [0xa3942a19409f642, 0x9c9409a6407e01c, 0x7f01c9b9309dc3c, 0x8901da06349a329, 0xa26369c32996029, 0xa534080028a0634, 0x8101ca9c4ca894c, 0xa6334a7940a6640, 0xab3407b010a7334, 0xafc40ae340acc40, 0xb4940b2642b1640, 0xb5636b3634b7942, 0xb3634b6630]) 20 (i - 231)) else (unpack (packDigits [0xb994ca531c82028, 0xa731ca631cbac4c, 0x9e31cae328ab31c, 0xb9335b1334a831d, 0xb23349f31c8e034, 0xa031c8f028be940, 0x900348a029b3328, 0xa931da131c97035, 0xc0942ba335b4334, 0xb5328a231c91028, 0x9303492028c133c, 0xbe940b7334a331c, 0xaf334ac3288c034]) 20 (i - 269))))) 5 12 6
def m15744480root := rootAt 15744480 9443488 m15744480stock 7 196 m15744480bounds m15744480forest m15744480links
def m15744480node := nodeAt 15744480 9443488 m15744480stock 7 196 m15744480bounds m15744480forest m15744480links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480roots_0 : treeBlock 0 128 m15744480root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480roots : treeBlock 0 128 m15744480root = true := m15744480roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_0 : treeBlock 0 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_12 : treeBlock 12 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_24 : treeBlock 24 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_36 : treeBlock 36 6 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_42 : treeBlock 42 7 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_49 : treeBlock 49 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_61 : treeBlock 61 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_73 : treeBlock 73 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_85 : treeBlock 85 6 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_91 : treeBlock 91 7 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_98 : treeBlock 98 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_110 : treeBlock 110 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_122 : treeBlock 122 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_134 : treeBlock 134 6 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_140 : treeBlock 140 7 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_147 : treeBlock 147 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_159 : treeBlock 159 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_171 : treeBlock 171 12 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_183 : treeBlock 183 6 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes_189 : treeBlock 189 7 m15744480node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480nodes : treeBlock 0 196 m15744480node = true := (@treeBlock_merge 0 98 98 m15744480node (@treeBlock_merge 0 49 49 m15744480node (@treeBlock_merge 0 24 25 m15744480node (@treeBlock_merge 0 12 12 m15744480node m15744480nodes_0 m15744480nodes_12) (@treeBlock_merge 24 12 13 m15744480node m15744480nodes_24 (@treeBlock_merge 36 6 7 m15744480node m15744480nodes_36 m15744480nodes_42))) (@treeBlock_merge 49 24 25 m15744480node (@treeBlock_merge 49 12 12 m15744480node m15744480nodes_49 m15744480nodes_61) (@treeBlock_merge 73 12 13 m15744480node m15744480nodes_73 (@treeBlock_merge 85 6 7 m15744480node m15744480nodes_85 m15744480nodes_91)))) (@treeBlock_merge 98 49 49 m15744480node (@treeBlock_merge 98 24 25 m15744480node (@treeBlock_merge 98 12 12 m15744480node m15744480nodes_98 m15744480nodes_110) (@treeBlock_merge 122 12 13 m15744480node m15744480nodes_122 (@treeBlock_merge 134 6 7 m15744480node m15744480nodes_134 m15744480nodes_140))) (@treeBlock_merge 147 24 25 m15744480node (@treeBlock_merge 147 12 12 m15744480node m15744480nodes_147 m15744480nodes_159) (@treeBlock_merge 171 12 13 m15744480node m15744480nodes_171 (@treeBlock_merge 183 6 7 m15744480node m15744480nodes_183 m15744480nodes_189)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744480lower : Lower 15744480 m15744480stock 9443488 8 :=
  checkedBound (bounds := m15744480bounds) (count := 196) (fuel := 7) (forest := m15744480forest) (links := m15744480links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m11545600lower) m7347200lower) m3148896lower) m15744000lower) m7347424lower) m11545952lower) m13645216lower) m14694848lower) (by decide +kernel) m15744480roots m15744480nodes
def m15744015stock : List Nat := [15, 15360, 1049601, 2099202, 4198404, 8396808, 15728640]
def m15744015fact : Nat × List Nat × Nat × Nat := (15744015, m15744015stock, 8, 9443331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744015lower : Lower 15744015 m15744015stock 9443331 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880421084, 0xbd6d421084211ab, 0x4]) 5 i.val)) m15744480lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15744495stock : List Nat := [15, 480, 15360, 1049633, 2099266, 4198532, 8397064, 15728640]
def m15744495fact : Nat × List Nat × Nat × Nat := (15744495, m15744495stock, 9, 9443491)
def m15744495bounds : BoundsList := [m15744480fact, m15744015fact]
def m15744495forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15744495links : LinksFn := fun _ _ => none
def m15744495root := rootAt 15744495 9443491 m15744495stock 8 0 m15744495bounds m15744495forest m15744495links
def m15744495node := nodeAt 15744495 9443491 m15744495stock 8 0 m15744495bounds m15744495forest m15744495links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495roots_0 : treeBlock 0 256 m15744495root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495roots : treeBlock 0 256 m15744495root = true := m15744495roots_0
theorem m15744495nodes : treeBlock 0 0 m15744495node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15744495lower : Lower 15744495 m15744495stock 9443491 9 :=
  checkedBound (bounds := m15744495bounds) (count := 0) (fuel := 8) (forest := m15744495forest) (links := m15744495links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744015lower) m15744480lower) (by decide +kernel) m15744495roots m15744495nodes
def m32538592stock : List Nat := [992, 31744, 1049632, 2099264, 4198528, 8397056, 16794112, 32505856]
def m32538592fact : Nat × List Nat × Nat × Nat := (32538592, m32538592stock, 8, 9443488)
def m32538592bounds : BoundsList := [m15744480fact]
def m32538592forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32538592links : LinksFn := fun _ _ => none
def m32538592root := rootAt 32538592 9443488 m32538592stock 7 0 m32538592bounds m32538592forest m32538592links
def m32538592node := nodeAt 32538592 9443488 m32538592stock 7 0 m32538592bounds m32538592forest m32538592links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538592roots_0 : treeBlock 0 256 m32538592root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538592roots : treeBlock 0 256 m32538592root = true := m32538592roots_0
theorem m32538592nodes : treeBlock 0 0 m32538592node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538592lower : Lower 32538592 m32538592stock 9443488 8 :=
  checkedBound (bounds := m32538592bounds) (count := 0) (fuel := 7) (forest := m32538592forest) (links := m32538592links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m15744480lower) (by decide +kernel) m32538592roots m32538592nodes
def m32537631stock : List Nat := [31, 31744, 1049601, 2099202, 4198404, 8396808, 16793616, 32505856]
def m32537631fact : Nat × List Nat × Nat × Nat := (32537631, m32537631stock, 8, 9443331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32537631lower : Lower 32537631 m32537631stock 9443331 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6288308805294a5, 0xbd6d4294a52b9ab, 0x18]) 5 i.val)) m32538592lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m22042272stock : List Nat := [672, 21504, 1049632, 4198528, 16794112, 22020096]
def m22042272fact : Nat × List Nat × Nat × Nat := (22042272, m22042272stock, 5, 1052832)
def m22042272bounds : BoundsList := []
def m22042272forest : ForestFn := fun i => decodeNode 2 14 (packDigits [0x2628cc7202f00b8, 0x24d]) i
def m22042272links : LinksFn := dagLookupLinks 0x2b48a902 (packDigits [0x934231c102f002e, 0x331c36284]) 5 2 12 3 1 3
def m22042272root := rootAt 22042272 1052832 m22042272stock 4 5 m22042272bounds m22042272forest m22042272links
def m22042272node := nodeAt 22042272 1052832 m22042272stock 4 5 m22042272bounds m22042272forest m22042272links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22042272roots_0 : treeBlock 0 64 m22042272root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22042272roots : treeBlock 0 64 m22042272root = true := m22042272roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22042272nodes_0 : treeBlock 0 5 m22042272node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22042272nodes : treeBlock 0 5 m22042272node = true := m22042272nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22042272lower : Lower 22042272 m22042272stock 1052832 5 :=
  checkedBound (bounds := m22042272bounds) (count := 5) (fuel := 4) (forest := m22042272forest) (links := m22042272links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m22042272roots m22042272nodes
def m23091904stock : List Nat := [704, 22528, 2099264, 4198528, 16794112, 23068672]
def m23091904fact : Nat × List Nat × Nat × Nat := (23091904, m23091904stock, 4, 6272)
def m23091904bounds : BoundsList := []
def m23091904forest : ForestFn := fun i => decodeNode 1 6 0xe5e i
def m23091904links : LinksFn := dagLookupLinks 0x119 0x1e0f 3 1 5 1 1 2
def m23091904root := rootAt 23091904 6272 m23091904stock 3 2 m23091904bounds m23091904forest m23091904links
def m23091904node := nodeAt 23091904 6272 m23091904stock 3 2 m23091904bounds m23091904forest m23091904links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091904roots_0 : treeBlock 0 64 m23091904root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091904roots : treeBlock 0 64 m23091904root = true := m23091904roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091904nodes_0 : treeBlock 0 2 m23091904node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091904nodes : treeBlock 0 2 m23091904node = true := m23091904nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23091904lower : Lower 23091904 m23091904stock 6272 4 :=
  checkedBound (bounds := m23091904bounds) (count := 2) (fuel := 3) (forest := m23091904forest) (links := m23091904links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m23091904roots m23091904nodes
def m24141536stock : List Nat := [736, 23552, 1049632, 2099264, 4198528, 16794112, 24117248]
def m24141536fact : Nat × List Nat × Nat × Nat := (24141536, m24141536stock, 7, 1054880)
def m24141536bounds : BoundsList := [m7347424fact, m22042272fact, m23091904fact]
def m24141536forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0xc02420280407c0, 0x706315040442010, 0x31d0650066341cc, 0x30044c05e001740, 0x4100283c17c0634, 0x11418a51329440, 0x3e4d50635400490, 0x1893464c718029, 0x634758a9c31c3f1, 0x84c960634724d1d, 0xa2463670ca21010, 0x935718aa6934718, 0xaa502a31d3e4d9c, 0x2d940b4c78fc40, 0x934c4cc309363f1, 0x3e500fc40c25030, 0xdb8c403e4d36942, 0x3108fc413e4]) i
def m24141536links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 30 then (unpack (packDigits [0x8a01221c821804, 0x448809001c42cc5, 0x52b8540a8132260, 0x40280500a013121, 0x2c4171aa4522a05, 0x1d932962]) 11 i) else (unpack (packDigits [0x420804f4de83d0, 0x14e284328610861, 0x98730260493903, 0xa1540a633d2784f, 0x57d6f0dc2aeb586, 0x351664c8]) 11 (i - 30))) (fun i : Nat => if Nat.blt i 54 then (if Nat.blt i 27 then (unpack (packDigits [0x7cb05e28174001f, 0x31d14c541028381, 0xc0404011080249, 0x631c080a03008, 0x31c1d8d0301c225, 0x300446314100a07, 0x570293c0a0d634, 0x31ea4c75b31c141, 0x2c]) 18 i) else (unpack (packDigits [0x35942d2502f936, 0x10eb10b9c41df1, 0x558d540124c0450, 0x41262944ca56935, 0x31c081012010440, 0xc0d1ac40225018, 0x71931c664d07634, 0x62a180d5801d400, 0x1c]) 18 (i - 27))) else (if Nat.blt i 81 then (unpack (packDigits [0xd659348d8d9f634, 0x934758d289369e4, 0x798a603251c0a5e, 0x76462888ca21010, 0x62848072662a640, 0x4c0a24628798d1d, 0x14028af102a940, 0x33070c72ec40b65, 0x30]) 18 (i - 54)) else (unpack (packDigits [0x731934cf1032940, 0x3578c73132474c, 0xb4c7aa31d7cc708, 0x7369348cc733935, 0x31d94c71a02990c, 0x98c738936b8c7ab, 0xd2731c580a31330, 0x934a0c733940ca4, 0x36]) 18 (i - 81)))) 4 12 5
def m24141536root := rootAt 24141536 1054880 m24141536stock 6 59 m24141536bounds m24141536forest m24141536links
def m24141536node := nodeAt 24141536 1054880 m24141536stock 6 59 m24141536bounds m24141536forest m24141536links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536roots_0 : treeBlock 0 128 m24141536root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536roots : treeBlock 0 128 m24141536root = true := m24141536roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes_0 : treeBlock 0 7 m24141536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes_7 : treeBlock 7 7 m24141536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes_14 : treeBlock 14 7 m24141536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes_21 : treeBlock 21 8 m24141536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes_29 : treeBlock 29 7 m24141536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes_36 : treeBlock 36 8 m24141536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes_44 : treeBlock 44 7 m24141536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes_51 : treeBlock 51 8 m24141536node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536nodes : treeBlock 0 59 m24141536node = true := (@treeBlock_merge 0 29 30 m24141536node (@treeBlock_merge 0 14 15 m24141536node (@treeBlock_merge 0 7 7 m24141536node m24141536nodes_0 m24141536nodes_7) (@treeBlock_merge 14 7 8 m24141536node m24141536nodes_14 m24141536nodes_21)) (@treeBlock_merge 29 15 15 m24141536node (@treeBlock_merge 29 7 8 m24141536node m24141536nodes_29 m24141536nodes_36) (@treeBlock_merge 44 7 8 m24141536node m24141536nodes_44 m24141536nodes_51)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141536lower : Lower 24141536 m24141536stock 1054880 7 :=
  checkedBound (bounds := m24141536bounds) (count := 59) (fuel := 6) (forest := m24141536forest) (links := m24141536links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m23091904lower) m22042272lower) m7347424lower) (by decide +kernel) m24141536roots m24141536nodes
def m24140823stock : List Nat := [23, 23552, 1049601, 2099202, 4198404, 16793616, 24117248]
def m24140823fact : Nat × List Nat × Nat × Nat := (24140823, m24140823stock, 7, 1054723)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24140823lower : Lower 24140823 m24140823stock 1054723 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880318c63, 0x1d6d418c631b86b, 0x18]) 5 i.val)) m24141536lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m24141559stock : List Nat := [23, 736, 23552, 1049633, 2099266, 4198532, 16794128, 24117248]
def m24141559fact : Nat × List Nat × Nat × Nat := (24141559, m24141559stock, 8, 1054883)
def m24141559bounds : BoundsList := [m24141536fact, m24140823fact]
def m24141559forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m24141559links : LinksFn := fun _ _ => none
def m24141559root := rootAt 24141559 1054883 m24141559stock 7 0 m24141559bounds m24141559forest m24141559links
def m24141559node := nodeAt 24141559 1054883 m24141559stock 7 0 m24141559bounds m24141559forest m24141559links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141559roots_0 : treeBlock 0 256 m24141559root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141559roots : treeBlock 0 256 m24141559root = true := m24141559roots_0
theorem m24141559nodes : treeBlock 0 0 m24141559node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24141559lower : Lower 24141559 m24141559stock 1054883 8 :=
  checkedBound (bounds := m24141559bounds) (count := 0) (fuel := 7) (forest := m24141559forest) (links := m24141559links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m24140823lower) m24141536lower) (by decide +kernel) m24141559roots m24141559nodes
def m7399stock : List Nat := [7, 224, 1057, 2114, 4228, 7168]
def m7399fact : Nat × List Nat × Nat × Nat := (7399, m7399stock, 6, 6307)
def m7399bounds : BoundsList := []
def m7399forest : ForestFn := fun i => decodeNode 5 16 (packDigits [0x383036002e001e0, 0xc005a0650303840, 0xc5086389020805, 0xc50c638d020c06a, 0x7e00740072006c0, 0x940515039406930, 0xc8136698651366]) i
def m7399links : LinksFn := dagLookupLinks (packDigits [0x340c1288a02800a, 0x44510404e2380d1, 0x581605455050522, 0x705c06c59258d60, 0x2027c5d2]) (packDigits [0x168406c102e000f, 0x9e0d8b06a382e18, 0x71207e883a401c, 0x4020201c159406, 0x204b1c2b141004, 0x6b1c3b14180409, 0xe405d94260d0d02, 0x54142ccd14038c, 0x40e30cd14050a81, 0x18638b0285]) 10 4 11 5 1 5
def m7399root := rootAt 7399 6307 m7399stock 5 26 m7399bounds m7399forest m7399links
def m7399node := nodeAt 7399 6307 m7399stock 5 26 m7399bounds m7399forest m7399links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7399roots_0 : treeBlock 0 64 m7399root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7399roots : treeBlock 0 64 m7399root = true := m7399roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7399nodes_0 : treeBlock 0 6 m7399node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7399nodes_6 : treeBlock 6 7 m7399node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7399nodes_13 : treeBlock 13 6 m7399node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7399nodes_19 : treeBlock 19 7 m7399node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7399nodes : treeBlock 0 26 m7399node = true := (@treeBlock_merge 0 13 13 m7399node (@treeBlock_merge 0 6 7 m7399node m7399nodes_0 m7399nodes_6) (@treeBlock_merge 13 6 7 m7399node m7399nodes_13 m7399nodes_19))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7399lower : Lower 7399 m7399stock 6307 6 :=
  checkedBound (bounds := m7399bounds) (count := 26) (fuel := 5) (forest := m7399forest) (links := m7399links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) m7399roots m7399nodes
def m23254stock : List Nat := [22, 704, 2114, 4228, 16912, 22528]
def m23254fact : Nat × List Nat × Nat × Nat := (23254, m23254stock, 5, 6274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m23254lower : Lower 23254 m23254stock 6274 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9c05818000000, 0x18070000001001, 0x9]) 5 i.val)) m22042272lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m22197stock : List Nat := [21, 672, 1057, 4228, 16912, 21504]
def m22197fact : Nat × List Nat × Nat × Nat := (22197, m22197stock, 5, 4257)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m22197lower : Lower 22197 m22197stock 4257 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8921284e108421, 0xa82c0842109020, 0xe]) 5 i.val)) m22042272lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m20083stock : List Nat := [19, 608, 1057, 2114, 16912, 19456]
def m20083fact : Nat × List Nat × Nat × Nat := (20083, m20083stock, 5, 2083)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20083lower : Lower 20083 m20083stock 2083 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x118820082210842, 0x1284b1084212445, 0xe]) 5 i.val)) m22042272lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m24311stock : List Nat := [23, 736, 1057, 2114, 4228, 16912, 23552]
def m24311fact : Nat × List Nat × Nat × Nat := (24311, m24311stock, 7, 6307)
def m24311bounds : BoundsList := [m7399fact, m23254fact, m22197fact, m20083fact]
def m24311forest : ForestFn := fun i => decodeNode 5 16 (packDigits [0xbe00bc00ba003e0, 0x460506038506840, 0x56685668903a505, 0x668e650d06a466c, 0x6d166916504c80d, 0x44c804c81465246, 0xc8]) i
def m24311links : LinksFn := dagLookupLinks (packDigits [0xc8a826100804004, 0x499452210280401, 0x78b8988b95c2c54, 0x9945212fa]) (packDigits [0x2f8417810ba001f, 0xa0ca0c06a20340c, 0x716c84ae404d94, 0xb66c5334200e8a, 0x204b341c150c0a, 0x6b281c08120446, 0x828398e1ccd0fc8, 0xc499b22cd0d0522, 0x1a0e070e03a301, 0x4940a09050a6402, 0x60a1463a8b1c3c1, 0x498e1]) 9 3 11 5 1 4
def m24311root := rootAt 24311 6307 m24311stock 6 23 m24311bounds m24311forest m24311links
def m24311node := nodeAt 24311 6307 m24311stock 6 23 m24311bounds m24311forest m24311links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24311roots_0 : treeBlock 0 128 m24311root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24311roots : treeBlock 0 128 m24311root = true := m24311roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24311nodes_0 : treeBlock 0 11 m24311node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24311nodes_11 : treeBlock 11 12 m24311node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24311nodes : treeBlock 0 23 m24311node = true := (@treeBlock_merge 0 11 12 m24311node m24311nodes_0 m24311nodes_11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m24311lower : Lower 24311 m24311stock 6307 7 :=
  checkedBound (bounds := m24311bounds) (count := 23) (fuel := 6) (forest := m24311forest) (links := m24311links)
    (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20083lower) m22197lower) m23254lower) m7399lower) (by decide +kernel) m24311roots m24311nodes
def m32767stock : List Nat := [31, 992, 1057, 2114, 4228, 8456, 16912, 31744]
def m32767fact : Nat × List Nat × Nat × Nat := (32767, m32767stock, 7, 6307)
def m32767bounds : BoundsList := [m24311fact]
def m32767forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m32767links : LinksFn := fun _ _ => none
def m32767root := rootAt 32767 6307 m32767stock 6 0 m32767bounds m32767forest m32767links
def m32767node := nodeAt 32767 6307 m32767stock 6 0 m32767bounds m32767forest m32767links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32767roots_0 : treeBlock 0 256 m32767root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32767roots : treeBlock 0 256 m32767root = true := m32767roots_0
theorem m32767nodes : treeBlock 0 0 m32767node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32767lower : Lower 32767 m32767stock 6307 7 :=
  checkedBound (bounds := m32767bounds) (count := 0) (fuel := 6) (forest := m32767forest) (links := m32767links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m24311lower) (by decide +kernel) m32767roots m32767nodes
def m14694414stock : List Nat := [14, 14336, 2099202, 4198404, 8396808, 14680064]
def m14694414fact : Nat × List Nat × Nat × Nat := (14694414, m14694414stock, 6, 8394754)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694414lower : Lower 14694414 m14694414stock 8394754 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x600030880000000, 0xbd6c000000001ab]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m14694862stock : List Nat := [14, 448, 14336, 2099266, 4198532, 8397064, 14680064]
def m14694862fact : Nat × List Nat × Nat × Nat := (14694862, m14694862stock, 7, 8394882)
def m14694862bounds : BoundsList := [m14694848fact, m14694414fact]
def m14694862forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14694862links : LinksFn := fun _ _ => none
def m14694862root := rootAt 14694862 8394882 m14694862stock 6 0 m14694862bounds m14694862forest m14694862links
def m14694862node := nodeAt 14694862 8394882 m14694862stock 6 0 m14694862bounds m14694862forest m14694862links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694862roots_0 : treeBlock 0 128 m14694862root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694862roots : treeBlock 0 128 m14694862root = true := m14694862roots_0
theorem m14694862nodes : treeBlock 0 0 m14694862node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14694862lower : Lower 14694862 m14694862stock 8394882 7 :=
  checkedBound (bounds := m14694862bounds) (count := 0) (fuel := 6) (forest := m14694862forest) (links := m14694862links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14694414lower) m14694848lower) (by decide +kernel) m14694862roots m14694862nodes
def m31488990stock : List Nat := [30, 960, 30720, 2099266, 4198532, 8397064, 16794128, 31457280]
def m31488990fact : Nat × List Nat × Nat × Nat := (31488990, m31488990stock, 7, 8394882)
def m31488990bounds : BoundsList := [m14694862fact]
def m31488990forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m31488990links : LinksFn := fun _ _ => none
def m31488990root := rootAt 31488990 8394882 m31488990stock 6 0 m31488990bounds m31488990forest m31488990links
def m31488990node := nodeAt 31488990 8394882 m31488990stock 6 0 m31488990bounds m31488990forest m31488990links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31488990roots_0 : treeBlock 0 256 m31488990root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31488990roots : treeBlock 0 256 m31488990root = true := m31488990roots_0
theorem m31488990nodes : treeBlock 0 0 m31488990node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31488990lower : Lower 31488990 m31488990stock 8394882 7 :=
  checkedBound (bounds := m31488990bounds) (count := 0) (fuel := 6) (forest := m31488990forest) (links := m31488990links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14694862lower) (by decide +kernel) m31488990roots m31488990nodes
def m30439328stock : List Nat := [928, 29696, 1049632, 4198528, 8397056, 16794112, 30408704]
def m30439328fact : Nat × List Nat × Nat × Nat := (30439328, m30439328stock, 7, 9441440)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30439328lower : Lower 30439328 m30439328stock 9441440 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xbd9202a0e000000, 0x29ac0000006014, 0xe]) 5 i.val)) m24141536lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m30439357stock : List Nat := [29, 928, 29696, 1049633, 4198532, 8397064, 16794128, 30408704]
def m30439357fact : Nat × List Nat × Nat × Nat := (30439357, m30439357stock, 7, 9441441)
def m30439357bounds : BoundsList := [m30439328fact]
def m30439357forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m30439357links : LinksFn := fun _ _ => none
def m30439357root := rootAt 30439357 9441441 m30439357stock 6 0 m30439357bounds m30439357forest m30439357links
def m30439357node := nodeAt 30439357 9441441 m30439357stock 6 0 m30439357bounds m30439357forest m30439357links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30439357roots_0 : treeBlock 0 256 m30439357root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30439357roots : treeBlock 0 256 m30439357root = true := m30439357roots_0
theorem m30439357nodes : treeBlock 0 0 m30439357node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m30439357lower : Lower 30439357 m30439357stock 9441441 7 :=
  checkedBound (bounds := m30439357bounds) (count := 0) (fuel := 6) (forest := m30439357forest) (links := m30439357links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m30439328lower) (by decide +kernel) m30439357roots m30439357nodes
def m28340091stock : List Nat := [27, 864, 27648, 1049633, 2099266, 8397064, 16794128, 28311552]
def m28340091fact : Nat × List Nat × Nat × Nat := (28340091, m28340091stock, 7, 9439267)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28340091lower : Lower 28340091 m28340091stock 9439267 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x128830880941845, 0xbd45410842139ab, 0x18]) 5 i.val)) m30439357lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m28339227stock : List Nat := [27, 27648, 1049601, 2099202, 8396808, 16793616, 28311552]
def m28339227fact : Nat × List Nat × Nat × Nat := (28339227, m28339227stock, 7, 9439235)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28339227lower : Lower 28339227 m28339227stock 9439235 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xbd48200c2210842, 0x129ab1084216054, 0xe]) 5 i.val)) m24141536lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m32538623stock : List Nat := [31, 992, 31744, 1049633, 2099266, 4198532, 8397064, 16794128, 32505856]
def m32538623fact : Nat × List Nat × Nat × Nat := (32538623, m32538623stock, 10, 9443491)
def m32538623bounds : BoundsList := [m15744495fact, m32538592fact, m32537631fact, m24141559fact, m32767fact, m31488990fact, m30439357fact, m28340091fact, m24311fact, m24140823fact, m24141536fact, m28339227fact, m30439328fact]
def m32538623forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 345 then (if Nat.blt i 172 then (if Nat.blt i 86 then (if Nat.blt i 43 then (unpack (packDigits [0x803c0081fc00, 0x101000401a00401, 0xe00e02a0046980, 0x20638048cd0080, 0x98d00c01a00e628, 0xe634038c6803, 0x48024088100014a, 0x8a01400f0220400, 0x82c008058050089, 0x806a0b00d018008, 0x801619a82c31405, 0x2c92c058c6a0b18, 0x63a088c501149a8, 0x111a0822340088, 0x2640098c5208988, 0x8208b0e01132082, 0x31e0058]) 23 i) else (unpack (packDigits [0xb4654008d302b, 0xa4d02d31405c64, 0x8e8623140c46680, 0xc4682188d00331, 0x99003731a862620, 0x86292c0c4c8218, 0xf4c52009880014a, 0x4b00132680264c0, 0x8294010526a00a, 0x5298222504014a6, 0x470bd80094d00, 0x9431d1206282401, 0x680238ca4481940, 0x4f18e89a314134, 0xe62011c652268ca, 0x802998d05331488, 0x63511cc]) 23 (i - 43))) else (if Nat.blt i 129 then (unpack (packDigits [0xd000c8223990056, 0xd81005a0090b217, 0xa00b404c168c802, 0x1652982d19005e1, 0x8070620200c201e, 0xc404018866831, 0xa0668338ca06132, 0xd30613200ce3341, 0xda640184668358, 0x802ca53061320, 0x447019a0e20081c, 0xea02a1c0c803980, 0x82380d007518e0, 0x4701a00f23141c0, 0x6401ec6503d8c7, 0x543819007e1948e, 0x31c2006]) 23 (i - 86)) else (unpack (packDigits [0xa1c0682380d0080, 0x29880853200e062, 0x960e0c38214c6c4, 0x164c80450c50594, 0x19008d1a011831d, 0x412033616529846, 0x4cc984818d09131, 0xd00596201209342, 0x12c34025c06c4b0, 0xc63a4b0d009918a, 0xa49632013632826, 0x4032a258c804f0c, 0x66c4b0d00a018e1, 0x8961a092c34028c, 0xe62029cc804b18a, 0x7053a4b0a731b14, 0x92c2598]) 23 (i - 129)))) else (if Nat.blt i 258 then (if Nat.blt i 215 then (unpack (packDigits [0xc2b86822cb0e096, 0x89880591a68b294, 0x1a166629164c985, 0x2ccc805a9900b33, 0x9900b831a8b294c, 0xb0b294c2e0c805c, 0xf8c985e18a0bc31, 0x904594a01786342, 0x8b294c304c98609, 0x528062a4d859326, 0xd4c749618e94c16, 0xb2f4431d28463a4, 0x2fc0031045961c0, 0xd002019e012338, 0x634033c09867a50, 0x3c673130cf4a01a, 0x403580]) 23 (i - 172)) else (unpack (packDigits [0x35cc686c00a0d7, 0xe0cd0d64a01ae04, 0xa01b86343746686, 0x358668700d30d64, 0x3130d64a01c4640, 0xa1cc00839408067, 0x95280740044e531, 0x500ea1941d401e3, 0x1dc31439408272a, 0x650780c74e5320, 0xa0f318f1ca9403c, 0xec329395280798c, 0xc40728d04e54a01, 0xe53149ca6403e4, 0xcc383f0c6c7e250, 0x3a672500ff18a19, 0x3404046]) 23 (i - 215))) else (if Nat.blt i 301 then (unpack (packDigits [0xa33989880a50102, 0x298d10631a20a32, 0x2620a9404212808, 0x43006c858d00ce6, 0x99010e18a216640, 0x22032844063a85, 0x4c650898c790b4a, 0x50116194a169404, 0xa1664046066c85a, 0xcc808d98810b1a0, 0xd91e4a021662942, 0x16c384792588f18, 0x898918d04ce61c2, 0x12631019c34d339, 0x6344a0c5267253, 0x989425012a32025, 0x62a3398]) 23 (i - 258)) else (unpack (packDigits [0x4bcc809698d12d, 0x918d4ce62625a94, 0x262649404ccc809, 0x4d8c989b1904ce6, 0x24b0ce32699cc4c, 0x2789353392989d, 0x398989f2504ce4a, 0xd11404a1280c4c3, 0x28802a50c2fe003, 0x698a301314400e, 0x314432029065851, 0x9802852c080a1a5, 0x20a700254c0042, 0x5500042a0010530, 0x602854c01ea8002, 0x26a801015301a2a, 0xdaa062455c0]) 23 (i - 301))))) else (if Nat.blt i 518 then (if Nat.blt i 431 then (if Nat.blt i 388 then (unpack (packDigits [0x564068ac807159, 0x80c915d00faa004, 0x8aaa0314540052a, 0x58c020b10c6d501, 0x1016201a2c431c, 0x2a031f540c50b1, 0xac022a618855031, 0xd16b0152d601e5, 0x2983355ac06ab58, 0x4054b8807971009, 0x4d4c19aae20345c, 0xec3405d8080bb00, 0x56a6007d4c3202, 0xd4c18a298035530, 0x8335530656a60c7, 0x4ea618854c31029, 0x1060cc]) 23 (i - 345)) else (unpack (packDigits [0x8618038c198a184, 0x181318302030662, 0x1831662b531268c, 0x531258a600418c0, 0x8c554b18a29692d, 0xa32631c52c638c8, 0x5864ec98c559318, 0xd019619432c0106, 0xb2632b64c698cb0, 0xd25ac9a4b19319a, 0x19f19b33e31d52, 0x9664167c682cf8d, 0x680d20cd9a418f2, 0x1a818fa96641690, 0x694c6a0c98d40d3, 0x40a58d054b19ba9, 0x63752cc]) 23 (i - 388))) else (if Nat.blt i 474 then (unpack (packDigits [0x952d870a599054b, 0xa0079b3026286c3, 0x2036c3146cc698d, 0x6e4638dc0c55b33, 0xc75b34a6370640, 0x637c31e6cd298de, 0x463ed98d09bf4a, 0x931c3310366c587, 0xb8c94c6ccc9ad99, 0x9e88e3190dc61a1, 0x61cb195286f4571, 0x8694c72cc80e619, 0x62ae78c51cf19a2, 0x1d318e39e31c744, 0xc31b74c62ae98c5, 0x80eb0cd1d60083a, 0x34c7586]) 23 (i - 431)) else (unpack (packDigits [0x74c66ae98c7dd3, 0xf8c75cf310ba662, 0xa0bbe34077c654e, 0x79063ce79905df1, 0x9905e41a03c832a, 0x63d034c7a063ee7, 0x3c656e7a531e832, 0x8adcf31039e3417, 0xb9e92c73cc82e79, 0x628f98d3143496, 0x71f618abe69407d, 0xe6c4c7d9280fb8c, 0x63cf9b131fa18eb, 0xdf31a13fac4c7f0, 0x26207cdeb0ff8c7, 0x98f99935f34a640, 0x321c083438118]) 23 (i - 474)))) else (if Nat.blt i 604 then (if Nat.blt i 561 then (unpack (packDigits [0x50de8b023d1204, 0x1b132094a641262, 0xa641a628830c42a, 0x840c990631320d4, 0x31620c62642094c, 0x42a62850deb106, 0x552990b19321631, 0x162194ac4326218, 0x43a94c870c830ab, 0x690fb0fa1d321, 0xfa21321442c4c87, 0x4a94c85466911b0, 0x6391300722631fc, 0xe2532044c634898, 0xaf45895e8912990, 0x7f17b1321532045, 0x1c8c0c]) 23 (i - 518)) else (unpack (packDigits [0x8c0c69180c7230, 0x7bd122f321c5e64, 0x14a866408dde8b1, 0x8ed2991d1932393, 0x31323a01a478c3e, 0x6c723348fd87d1f, 0xe5eb120b1624132, 0xd624462c48894d8, 0x47264e91d8b11cb, 0xcc54a1993a497ac, 0x324c4a649864c92, 0xa094c93d29925b1, 0xc852931324f3214, 0x25462c4a894d92c, 0x664e95d8b125bd6, 0x56a1993a597ac49, 0x65896cc]) 23 (i - 561))) else (if Nat.blt i 647 then (unpack (packDigits [0x896deb12e31625c, 0xdbd625f62c4be95, 0xac4c4c589898b12, 0x50e4c92dbd925b7, 0x1932683104ce64c, 0x64d664299d29934, 0xb929935a4b26c32, 0x90e6761c4d692c9, 0x4cec589c52b1389, 0x18713a190e744a6, 0xd27861fce8c399d, 0xf06349e06693c00, 0xe893a310e7449a4, 0xe806264cef459d1, 0xc39a0187140190, 0x694200d28461fd0, 0x634a106]) 23 (i - 604)) else (unpack (packDigits [0x4a018874024d284, 0x3bd12677a2d00f4, 0x2c51c64d50de8b3, 0xa45e9547993a8f6, 0x18d2934a0522040, 0x552a64ea55eb147, 0x652814b8d02977a, 0x5629b496286634a, 0x53c94d50d8b14da, 0x98b14fa5629f327, 0x3aa362c53c958a7, 0x8694ea95eb14f25, 0xc9f543161434aca, 0x6a892855094faa0, 0xcf5850cc9956494, 0xa157253eae327d5, 0x326565251aba4]) 23 (i - 647)))))) i; (w &&& 1023, w >>> 10)
def m32538623links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 346 then (if Nat.blt i 173 then (if Nat.blt i 86 then (if Nat.blt i 43 then (unpack (packDigits [0x2a0024300ad0005, 0xe402c102c002a10, 0x103c003a1036202, 0x442042103e203c, 0x681050c04a30481, 0xb06e106a206a00, 0x108800861086007, 0x8a008a008a0088, 0x8a108a008a008a0, 0x810923090108c20, 0x10a020a0009a309, 0xa610a4]) 16 i) else (unpack (packDigits [0xb820b040ae10a83, 0xc10c4c0be30bc10, 0x10e430e210de20d, 0xf220f200ec30ea, 0xfe30fa20f810f61, 0x651122108510420, 0x112651241120211, 0x146313a61324130, 0x4e114e014c114c0, 0x801561156015031, 0x215e415a2158115, 0x16a0166]) 16 (i - 43))) else (if Nat.blt i 129 then (unpack (packDigits [0x7731722172016a4, 0x601a601a4119c41, 0x51a821a801a611a, 0x1be01bc11b631ac, 0xc811c231c011be1, 0x411ce31ca21ca01, 0xe1de31dc11d631d, 0x2021202020011e4, 0x80208020422040, 0xa320a0208120802, 0x21222101210020, 0x2162216]) 16 (i - 86)) else (unpack (packDigits [0x1e221a221a021a0, 0xa023a023a0222c2, 0x3240123c223a123, 0x24a224a02481242, 0x5a225a0256224e4, 0xc1262d25e225e02, 0x3280027e127e027, 0x288228612860280, 0x900290028c228c0, 0x622922292029012, 0x2b202b2029ac29, 0x2b212b202b2]) 16 (i - 129)))) else (if Nat.blt i 259 then (if Nat.blt i 216 then (unpack (packDigits [0xc422be32b642b41, 0xe22d262ce22c832, 0x52e842e612e222d, 0x2fc32fc02fa12f0, 0x160310330c23025, 0x633222318531613, 0x13401336532c532, 0x36c236823642343, 0x83337a437433702, 0x203b203b013a843, 0x53b423b403b213b, 0x3c233b8]) 16 (i - 173)) else (unpack (packDigits [0xcc13ca13ca03c81, 0x623d603d413ce33, 0x13e233e013da33d, 0x40c13f0e3ea33e8, 0x102410040e140e0, 0x414140414041404, 0x41a04162416041, 0x41e041e041a241a, 0x2a14262424141e3, 0x80430c42c242c04, 0x344c14482448044, 0x454144e]) 16 (i - 216))) else (if Nat.blt i 302 then (unpack (packDigits [0x62245a445624560, 0xa246a0466246604, 0x148a0488146ed46, 0x490048c248c048a, 0x940494049024900, 0xe049c149a149434, 0x24a404a2149e249, 0x4c004c004a8c4a4, 0xca34c244c014c00, 0xe54da24d434d024, 0x34ee04ec14e824d, 0x4f454ee]) 16 (i - 259)) else (unpack (packDigits [0x43504050214fe2, 0xc451a1516250a65, 0x5532352e2524551, 0x54c554825423538, 0x651560255845561, 0x4458f358a258625, 0x25be05bc15bc05b, 0x5c4e5c215c205be, 0x80606160605e13, 0x2362206220608d6, 0x162806280628062, 0x62a362a0628]) 16 (i - 302))))) else (if Nat.blt i 519 then (if Nat.blt i 432 then (if Nat.blt i 389 then (unpack (packDigits [0x301630063006300, 0x206320632063206, 0x63c063a1632463, 0x63e163c163c063c, 0x4c0640664006400, 0xc064c064c064c06, 0x6540654064c464, 0x65a065436540654, 0x5c165a165a065a0, 0x816661666065e46, 0x66721670166a366, 0x6802674]) 16 (i - 346)) else (unpack (packDigits [0x8c168a168626841, 0xc16963690368e16, 0x16a0169e169e069, 0x6aa86a816a426a2, 0xc816be56bc16ba1, 0x16ce16cc16ca16, 0x66d616d416d216d, 0x6e816e616e416d8, 0xf616f416ec46ea1, 0x4170216fa46f816, 0x170c57082706170, 0x7182716]) 16 (i - 389))) else (if Nat.blt i 475 then (unpack (packDigits [0x2ca7282724271c4, 0x407421742074017, 0x174a07481744274, 0x7521750174c274a, 0x580756175607541, 0xea75a275a075817, 0x77407721772075, 0x780077c27744774, 0xa0279e1782e7801, 0x817b617a687a417, 0x17c617c417ba57b, 0x7ca17c8]) 16 (i - 432)) else (unpack (packDigits [0xd217d017ce17cc1, 0x417e217e017d467, 0x17f017e847e617e, 0x7fe17f647f417f2, 0x85804280218001, 0x28184814281218, 0x83c1828a824282, 0x8440842183e283e, 0x4c184a184628441, 0x208501850084e18, 0xa85428540852185, 0x86c186c0858]) 16 (i - 475)))) else (if Nat.blt i 605 then (if Nat.blt i 562 then (unpack (packDigits [0x7a186e686e086e0, 0xa188e687e887c18, 0x8a2089e289c189, 0x8ae78a838a238a2, 0xc448c408c408bc4, 0x428cc48cc08cc08, 0x28da08d818d808d, 0x8e008de18de08da, 0xf608f608ee48e07, 0x808f618f608f608, 0x48fa78fa08f818f, 0x9100908]) 16 (i - 519)) else (unpack (packDigits [0x101910091009100, 0x4a9140912191209, 0x93219301928491, 0x938093619341934, 0x404940094009384, 0x409486948094809, 0x496099600954695, 0x97a297a097a0972, 0x8209801980097e1, 0xa598a098a098249, 0x99a229985994298, 0x9b849a6]) 16 (i - 562))) else (if Nat.blt i 648 then (unpack (packDigits [0xc809c049c009c00, 0x9d009c849c809, 0x29e089d849d049d, 0x9f439f409f409f0, 0xfe09fc19fc09fa1, 0x60a060a0229fe29, 0x1a1e0a1c1a06ba0, 0xa280a280a204a1e, 0x280a280a280a280, 0xa3e1a28ba280a, 0xa4a0a424a401a4, 0xa4a0a4a]) 16 (i - 605)) else (unpack (packDigits [0x4a0a4a0a4a0a4a0, 0x67a549a4e3a4a2a, 0x1a7a1a743a740a6, 0xa8c0a7e7a7e0a7c, 0x960a941a921a8c3, 0xccaa82aa42a967a, 0x2ac80ac80ac42aa, 0xada6ad81acc6ac8, 0x103af2fae85ae61, 0xc1b244b1e3b164b, 0x3b524b4c3b2efb2, 0xb681b604b5a]) 16 (i - 648)))))) (fun i : Nat => if Nat.blt i 730 then (if Nat.blt i 365 then (if Nat.blt i 182 then (if Nat.blt i 91 then (if Nat.blt i 45 then (unpack (packDigits [0x5f4460bd80007f, 0xf28417f3342fc2c, 0x400800300a80100, 0xcd02c19505431e0, 0x8786290ecc40180, 0x126a1fa4b03e326, 0x40454a688694110, 0xa34c00c0680100, 0x380200a0040200, 0xd31a01603401c, 0x462802066807a50, 0x50048ca00918e01, 0x918e0186340286, 0x1c038c680500a0, 0x600a00800e012, 0x300f022012038c5, 0x1d0806280a80a01, 0x423]) 23 i) else (unpack (packDigits [0x98a424310046341, 0xc04e64103cc6a12, 0x4808014b1042861, 0xca0143140103340, 0x82e011058010048, 0x63a0d0c501901a, 0x801b19a81832905, 0x3c92c074c6a0e18, 0x200c00d01f49a8, 0x1701402c01c060, 0x4010060038110d0, 0x38110c701901402, 0xe31a0280280680, 0x62806c050131900, 0xf80a01e01404c, 0xb1a602204000802, 0x4001c0380900d02, 0x2d3200260]) 23 (i - 45))) else (if Nat.blt i 136 then (unpack (packDigits [0x18a00801a05e934, 0xa01401c02405017, 0xc0241718d01401, 0xc501501a01601e0, 0x683410c863a188, 0x8c6a1798a435310, 0x4394960706410d, 0x2e0340580501d25, 0x200c00a0331a00, 0x3318e032034010, 0xc6280300680d00a, 0x680d80d03732005, 0x1d01a0380280dcc, 0x400c46501000d0, 0x81e99303219a042, 0x500e06632808806, 0x340ac6381181000, 0x683]) 23 (i - 91)) else (unpack (packDigits [0x8ca02401a07a628, 0xa04a0400340501a, 0x929820a5002f19, 0xd02e19401c0341, 0x5a32803c080130, 0x129820a4d03619a, 0xd02702006e32811, 0x889401092681c0c, 0xc40260d00470200, 0x45531a8a4629144, 0x231d1206282b990, 0x38250ca04b19489, 0x4e18e89a3141286, 0x31c13c650280ca4, 0x268cd04801a09e, 0x331a09c34012408, 0x341280682a19005, 0x4b02009e3]) 23 (i - 136)))) else (if Nat.blt i 273 then (if Nat.blt i 227 then (unpack (packDigits [0x1900533140a0340, 0x90ac634150c502b, 0xbc0803000785900, 0xcd88b18e9123141, 0x95a341254680478, 0x8c52581880af1a6, 0x4bb31b16e6352c, 0x8893630cc9a6019, 0x88265b0e0c64a61, 0x5c0260b4040331, 0x664017d2982e8d0, 0x682d80d05e3200b, 0x661940c20401786, 0x94c1b0c80350d30, 0x3201006200e0dc, 0x319a0c6334194c8, 0x341880683180d06, 0xce3]) 23 (i - 182)) else (unpack (packDigits [0x80a06819a0d2640, 0xa0c80341a065031, 0xa06683499006b19, 0x9006b1a00ce31c1, 0xca0341a0668369, 0x103698d0691a0, 0xd4740150e40111c, 0xf03141dc0822e80, 0x6543e8ca47a18e8, 0x8821a08d83351fc, 0x92c210c804198a, 0x383999007119a11, 0x791a00ec3401d46, 0x64019c6683d8ca0, 0x3d8c70681940f8, 0x11a010031c1f8c8, 0x1c1f0c80358cd08, 0x8018e0ea0]) 23 (i - 227))) else (if Nat.blt i 319 then (unpack (packDigits [0x78730088e2008, 0xe8f23141780523b, 0xb4652408c787e18, 0x8d8853100f83351, 0x10a64021d870431, 0x40504519007001a, 0x308c1a00e40401c, 0xe6034234c804725, 0xc503a01008d19a0, 0x9462012464c240, 0xc034244c683a80d, 0x804898a09349a0e, 0x9601b0c201224cc, 0x32926863a4c0c50, 0x2510cd89f19513a, 0x632014a62a29068, 0x3825126a55a4b0a, 0x971a0158c]) 23 (i - 273)) else (unpack (packDigits [0x8ca062008132340, 0xe0c6010270c804d, 0x806384f19009b18, 0x40a31a01423402, 0x14031c270c80320, 0xc0543280489131a, 0x789e18e93231425, 0x3833528c654508c, 0xc6c4998a4a73101, 0xaa61c15292c2a0, 0x40102a4c8053990, 0x98460c705d0200b, 0x5e01a0b60102b92, 0x40170020468c70, 0x84c0cd07801a0ee, 0x91940f20282c4c9, 0x401e80803300709, 0xb331a1343]) 23 (i - 319))))) else (if Nat.blt i 547 then (if Nat.blt i 456 then (if Nat.blt i 410 then (unpack (packDigits [0x80d0b64a6168640, 0xce03426c6683d, 0xa40383400a0b532, 0x8d09c19a0f80341, 0x13a3401f40805a9, 0x92985c1900b3314, 0xd07e01a1726402e, 0xfe0402e4c684f0c, 0xc985e18a09f1a00, 0x8001a17e9402f4, 0x2334204068500cd, 0x805f1900be31a14, 0xb831a1686281b00, 0x34309298609930, 0x3680d0b53200d6, 0xa00e16a6402e4c5, 0x402906804101006, 0x1826]) 23 (i - 365)) else (unpack (packDigits [0xca08302016c94c, 0x17862829468048, 0x7c024488cd0c54a, 0xc508401a0dc01e1, 0x12432a23863a450, 0x4c40570cd4a619a, 0xd4bd3151746292c, 0x8e92c2d8c826118, 0xe8864a508c849a9, 0xa719410a028329, 0xc0282f8c50498cd, 0x80438100a819410, 0xab19a1100342a8c, 0x63425068063a530, 0x4642530c549a17e, 0x40201aa01e33802, 0x2a40063a7f0c50e, 0x10a1a02083]) 23 (i - 410))) else (if Nat.blt i 501 then (unpack (packDigits [0x9881241a6a44341, 0xaa5862a49cc5292, 0xe0c9a9a99053131, 0x5053b49aa7292c4, 0x19e0404fd8989ea, 0x1898690d00d1026, 0xd0d34a01a094035, 0xac04034c6686800, 0xc806f8d30db19a1, 0xd70141c6c4c384, 0x6343692806c810, 0x686c00d0d831a1b, 0xde4a01b833435c0, 0x3283600506e98d0, 0x700cd0d901a1ba, 0xc1941ba63437928, 0x34389280700d00d, 0x1ba3]) 23 (i - 456)) else (unpack (packDigits [0x18d0de1a01b4034, 0xf1ce01139401071, 0xb00826900d4e900, 0xc78ef18e9da3143, 0x9c23353d4652790, 0x8c527c1880f71a0, 0xe631a1f69403e, 0xd69403a86507425, 0x280780ca0ee3201, 0xf44a01e63283c5, 0xc940370668780c7, 0x80700cd0dd1941e, 0xea00e1f26403d92, 0x11398010798c70, 0x86980a4eb00f1d0, 0x418f1e231d3b862, 0x203d866a710ca4f, 0xfc31b1f26]) 23 (i - 501)))) else (if Nat.blt i 638 then (if Nat.blt i 592 then (unpack (packDigits [0xa500e501a1fac38, 0x1ce0403980507f, 0x928081b131011a, 0x1010219a1d00344, 0x20e940414c68748, 0x8c687500d109626, 0xd1084a020c62841, 0xac0124212687580, 0x63a868c510b01b1, 0x915194a2431e43c, 0x46204646828b8cd, 0x808398d51c314a3, 0xc320242c384752, 0x940440650871901, 0x8a250113194222, 0x64a022031c35c02, 0x10460c806c00411, 0x1b20]) 23 (i - 547)) else (unpack (packDigits [0x8c711b32022c940, 0x51b4012418c6889, 0x4463a870c510c01, 0xcd51819522831e4, 0x21062946cc408b0, 0x18708fa4b11e31b, 0xcf00823e94048, 0x46c4c4046386901, 0x6386980d0d00082, 0xec0201a2010408, 0xc94c4346687680d, 0x80870ca0ee01424, 0x2831a21e3403bc0, 0x344ad898949901, 0x89525011019a1e0, 0xa31a2223343c406, 0x344486807901012, 0x12e32025a6]) 23 (i - 592))) else (if Nat.blt i 684 then (unpack (packDigits [0x8cd0f301a260c4c, 0xa1e80344bd28089, 0x6c0389798d11419, 0x8a1151a01ea0403, 0x268c4c4c8c80941, 0x405099a500dc01a, 0xd0f601a1bc01c37, 0xc20404ccc688b0c, 0xc989918d1293141, 0xe001a26ec4c4d8, 0x462838806899a50, 0x806f80713332025, 0x363202323403dc0, 0x3343e00689a3131, 0x7c80a13a4a6234, 0x51941f404046c65, 0x404b4c508e0d010, 0x10619a2789]) 23 (i - 638)) else (unpack (packDigits [0x24d12e31420e340, 0x42103344f98989e, 0x8c03c6a00492f31, 0xc74ff18a1f60343, 0xa3a334424654818, 0xcc529318812319a, 0x53731aa6062a4a, 0x7c9354e92589a19, 0x50a0bd11404a12, 0xfd02023c3283f0, 0x404050c05490190, 0x68e50ca9b202629, 0x83103e434c7386, 0x629850c51059886, 0x92d18ae4a315470, 0xa49651a64d998c9, 0x58a992b34ea5369, 0x2ad7ac54ec]) 23 (i - 684)))))) else (if Nat.blt i 1095 then (if Nat.blt i 912 then (if Nat.blt i 821 then (if Nat.blt i 775 then (unpack (packDigits [0x99614502628801c, 0x28c34c525298a3, 0x20c98a419014602, 0xc558f18a2960285, 0x33c31d648638c80, 0xc66ed38c7da318f, 0xddad3103583416a, 0x60c386bcc82d718, 0x12a60021b161cb, 0x96a008a9e010534, 0x201f5d4026b8004, 0x28bd80d57a015af, 0x7e195afa31f5f06, 0x621600c40bf8cd5, 0x8c518ad82313b02, 0xe00831c92d63525, 0xf544012a800214, 0x2a40]) 23 (i - 730)) else (unpack (packDigits [0x7d5800daac013, 0xaabe314578052ae, 0x9c63eb08c6d6018, 0xa169310ad06205, 0x2aa040550068a98, 0x8068ac807157312, 0x415d1922b604056, 0xca040590068b100, 0x20b18c71663142, 0x94e0042cc31858c, 0xa0345b0054b5807, 0x3cb78cd56e01aad, 0x7301a2e402a5c40, 0x3405d8080ba0cd5, 0xb58041783202ee, 0xe008ada0105b002, 0x105e066abb00496, 0x1720082e20]) 23 (i - 775))) else (if Nat.blt i 866 then (unpack (packDigits [0xd577008ae6010, 0x82c001057c020bc, 0x1c080c280718300, 0x4d16118e31004c6, 0x308628588020c4a, 0x8c50b1004163008, 0x41640082c601061, 0xc01c610020b280, 0x60b380416618e3, 0x18c00831262462c, 0x801c5a4020b4004, 0x38c88c714d01429, 0x9318a29e01c5380, 0x32b65464eca0c55, 0xace24b19b19ab34, 0x100e2a001067525, 0x28560050cb00415, 0x32e3]) 23 (i - 821)) else (unpack (packDigits [0x8071991a6330340, 0xe2b401c564038ac, 0x78038ae00715b00, 0xa16900e2d001c5, 0x33e336644628b50, 0x8c82d08d05a01a0, 0xa16d00e2d801c68, 0xe00285bc050b700, 0xc82d28d01a419b2, 0x17300e2e401c698, 0x34c5d4068ba00a, 0x50d52531a932635, 0x780142ee0285d80, 0x2867c638bd00a1, 0xcd08c75a018e2f6, 0xc00e3546416a063, 0x28690638bf00a17, 0x1a518e2fe0]) 23 (i - 866)))) else (if Nat.blt i 1003 then (if Nat.blt i 957 then (unpack (packDigits [0x80a1aa1a0b5231d, 0xe31c028670638c6, 0xd4628d980799d18, 0xc79bb18eb6e3156, 0xb8462070063ede8, 0x5298e2193549320, 0x71b632036834c71, 0x726406e9298dc0c, 0x298dc0c51b918e3, 0x9be4a63723146f1, 0x664c7058b0df8d0, 0x28a41901b400e38, 0xbc18eb743156d86, 0x34370463edf0c79, 0x8e3990dc331038c, 0xf18e392f45721e8, 0x586cc098a20071b, 0x3966]) 23 (i - 912)) else (unpack (packDigits [0x1901b402039a94c, 0xa296034730c98e6, 0x48638e80c55cf18, 0xc7de318f3bc31d7, 0x3d83417ac656f38, 0xcc82f718aded310, 0xa1f1496be092c7b, 0xa231c534068a600, 0x628a780a14e0143, 0xdd518dba831574c, 0x862076c66aed0c7, 0x50a80071dd310bb, 0x5201a3ac0105440, 0x34c760680eb8cd1, 0xa980a1530143b2, 0x601a2aa02855005, 0x2857c038af00a15, 0x16a01a2c00]) 23 (i - 957))) else (if Nat.blt i 1049 then (unpack (packDigits [0xd01df1953a2314, 0xa3c4641784682f0, 0xb8068b680a16b01, 0xca97001a2de0345, 0x3cc641794680f20, 0x68b980a17101a, 0x31e81a62ea0405d, 0xec0347a9298f499, 0x80bc00d17701a2, 0x17b01a3be31c5e4, 0x31e78463af00c7, 0x80be00a1ea320bd, 0x7f01a3c831c5f40, 0x3417a463af28c71, 0x8ee0c71800143d4, 0x500f3ba31c60406, 0x1d7d462af98c514, 0x1fb18f3f23]) 23 (i - 1003)) else (unpack (packDigits [0x9906003103fc31f, 0x406c4c808c9ae6, 0xe1898fb0c71f44a, 0xc51f718e3ee9407, 0x3ee3147e9898fb0, 0xdeb0fe8d09fc626, 0x14600e40294c7f, 0xf03157d0628e619, 0x63efe0c79fa18eb, 0xe013104083437fc, 0xef45819e8902990, 0x80c780d1fd18e40, 0xf31a039e3286d40, 0x3482989904a531, 0x8c80101f419a36c, 0x51a63a03346dc09, 0x5883cc990618a1f, 0x2137ac424c]) 23 (i - 1049))))) else (if Nat.blt i 1278 then (if Nat.blt i 1186 then (if Nat.blt i 1140 then (unpack (packDigits [0x8ca1b8020322034, 0x641a94c7d8680e8, 0xdc668dc80d20e62, 0x1021162642094c7, 0x420640834c50dd0, 0x4c810718a1f81a0, 0x81d219432403484, 0x36641860c430a98, 0x51173132244a64, 0x2163263a631c64c, 0x83286500690ba53, 0x690d3162194ac3a, 0x1c4a63b632866c0, 0xc3e874c85103132, 0xd10990a1f01a43c, 0x631044633488987, 0x3f870c6b0c98861, 0x44a6]) 23 (i - 1095)) else (unpack (packDigits [0x3d162b7a2454643, 0xa44e31c89803916, 0x74c691499022831, 0x8861731045a6408, 0xc5e63f880c6b0d1, 0x9e8b1abd1234321, 0xd23118e46001c8d, 0x426348ccc811918, 0x98cf0102373204, 0x1f91a63bc3346ec, 0x64d8e4c9906188, 0xb1233162434a6c8, 0xe0194340034921e, 0xc3e8f58991d2531, 0x91f30fa3c01a476, 0x119a3420408fc66, 0x40909eb120b161e, 0x1e219a3440]) 23 (i - 1140))) else (if Nat.blt i 1232 then (unpack (packDigits [0x102457ac488c58, 0xc74640834c40de, 0x1128323993a4132, 0x9020e3103f43409, 0xc9264e908c831e9, 0x4098d18102454a0, 0x31fb1a63c63346f, 0xa694d9392992599, 0x692c3d625662c4, 0x24c4a63ca328694, 0x2c4c93d29926b13, 0x8129190a503214a, 0x5462c3cc3346980, 0x6406f80812abd62, 0x327a50257327498, 0x31a37e03495128, 0x4e934c80fe0d025, 0x2514a04b26]) 23 (i - 1186)) else (unpack (packDigits [0x18d1fd19a4aa941, 0x38005869c09929, 0x6ccb0ff0d61e71a, 0xd926162c4bc9589, 0x3500409964c9323, 0x5eb12e3161e819a, 0x61e919a35204097, 0x54040981eb12fb1, 0xeb1313161ea19a3, 0x25c32638204c98d, 0xe34c9898992fa53, 0x993025325d3263f, 0x4e320cce62098d8, 0x94c9c0c8735190a, 0xb45bd127f6264e6, 0x94a64d064ca31e8, 0x389b52993599326, 0x26c4964dec]) 23 (i - 1232)))) else (if Nat.blt i 1369 then (if Nat.blt i 1323 then (unpack (packDigits [0x25326c3264dc92c, 0x4e4c589c52b137, 0xacc6d2798d66831, 0xe274321ce26379, 0xceec3f9d98733ab, 0x9e8b3ebd127c621, 0xd26c31a4a06349f, 0xf46349e46693c00, 0xc6b3498827b49a4, 0xe7231bcda636944, 0x4c39a0587140190, 0x8944310e8361fd0, 0x5231a514f45a25e, 0x334a100693718d2, 0x943a4d28631a50a, 0xf320502c4c9d529, 0x40a098b13b25626, 0x3580]) 23 (i - 1278)) else (unpack (packDigits [0x98a20f3103d8334, 0x6cb662a900c531c, 0x51eb1473162614a, 0x8a63a314420620a, 0xd1e64e970c55209, 0x4081483d2a624a0, 0x72924a0476628a4, 0x22620a4cc691e0c, 0xc552118a63d3144, 0xa634a0d2a64e974, 0xc628a5c6814b3d2, 0x691f8c72984a047, 0xc202035a034a64c, 0x640800680f68ca1, 0x94e31629b4ac4ce, 0x119a4d063470c06, 0x4c6bc0813498d20, 0x1ef19a2920]) 23 (i - 1323))) else (if Nat.blt i 1415 then (unpack (packDigits [0x18a64b31439a34c, 0x74c264d938c992f, 0x898b150a5629e32, 0x1629f4ac548f58a, 0x398340520081503, 0xcc812f98a64c314, 0x3a9f3214c464193, 0x9a628940c6951a5, 0xc8328990260314c, 0x2a54a754064298c, 0x804c51c0512918d, 0x99010d31cb19438, 0x931038a040a852, 0x629890c51091886, 0x13218ae5631548c, 0x8327d1c6419ccc8, 0x4fa892834da4b2a, 0x2aa9285529]) 23 (i - 1369)) else (unpack (packDigits [0x98a1c6020557251, 0x438e040a3cc8123, 0x8d2813a19025731, 0x5322b49a39004ca, 0x55864c7240993ea, 0x4c513f25322c49a, 0x860a3104063408b, 0x906298b8c510998, 0xc813298ae583154, 0x2ae327d286419fc, 0xe94fa912834e24b, 0x8158c946b092855, 0x953204926288106, 0x640964c51028d02, 0x9030d32a54a0500, 0x71a651294c8d526, 0x4c8d92695919320, 0x2373145149]) 23 (i - 1415))))))) 5 13 6
def m32538623root := rootAt 32538623 9443491 m32538623stock 9 691 m32538623bounds m32538623forest m32538623links
def m32538623node := nodeAt 32538623 9443491 m32538623stock 9 691 m32538623bounds m32538623forest m32538623links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots_0 : treeBlock 0 256 m32538623root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots_256 : treeBlock 256 256 m32538623root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623roots : treeBlock 0 512 m32538623root = true := (@treeBlock_merge 0 256 256 m32538623root m32538623roots_0 m32538623roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_0 : treeBlock 0 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_10 : treeBlock 10 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_21 : treeBlock 21 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_32 : treeBlock 32 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_43 : treeBlock 43 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_53 : treeBlock 53 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_64 : treeBlock 64 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_75 : treeBlock 75 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_86 : treeBlock 86 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_96 : treeBlock 96 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_107 : treeBlock 107 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_118 : treeBlock 118 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_129 : treeBlock 129 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_139 : treeBlock 139 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_150 : treeBlock 150 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_161 : treeBlock 161 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_172 : treeBlock 172 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_182 : treeBlock 182 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_193 : treeBlock 193 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_204 : treeBlock 204 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_215 : treeBlock 215 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_225 : treeBlock 225 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_236 : treeBlock 236 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_247 : treeBlock 247 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_258 : treeBlock 258 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_268 : treeBlock 268 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_279 : treeBlock 279 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_290 : treeBlock 290 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_301 : treeBlock 301 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_312 : treeBlock 312 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_323 : treeBlock 323 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_334 : treeBlock 334 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_345 : treeBlock 345 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_355 : treeBlock 355 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_366 : treeBlock 366 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_377 : treeBlock 377 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_388 : treeBlock 388 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_398 : treeBlock 398 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_409 : treeBlock 409 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_420 : treeBlock 420 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_431 : treeBlock 431 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_441 : treeBlock 441 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_452 : treeBlock 452 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_463 : treeBlock 463 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_474 : treeBlock 474 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_485 : treeBlock 485 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_496 : treeBlock 496 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_507 : treeBlock 507 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_518 : treeBlock 518 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_528 : treeBlock 528 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_539 : treeBlock 539 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_550 : treeBlock 550 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_561 : treeBlock 561 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_571 : treeBlock 571 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_582 : treeBlock 582 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_593 : treeBlock 593 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_604 : treeBlock 604 10 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_614 : treeBlock 614 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_625 : treeBlock 625 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_636 : treeBlock 636 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_647 : treeBlock 647 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_658 : treeBlock 658 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_669 : treeBlock 669 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes_680 : treeBlock 680 11 m32538623node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623nodes : treeBlock 0 691 m32538623node = true := (@treeBlock_merge 0 345 346 m32538623node (@treeBlock_merge 0 172 173 m32538623node (@treeBlock_merge 0 86 86 m32538623node (@treeBlock_merge 0 43 43 m32538623node (@treeBlock_merge 0 21 22 m32538623node (@treeBlock_merge 0 10 11 m32538623node m32538623nodes_0 m32538623nodes_10) (@treeBlock_merge 21 11 11 m32538623node m32538623nodes_21 m32538623nodes_32)) (@treeBlock_merge 43 21 22 m32538623node (@treeBlock_merge 43 10 11 m32538623node m32538623nodes_43 m32538623nodes_53) (@treeBlock_merge 64 11 11 m32538623node m32538623nodes_64 m32538623nodes_75))) (@treeBlock_merge 86 43 43 m32538623node (@treeBlock_merge 86 21 22 m32538623node (@treeBlock_merge 86 10 11 m32538623node m32538623nodes_86 m32538623nodes_96) (@treeBlock_merge 107 11 11 m32538623node m32538623nodes_107 m32538623nodes_118)) (@treeBlock_merge 129 21 22 m32538623node (@treeBlock_merge 129 10 11 m32538623node m32538623nodes_129 m32538623nodes_139) (@treeBlock_merge 150 11 11 m32538623node m32538623nodes_150 m32538623nodes_161)))) (@treeBlock_merge 172 86 87 m32538623node (@treeBlock_merge 172 43 43 m32538623node (@treeBlock_merge 172 21 22 m32538623node (@treeBlock_merge 172 10 11 m32538623node m32538623nodes_172 m32538623nodes_182) (@treeBlock_merge 193 11 11 m32538623node m32538623nodes_193 m32538623nodes_204)) (@treeBlock_merge 215 21 22 m32538623node (@treeBlock_merge 215 10 11 m32538623node m32538623nodes_215 m32538623nodes_225) (@treeBlock_merge 236 11 11 m32538623node m32538623nodes_236 m32538623nodes_247))) (@treeBlock_merge 258 43 44 m32538623node (@treeBlock_merge 258 21 22 m32538623node (@treeBlock_merge 258 10 11 m32538623node m32538623nodes_258 m32538623nodes_268) (@treeBlock_merge 279 11 11 m32538623node m32538623nodes_279 m32538623nodes_290)) (@treeBlock_merge 301 22 22 m32538623node (@treeBlock_merge 301 11 11 m32538623node m32538623nodes_301 m32538623nodes_312) (@treeBlock_merge 323 11 11 m32538623node m32538623nodes_323 m32538623nodes_334))))) (@treeBlock_merge 345 173 173 m32538623node (@treeBlock_merge 345 86 87 m32538623node (@treeBlock_merge 345 43 43 m32538623node (@treeBlock_merge 345 21 22 m32538623node (@treeBlock_merge 345 10 11 m32538623node m32538623nodes_345 m32538623nodes_355) (@treeBlock_merge 366 11 11 m32538623node m32538623nodes_366 m32538623nodes_377)) (@treeBlock_merge 388 21 22 m32538623node (@treeBlock_merge 388 10 11 m32538623node m32538623nodes_388 m32538623nodes_398) (@treeBlock_merge 409 11 11 m32538623node m32538623nodes_409 m32538623nodes_420))) (@treeBlock_merge 431 43 44 m32538623node (@treeBlock_merge 431 21 22 m32538623node (@treeBlock_merge 431 10 11 m32538623node m32538623nodes_431 m32538623nodes_441) (@treeBlock_merge 452 11 11 m32538623node m32538623nodes_452 m32538623nodes_463)) (@treeBlock_merge 474 22 22 m32538623node (@treeBlock_merge 474 11 11 m32538623node m32538623nodes_474 m32538623nodes_485) (@treeBlock_merge 496 11 11 m32538623node m32538623nodes_496 m32538623nodes_507)))) (@treeBlock_merge 518 86 87 m32538623node (@treeBlock_merge 518 43 43 m32538623node (@treeBlock_merge 518 21 22 m32538623node (@treeBlock_merge 518 10 11 m32538623node m32538623nodes_518 m32538623nodes_528) (@treeBlock_merge 539 11 11 m32538623node m32538623nodes_539 m32538623nodes_550)) (@treeBlock_merge 561 21 22 m32538623node (@treeBlock_merge 561 10 11 m32538623node m32538623nodes_561 m32538623nodes_571) (@treeBlock_merge 582 11 11 m32538623node m32538623nodes_582 m32538623nodes_593))) (@treeBlock_merge 604 43 44 m32538623node (@treeBlock_merge 604 21 22 m32538623node (@treeBlock_merge 604 10 11 m32538623node m32538623nodes_604 m32538623nodes_614) (@treeBlock_merge 625 11 11 m32538623node m32538623nodes_625 m32538623nodes_636)) (@treeBlock_merge 647 22 22 m32538623node (@treeBlock_merge 647 11 11 m32538623node m32538623nodes_647 m32538623nodes_658) (@treeBlock_merge 669 11 11 m32538623node m32538623nodes_669 m32538623nodes_680))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m32538623lower : Lower 32538623 m32538623stock 9443491 10 :=
  checkedBound (bounds := m32538623bounds) (count := 691) (fuel := 9) (forest := m32538623forest) (links := m32538623links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m30439328lower) m28339227lower) m24141536lower) m24140823lower) m24311lower) m28340091lower) m30439357lower) m31488990lower) m32767lower) m24141559lower) m32537631lower) m32538592lower) m15744495lower) (by decide +kernel) m32538623roots m32538623nodes
def m14071200stock : List Nat := [416, 13312, 425984, 1082400, 4329600, 8659200, 13631488]
def m14071200fact : Nat × List Nat × Nat × Nat := (14071200, m14071200stock, 8, 9703584)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071200lower : Lower 14071200 m14071200stock 9703584 8 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6580f2aa8000000, 0x921b70000000227]) 5 i.val)) m15744480lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m14070784stock : List Nat := [13312, 425984, 1082368, 4329472, 8658944, 13631488]
def m14070784fact : Nat × List Nat × Nat × Nat := (14070784, m14070784stock, 6, 9703424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14070784lower : Lower 14070784 m14070784stock 9703424 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa001193c0000000, 0x6354000000002d7]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11906048stock : List Nat := [11264, 360448, 1082368, 2164736, 8658944, 11534336]
def m11906048fact : Nat × List Nat × Nat × Nat := (11906048, m11906048stock, 6, 9701376)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906048lower : Lower 11906048 m11906048stock 9701376 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa001093c0000000, 0x5b54000000002b7]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15153152stock : List Nat := [14336, 458752, 2164736, 4329472, 8658944, 14680064]
def m15153152fact : Nat × List Nat × Nat × Nat := (15153152, m15153152stock, 4, 8656896)
def m15153152bounds : BoundsList := [m14694400fact]
def m15153152forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15153152links : LinksFn := fun _ _ => none
def m15153152root := rootAt 15153152 8656896 m15153152stock 3 0 m15153152bounds m15153152forest m15153152links
def m15153152node := nodeAt 15153152 8656896 m15153152stock 3 0 m15153152bounds m15153152forest m15153152links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152roots_0 : treeBlock 0 64 m15153152root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152roots : treeBlock 0 64 m15153152root = true := m15153152roots_0
theorem m15153152nodes : treeBlock 0 0 m15153152node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153152lower : Lower 15153152 m15153152stock 8656896 4 :=
  checkedBound (bounds := m15153152bounds) (count := 0) (fuel := 3) (forest := m15153152forest) (links := m15153152links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14694400lower) (by decide +kernel) m15153152roots m15153152nodes
def m473088stock : List Nat := [14336, 67584, 135168, 270336, 458752]
def m473088fact : Nat × List Nat × Nat × Nat := (473088, m473088stock, 4, 268288)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473088lower : Lower 473088 m473088stock 268288 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x580000000000000, 0x9460000000001ac]) 5 i.val)) m14694400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16235520stock : List Nat := [15360, 491520, 1082368, 2164736, 4329472, 8658944, 15728640]
def m16235520fact : Nat × List Nat × Nat × Nat := (16235520, m16235520stock, 7, 9705472)
def m16235520bounds : BoundsList := [m14070784fact, m11906048fact, m15744000fact, m15153152fact, m473088fact, m7347200fact, m14694400fact]
def m16235520forest : ForestFn := fun i => decodeNode 4 15 (packDigits [0x6506c7883280270, 0x20e19831496202, 0x18e48670]) i
def m16235520links : LinksFn := dagLookupLinks (packDigits [0x9306040728d004, 0x1628d]) (packDigits [0x67306608650027, 0x282e292620131e4, 0x4b1c38101b1c1b]) 7 3 11 4 1 4
def m16235520root := rootAt 16235520 9705472 m16235520stock 6 10 m16235520bounds m16235520forest m16235520links
def m16235520node := nodeAt 16235520 9705472 m16235520stock 6 10 m16235520bounds m16235520forest m16235520links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots_0 : treeBlock 0 128 m16235520root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520roots : treeBlock 0 128 m16235520root = true := m16235520roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520nodes_0 : treeBlock 0 10 m16235520node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520nodes : treeBlock 0 10 m16235520node = true := m16235520nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235520lower : Lower 16235520 m16235520stock 9705472 7 :=
  checkedBound (bounds := m16235520bounds) (count := 10) (fuel := 6) (forest := m16235520forest) (links := m16235520links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14694400lower) m7347200lower) m473088lower) m15153152lower) m15744000lower) m11906048lower) m14070784lower) (by decide +kernel) m16235520roots m16235520nodes
def m16220640stock : List Nat := [480, 491520, 1081376, 2162752, 4325504, 8651008, 15728640]
def m16220640fact : Nat × List Nat × Nat × Nat := (16220640, m16220640stock, 7, 9699488)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220640lower : Lower 16220640 m16220640stock 9699488 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3a2a0a5ae000000, 0x3e320000001805, 0x10]) 5 i.val)) m24141536lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m507360stock : List Nat := [480, 15360, 33824, 67648, 135296, 270592, 491520]
def m507360fact : Nat × List Nat × Nat × Nat := (507360, m507360stock, 7, 268448)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507360lower : Lower 507360 m507360stock 268448 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x38010598007a8a0, 0x93500000000022c]) 5 i.val)) m14694862lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15153600stock : List Nat := [448, 14336, 458752, 2164800, 4329600, 8659200, 14680064]
def m15153600fact : Nat × List Nat × Nat × Nat := (15153600, m15153600stock, 7, 8657024)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15153600lower : Lower 15153600 m15153600stock 8657024 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x920000000000000, 0x65a2702eb0301b7]) 5 i.val)) m16235520lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11906400stock : List Nat := [352, 11264, 360448, 1082400, 2164800, 8659200, 11534336]
def m11906400fact : Nat × List Nat × Nat × Nat := (11906400, m11906400stock, 7, 9701408)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11906400lower : Lower 11906400 m11906400stock 9701408 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa001093c00320a0, 0x5b54000000002b7]) 5 i.val)) m14694862lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m7576800stock : List Nat := [224, 7168, 229376, 1082400, 2164800, 4329600, 7340032]
def m7576800fact : Nat × List Nat × Nat × Nat := (7576800, m7576800stock, 7, 1054880)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7576800lower : Lower 7576800 m7576800stock 1054880 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0xa2a203d98000000, 0x1aab0000003c05, 0x10]) 5 i.val)) m24141536lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16236000stock : List Nat := [480, 15360, 491520, 1082400, 2164800, 4329600, 8659200, 15728640]
def m16236000fact : Nat × List Nat × Nat × Nat := (16236000, m16236000stock, 9, 9705632)
def m16236000bounds : BoundsList := [m15744480fact, m14071200fact, m16235520fact, m16220640fact, m507360fact, m15153600fact, m11906400fact, m7576800fact]
def m16236000forest : ForestFn := fun i => decodeNode 2 14 0x30e294043ac i
def m16236000links : LinksFn := dagLookupLinks 0xd59 0xb0e0ca000eb 3 1 12 2 1 2
def m16236000root := rootAt 16236000 9705632 m16236000stock 8 3 m16236000bounds m16236000forest m16236000links
def m16236000node := nodeAt 16236000 9705632 m16236000stock 8 3 m16236000bounds m16236000forest m16236000links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots_0 : treeBlock 0 256 m16236000root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000roots : treeBlock 0 256 m16236000root = true := m16236000roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000nodes_0 : treeBlock 0 3 m16236000node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000nodes : treeBlock 0 3 m16236000node = true := m16236000nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236000lower : Lower 16236000 m16236000stock 9705632 9 :=
  checkedBound (bounds := m16236000bounds) (count := 3) (fuel := 8) (forest := m16236000forest) (links := m16236000links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m7576800lower) m11906400lower) m15153600lower) m507360lower) m16220640lower) m16235520lower) m14071200lower) m15744480lower) (by decide +kernel) m16236000roots m16236000nodes
def m16235535stock : List Nat := [15, 15360, 491520, 1082369, 2164738, 4329476, 8658952, 15728640]
def m16235535fact : Nat × List Nat × Nat × Nat := (16235535, m16235535stock, 9, 9705475)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16235535lower : Lower 16235535 m16235535stock 9705475 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x628830880421084, 0xbd6d424a11791ab, 0x4]) 5 i.val)) m16236000lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16236015stock : List Nat := [15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640]
def m16236015fact : Nat × List Nat × Nat × Nat := (16236015, m16236015stock, 10, 9705635)
def m16236015bounds : BoundsList := [m16236000fact, m16235535fact]
def m16236015forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m16236015links : LinksFn := fun _ _ => none
def m16236015root := rootAt 16236015 9705635 m16236015stock 9 0 m16236015bounds m16236015forest m16236015links
def m16236015node := nodeAt 16236015 9705635 m16236015stock 9 0 m16236015bounds m16236015forest m16236015links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots_0 : treeBlock 0 256 m16236015root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots_256 : treeBlock 256 256 m16236015root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015roots : treeBlock 0 512 m16236015root = true := (@treeBlock_merge 0 256 256 m16236015root m16236015roots_0 m16236015roots_256)
theorem m16236015nodes : treeBlock 0 0 m16236015node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16236015lower : Lower 16236015 m16236015stock 9705635 10 :=
  checkedBound (bounds := m16236015bounds) (count := 0) (fuel := 9) (forest := m16236015forest) (links := m16236015links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16235535lower) m16236000lower) (by decide +kernel) m16236015roots m16236015nodes
def m33554400stock : List Nat := [992, 31744, 1015808, 1082400, 2164800, 4329600, 8659200, 17318400, 32505856]
def m33554400fact : Nat × List Nat × Nat × Nat := (33554400, m33554400stock, 9, 9705632)
def m33554400bounds : BoundsList := [m16236000fact]
def m33554400forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33554400links : LinksFn := fun _ _ => none
def m33554400root := rootAt 33554400 9705632 m33554400stock 8 0 m33554400bounds m33554400forest m33554400links
def m33554400node := nodeAt 33554400 9705632 m33554400stock 8 0 m33554400bounds m33554400forest m33554400links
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
theorem m33554400lower : Lower 33554400 m33554400stock 9705632 9 :=
  checkedBound (bounds := m33554400bounds) (count := 0) (fuel := 8) (forest := m33554400forest) (links := m33554400links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16236000lower) (by decide +kernel) m33554400roots m33554400nodes
def m33553439stock : List Nat := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856]
def m33553439fact : Nat × List Nat × Nat × Nat := (33553439, m33553439stock, 9, 9705475)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33553439lower : Lower 33553439 m33553439stock 9705475 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x6288308805294a5, 0xbd6d49ca117b9ab, 0x18]) 5 i.val)) m33554400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m16220175stock : List Nat := [15, 491520, 1081345, 2162690, 4325380, 8650760, 15728640]
def m16220175fact : Nat × List Nat × Nat × Nat := (16220175, m16220175stock, 7, 9699331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220175lower : Lower 16220175 m16220175stock 9699331 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x8ec4a56e421084, 0x23e122108420880, 0x11]) 5 i.val)) m24141536lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m492015stock : List Nat := [15, 480, 32801, 65602, 131204, 262408, 491520]
def m492015fact : Nat × List Nat × Nat × Nat := (492015, m492015stock, 7, 262307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m492015lower : Lower 492015 m492015stock 262307 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x10913888481824, 0x9206421084211e5, 0x4]) 5 i.val)) m14694862lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m14057888stock : List Nat := [416, 425984, 1081376, 4325504, 8651008, 13631488]
def m14057888fact : Nat × List Nat × Nat × Nat := (14057888, m14057888stock, 6, 9699488)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057888lower : Lower 14057888 m14057888stock 9699488 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x3c16b828000000, 0x3a0050000000232]) 5 i.val)) m13645216lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m426413stock : List Nat := [13, 416, 32801, 131204, 262408, 425984]
def m426413fact : Nat × List Nat × Nat × Nat := (426413, m426413stock, 6, 262305)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m426413lower : Lower 426413 m426413stock 262305 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x384230082108421, 0x93e210842108505, 0x1]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m14057901stock : List Nat := [13, 416, 425984, 1081377, 4325508, 8651016, 13631488]
def m14057901fact : Nat × List Nat × Nat × Nat := (14057901, m14057901stock, 7, 9699489)
def m14057901bounds : BoundsList := [m14057888fact, m426413fact]
def m14057901forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14057901links : LinksFn := fun _ _ => none
def m14057901root := rootAt 14057901 9699489 m14057901stock 6 0 m14057901bounds m14057901forest m14057901links
def m14057901node := nodeAt 14057901 9699489 m14057901stock 6 0 m14057901bounds m14057901forest m14057901links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057901roots_0 : treeBlock 0 128 m14057901root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057901roots : treeBlock 0 128 m14057901root = true := m14057901roots_0
theorem m14057901nodes : treeBlock 0 0 m14057901node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14057901lower : Lower 14057901 m14057901stock 9699489 7 :=
  checkedBound (bounds := m14057901bounds) (count := 0) (fuel := 6) (forest := m14057901forest) (links := m14057901links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m426413lower) m14057888lower) (by decide +kernel) m14057901roots m14057901nodes
def m11895147stock : List Nat := [11, 352, 360448, 1081377, 2162754, 8651016, 11534336]
def m11895147fact : Nat × List Nat × Nat × Nat := (11895147, m11895147stock, 7, 9699363)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11895147lower : Lower 11895147 m11895147stock 9699363 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x108430880241845, 0xbd45414a0278842, 0x2]) 5 i.val)) m14057901lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m10813450stock : List Nat := [10, 327680, 2162690, 8650760, 10485760]
def m10813450fact : Nat × List Nat × Nat × Nat := (10813450, m10813450stock, 4, 8650754)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m10813450lower : Lower 10813450 m10813450stock 8650754 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x900000000000000, 0xd6000000000077]) 5 i.val)) m14694400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m12976512stock : List Nat := [384, 393216, 4325504, 8651008, 12582912]
def m12976512fact : Nat × List Nat × Nat × Nat := (12976512, m12976512stock, 4, 8650880)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12976512lower : Lower 12976512 m12976512stock 8650880 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x900000000000000, 0x3da200000000117]) 5 i.val)) m14694400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15139278stock : List Nat := [14, 448, 458752, 2162754, 4325508, 8651016, 14680064]
def m15139278fact : Nat × List Nat × Nat × Nat := (15139278, m15139278stock, 6, 8650882)
def m15139278bounds : BoundsList := [m10813450fact, m12976512fact]
def m15139278forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m15139278links : LinksFn := fun _ _ => none
def m15139278root := rootAt 15139278 8650882 m15139278stock 5 0 m15139278bounds m15139278forest m15139278links
def m15139278node := nodeAt 15139278 8650882 m15139278stock 5 0 m15139278bounds m15139278forest m15139278links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139278roots_0 : treeBlock 0 128 m15139278root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139278roots : treeBlock 0 128 m15139278root = true := m15139278roots_0
theorem m15139278nodes : treeBlock 0 0 m15139278node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15139278lower : Lower 15139278 m15139278stock 8650882 6 :=
  checkedBound (bounds := m15139278bounds) (count := 0) (fuel := 5) (forest := m15139278forest) (links := m15139278links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12976512lower) m10813450lower) (by decide +kernel) m15139278roots m15139278nodes
def m229607stock : List Nat := [7, 224, 32801, 65602, 131204, 229376]
def m229607fact : Nat × List Nat × Nat × Nat := (229607, m229607stock, 5, 163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m229607lower : Lower 229607 m229607stock 163 5 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x199e300ca318c63, 0x1886718c631c061, 0x11]) 5 i.val)) m22042272lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m7569639stock : List Nat := [7, 224, 229376, 1081377, 2162754, 4325508, 7340032]
def m7569639fact : Nat × List Nat × Nat × Nat := (7569639, m7569639stock, 6, 1048739)
def m7569639bounds : BoundsList := [m229607fact]
def m7569639forest : ForestFn := fun i => decodeNode 1 12 0xc69c5106e i
def m7569639links : LinksFn := dagLookupLinks 0xcc61 0x163438a0037 4 2 11 2 1 3
def m7569639root := rootAt 7569639 1048739 m7569639stock 5 3 m7569639bounds m7569639forest m7569639links
def m7569639node := nodeAt 7569639 1048739 m7569639stock 5 3 m7569639bounds m7569639forest m7569639links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569639roots_0 : treeBlock 0 128 m7569639root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569639roots : treeBlock 0 128 m7569639root = true := m7569639roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569639nodes_0 : treeBlock 0 3 m7569639node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569639nodes : treeBlock 0 3 m7569639node = true := m7569639nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m7569639lower : Lower 7569639 m7569639stock 1048739 6 :=
  checkedBound (bounds := m7569639bounds) (count := 3) (fuel := 5) (forest := m7569639forest) (links := m7569639links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m229607lower) (by decide +kernel) m7569639roots m7569639nodes
def m360811stock : List Nat := [11, 352, 32801, 65602, 262408, 360448]
def m360811fact : Nat × List Nat × Nat × Nat := (360811, m360811stock, 6, 262179)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m360811lower : Lower 360811 m360811stock 262179 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x88482984210842, 0x93e021084210860, 0x2]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m295209stock : List Nat := [9, 288, 32801, 262408, 294912]
def m295209fact : Nat × List Nat × Nat × Nat := (295209, m295209stock, 4, 262177)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m295209lower : Lower 295209 m295209stock 262177 4 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x4210842108421, 0x9206108421085e5, 0x1]) 5 i.val)) m14694400lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m9732393stock : List Nat := [9, 288, 294912, 1081377, 8651016, 9437184]
def m9732393fact : Nat × List Nat × Nat × Nat := (9732393, m9732393stock, 5, 9699361)
def m9732393bounds : BoundsList := [m295209fact]
def m9732393forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m9732393links : LinksFn := fun _ _ => none
def m9732393root := rootAt 9732393 9699361 m9732393stock 4 0 m9732393bounds m9732393forest m9732393links
def m9732393node := nodeAt 9732393 9699361 m9732393stock 4 0 m9732393bounds m9732393forest m9732393links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9732393roots_0 : treeBlock 0 64 m9732393root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9732393roots : treeBlock 0 64 m9732393root = true := m9732393roots_0
theorem m9732393nodes : treeBlock 0 0 m9732393node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m9732393lower : Lower 9732393 m9732393stock 9699361 5 :=
  checkedBound (bounds := m9732393bounds) (count := 0) (fuel := 4) (forest := m9732393forest) (links := m9732393links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m295209lower) (by decide +kernel) m9732393roots m9732393nodes
def m16220655stock : List Nat := [15, 480, 491520, 1081377, 2162754, 4325508, 8651016, 15728640]
def m16220655fact : Nat × List Nat × Nat × Nat := (16220655, m16220655stock, 9, 9699491)
def m16220655bounds : BoundsList := [m16220640fact, m16220175fact, m492015fact, m14057901fact, m11895147fact, m15139278fact, m7569639fact, m360811fact, m426413fact, m9732393fact]
def m16220655forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 406 then (if Nat.blt i 203 then (if Nat.blt i 101 then (if Nat.blt i 50 then (if Nat.blt i 25 then (unpack (packDigits [0x803c0080fc00, 0x280a80101a00401, 0x8e00e3340180380, 0x280680298a0061, 0x98d00c31a00a634, 0x901e04000528002, 0x3cc500880780f00, 0x78130040260280, 0x2631404c054098, 0x24b013310]) 23 i) else (unpack (packDigits [0x3c66c078c500f, 0xb0e00f31481e62, 0x2004032a00463c0, 0x52681018a0213, 0xca82418a048334, 0x6048635090c4012, 0x52580098800149, 0x504014a00589350, 0x6001e0bc0be002, 0xa030008]) 23 (i - 25))) else (if Nat.blt i 75 then (unpack (packDigits [0x80d00381980a82f, 0x798d03319a06602, 0x8e0723340e063c1, 0xf06501798a0381, 0xc503c01407a01e, 0xf0803141006501e, 0xc542018804018, 0xcd83c19487892c1, 0x78334120c401e0, 0x30e03c49b]) 23 (i - 50)) else (unpack (packDigits [0xbc668260ca82f, 0x798d04f31485e62, 0x100a232a144c681, 0x144c6a2898a8513, 0xa4d8514960a2636, 0x105e6350bd87028, 0x7526a17a4b02f32, 0x5082f4a085e9401, 0x5ec420bd268302, 0x3c3201bc007a2]) 23 (i - 75)))) else (if Nat.blt i 152 then (if Nat.blt i 126 then (unpack (packDigits [0xc19c66832804065, 0x500a0643140ca31, 0x140d801e1a80243, 0x1bc650350c506a0, 0x98806f18f0de314, 0x48d492c1bcc5437, 0xdcc40350cd86a19, 0xe06a49b0d43341, 0xf801c1ec054323, 0xcd07b014]) 23 (i - 101)) else (unpack (packDigits [0x4200654320c7864, 0x218806431a10033, 0x1a0c8634210c523, 0x218c404300a8863, 0x18d88631a90c62a, 0xc10c93621925843, 0x90c843218d46461, 0x5009249a8c892c1, 0x12a942191282322, 0x1e883231086449a]) 23 (i - 126))) else (if Nat.blt i 177 then (unpack (packDigits [0x26803c4c81dc00, 0xe8c789919a13401, 0x141326202646504, 0x280c40500c78a03, 0x24d8a031b140629, 0xa14e62926587050, 0xa40545498d09931, 0x4b0a931b15262a2, 0x932c382a526c54a, 0x19089931a]) 23 (i - 152)) else (unpack (packDigits [0x226526859250899, 0xb01fc007a2132c4, 0x1a1700282dc0505, 0x2d86805b8cd0b70, 0xd0bd00e178040, 0x1780342fc0505e, 0x8650610ca0b61a, 0xd00c519a16c3403, 0x18e62831cc485b0, 0xc805b18d0b631a]) 23 (i - 177))))) else (if Nat.blt i 304 then (if Nat.blt i 253 then (if Nat.blt i 228 then (unpack (packDigits [0x4334176001930b6, 0x78020cf00e19c03, 0x1019e32933c6286, 0x3386286718a4cf3, 0xa4d4ce49619c31d, 0x49b231436465066, 0x34c6a6c9880d919, 0x8d0df31499a6203, 0x1c40bd000c6a669, 0x100e3009]) 23 (i - 203)) else (unpack (packDigits [0x839803c711900e3, 0x48c50e21a01cc32, 0x101c43413886687, 0x388c687698a4e23, 0xd8f03201c4635, 0xf00064138987078, 0xd40807a8048f405, 0xcd0f800f1e86403, 0x1f63143d06807c0, 0xd04f419a]) 23 (i - 228))) else (if Nat.blt i 278 then (unpack (packDigits [0x43fcc527a1880f4, 0x11900f431a9e863, 0x209e8c3840806c8, 0x41c0808302fc003, 0x25310619a20c028, 0x21862042c1b600, 0x2cc688718a50b32, 0x8d90b4a02206354, 0x22493444cc50891, 0x250112320]) 23 (i - 253)) else (unpack (packDigits [0x42d8808ba4d90b, 0x5b0e10b49623294, 0x923a0dd0018828, 0x4752808f01011e0, 0x80d12201424201e, 0x24263449065090, 0xa00688ea501211a, 0x45281942520084, 0x2506344ac038958, 0x249700212e00e]) 23 (i - 278)))) else (if Nat.blt i 355 then (if Nat.blt i 329 then (unpack (packDigits [0x94b86289700a52e, 0xa80752831025c32, 0x1aa506344d40689, 0x4a06689c8c51280, 0xcd52831a27631d, 0x62506204f8c6894, 0x4038a080d91d49, 0x8d14418a23a6405, 0x28c32851863a8e9, 0xca11d4a0]) 23 (i - 304)) else (unpack (packDigits [0x952463ca48c5149, 0x48ca94919a29832, 0x1aa9262052466aa, 0x54c6528ea4b1493, 0x8d051d4a02a6340, 0x4a3a64055cc408e, 0x64c68ad18d15931, 0x9015d31aa3a9405, 0x2c0636475280ae9, 0xc828e990160314]) 23 (i - 329))) else (if Nat.blt i 380 then (unpack (packDigits [0xc5952808ea4d91d, 0x403780061c23a92, 0x82d40285a4024b, 0x5a0638b48101690, 0x756e0042dc01c, 0xa2dc0355b8068b8, 0xb8c54b70cd56e18, 0xd017700f2d092c5, 0x2d06285e406cb40, 0xc756818a]) 23 (i - 355)) else (unpack (packDigits [0x5f8652b40ca17c, 0x41881681a0ad034, 0x1aad0634608c52b, 0x618c6cb41901843, 0x24d968320ad0628, 0x3160df001870b4, 0x30650c60c718c02, 0xca1901943169406, 0x31663462cc50c58, 0xc40ca83ac00626]) 23 (i - 380)))))) else (if Nat.blt i 609 then (if Nat.blt i 507 then (if Nat.blt i 456 then (if Nat.blt i 431 then (unpack (packDigits [0x4660c52ca990196, 0xaa5019a31ab2a63, 0x9a33a628670c6cc, 0x655280ce19019c4, 0xa50195620342936, 0xb2ac38655258d1, 0xa0024d383b40062, 0x101a80083520286, 0x35a01c69c638d40, 0x75ad004]) 23 (i - 406)) else (unpack (packDigits [0x46b406ad680d1af, 0x698a9ad19ab5a31, 0xa036c01e69d258d, 0x69cc50dc00d9a71, 0x8ca1bb18eb4e314, 0xb4e3406f4652d3, 0x4c52d39881a71a, 0x901c331ab4e6347, 0xb4e628714c6cd39, 0x24d9a7320]) 23 (i - 431))) else (if Nat.blt i 481 then (unpack (packDigits [0x27281dc0030e1a7, 0x52501cb02039601, 0x1a39e02873803ce, 0x738c68e88ca1ce0, 0x80d1ca4a039c340, 0x8baa328758010ea, 0x54c68ec0071d800, 0x49db0043b601c7, 0xbb631476c052ed8, 0x1881db194]) 23 (i - 456)) else (unpack (packDigits [0x4788068f10075d5, 0x30c51d501abaa63, 0x1a3d031d754668f, 0x7acc68ea8cd5d53, 0xd9ca4963aa620, 0xa3946407b8038f7, 0xcc63ae518d1f118, 0xca1ca4a03e63287, 0xbec31e7d8628fb0, 0x654fb0cd1f9194]) 23 (i - 481)))) else (if Nat.blt i 558 then (if Nat.blt i 532 then (unpack (packDigits [0x57d8c40fb0cd5f6, 0xca5ca4963ec63, 0xa0b949408006810, 0x728c81021881ca1, 0x18d20731a40c629, 0x41463572928103, 0x34c6ce525020a32, 0x905ca32041a6288, 0x42494072926ce51, 0x30e1ca496]) 23 (i - 507)) else (unpack (packDigits [0x88580510a83bc00, 0xc0c72181a042a32, 0x1442a9408606510, 0x18990a98d2153, 0x98a22031b43e0f3, 0x43ec3887d26d0f, 0x18830fb0e22462, 0xa22800944e0f50, 0x45603689c081140, 0xc51158c722c008]) 23 (i - 532))) else (if Nat.blt i 583 then (unpack (packDigits [0x48c0639138c5227, 0x80cd23218ec6031, 0x9646062a8c066b1, 0x8dc6511b8c76274, 0x8d023a194c4e340, 0x447a63689c68313, 0x187113a4da2731, 0x72420094820f60, 0x48a036904081210, 0x724600e]) 23 (i - 558)) else (unpack (packDigits [0xd904629208ca245, 0x8d024a19449431, 0x9a49c31e9346512, 0x934c41268caa4d1, 0xca64149649a635, 0xb4823419046812a, 0x526d2098a25731, 0xa25b07b800c389, 0x4ba02a9740512e0, 0x126b2e80aa5f49a]) 23 (i - 583))))) else (if Nat.blt i 711 then (if Nat.blt i 660 then (if Nat.blt i 634 then (unpack (packDigits [0x97066d2e0ca25c, 0xdb1065c19b4c8c4, 0x9a4b603499c0852, 0x9a466d348c72691, 0xb1066919b4d8c40, 0xa4b662896c6852d, 0x6d89939190a5b31, 0xd365b3214e8f4c9, 0x4f00349dc1f6003, 0x24d27900e]) 23 (i - 609)) else (unpack (packDigits [0x9f06513bb10278, 0xbb132774a64eec4, 0xe5020fd001e993, 0xa10081409902820, 0xd028401a50a01c, 0x512328a04c8142, 0x1299409932811a, 0x5028e00e51a0fe0, 0x522028a4008146a, 0x1281480d029001a]) 23 (i - 634))) else (if Nat.blt i 685 then (unpack (packDigits [0xca346814a8cd28d, 0xc83fc0062651a64, 0x1a532340a680514, 0xa740694e80d29c0, 0xbd329c1a0538c40, 0x9546028a880814c, 0x88651528c7aa200, 0xc72a8026532629a, 0xd52328aa863b548, 0xc76a8194]) 23 (i - 660)) else (unpack (packDigits [0xeaa0669568ca2ad, 0x90cd2b019456031, 0x14560640ac86395, 0xadc651542532b03, 0x8c72b931956e329, 0xa578329aa06815c, 0xa12995f0cd6a819, 0x8d6a831a580629a, 0x53294caa1299611, 0x21630102c5027]) 23 (i - 685)))) else (if Nat.blt i 762 then (if Nat.blt i 736 then (unpack (packDigits [0x8b18c81640072c6, 0x31932c61a059402, 0x9458a31cb152996, 0xb4466962a532cf1, 0xb162c54ac58a64c, 0xa532340b546514c, 0x5c6696c0c7ad719, 0xd02db1a0532635b, 0x5bc34ca65e996d8, 0xc76df18e]) 23 (i - 711)) else (unpack (packDigits [0xdb786536f8ca2e0, 0xf0cd2e31945c631, 0x945ce328b9863d6, 0xb98669732502e71, 0x8ca6de6265cc634, 0xa5bcc4cbb466976, 0xc9265780c76f019, 0xcd6de1a05e431cb, 0x5ec634bd8c536f0, 0x18996f18d6de626]) 23 (i - 736))) else (if Nat.blt i 787 then (unpack (packDigits [0x8bec6397d8d3a99, 0xf8cd2fb4a65fa32, 0x2c5f6958becc997, 0xc10c538198a2996, 0x98a69931ae06634, 0x5532640c1cc6983, 0x2cc698598d30a31, 0x8a30e320614c4cc, 0x622934c29299871, 0x25030a626]) 23 (i - 762)) else (unpack (packDigits [0x8c298b185253313, 0xb98d71731a532f5, 0x1ad32c4cc5cc998, 0xa65eb18d99031b3, 0x19331e314e3c640, 0xc644641a652998f, 0x9526b4c99329962, 0x506997ac64a940c, 0x532958a658b1942, 0x24b14cbd629962c]) 23 (i - 787))))))) i; (w &&& 1023, w >>> 10)
def m16220655links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 407 then (if Nat.blt i 203 then (if Nat.blt i 101 then (if Nat.blt i 50 then (if Nat.blt i 25 then (unpack (packDigits [0x4a00462032a0019, 0x61052204a404a00, 0x105a20581058005, 0x6630641060205e, 0x82107e207e006c9, 0x400940094008480, 0x940094009]) 16 i) else (unpack (packDigits [0x981096109410940, 0x440a0209e109a20, 0x90b230b010ac20a, 0xce10cc10ca10b8, 0xda20d620d410d02, 0x300ea40e620de40, 0x116011220f]) 16 (i - 25))) else (if Nat.blt i 75 then (unpack (packDigits [0x1e011c111631160, 0x611203120011e11, 0x112aa1281128012, 0x14061400140013e, 0x4c014c014c014c0, 0x214e114c114c01, 0x1541154015]) 16 (i - 50)) else (unpack (packDigits [0x5e115c115821561, 0xc1166b164116021, 0x180017e117e017, 0x184118211801180, 0x922190118c21863, 0xe019a2196219601, 0x1a901a4219e319]) 16 (i - 75)))) else (if Nat.blt i 152 then (if Nat.blt i 126 then (unpack (packDigits [0xd001ce11ce01c83, 0x611e601d2a1d011, 0x1e861e801e801e, 0x1f401f401f401f4, 0xf821f611f411f40, 0x21fe11fc11fc01, 0x2060204120]) 16 (i - 101)) else (unpack (packDigits [0x12120c320822061, 0xa12162214121402, 0x12340232121cb21, 0x236123602360234, 0x42223c323a12381, 0xc224c0248224612, 0x25432540250224]) 16 (i - 126))) else (if Nat.blt i 177 then (unpack (packDigits [0x780274225eb25a2, 0xc027c0278227802, 0x2880288027c627, 0x288028802880288, 0x98028c628c02882, 0x802980298029802, 0x2982298029]) 16 (i - 152)) else (unpack (packDigits [0xa632a602a0329c2, 0x612c032b082ac22, 0x32c812c802c802c, 0x2d212d202d012ca, 0xde02d832d422d40, 0xa22e622e032de12, 0x2ee12ee02ee02e]) 16 (i - 177))))) else (if Nat.blt i 305 then (if Nat.blt i 254 then (if Nat.blt i 228 then (unpack (packDigits [0x452fa52f242f01, 0x803180318030e53, 0x31813180318031, 0x31e531c131a131a, 0x2c132a132a03281, 0x623360332232e23, 0x34c233a933]) 16 (i - 203)) else (unpack (packDigits [0x540350235003500, 0x613560354135403, 0x135c03582358035, 0x3660366035e435c, 0x7e037a236893661, 0x20382037e237e03, 0x38413840382138]) 16 (i - 228))) else (if Nat.blt i 279 then (unpack (packDigits [0x882388038613860, 0x413940394038c43, 0x139e039c1396339, 0x3b013a083a0039e, 0xb423b403b213b20, 0x3be13b833b803, 0x3c213c013c]) 16 (i - 254)) else (unpack (packDigits [0xd403ca53c813c42, 0xc23db13d623d413, 0x14004400040003f, 0x40c040a140a0408, 0x261412a410140c2, 0xc042c0428242804, 0x4380438042c642]) 16 (i - 279)))) else (if Nat.blt i 356 then (if Nat.blt i 330 then (unpack (packDigits [0x380438043804380, 0xe243e043e043834, 0x44614460442243, 0x458044c64482448, 0x600460045c24582, 0xc14663464146024, 0x470b46e146]) 16 (i - 305)) else (unpack (packDigits [0x8c048a148814861, 0x41492148c348c04, 0x149e14964496049, 0x4b014aa34a244a0, 0xbc34bc04ba14b24, 0x34ce14ca24c244, 0x4d654d604d604d]) 16 (i - 330))) else (if Nat.blt i 381 then (unpack (packDigits [0xfa24fa04e2c4e01, 0x40522151c34fef4, 0x52685241524052, 0x53a153a05362536, 0x3c053c053c053c0, 0x53e153e053c15, 0x5422540154]) 16 (i - 356)) else (unpack (packDigits [0x523550154845461, 0xa255a0558155805, 0x2560055e155e055, 0x56c556a15643560, 0x7c057c057c05763, 0x257e157e057c15, 0x59615868584158]) 16 (i - 381)))))) else (if Nat.blt i 610 then (if Nat.blt i 508 then (if Nat.blt i 457 then (if Nat.blt i 432 then (unpack (packDigits [0x9a259a059815980, 0x605a4159e359e05, 0x15aa25a815a615a, 0x5ba15ba05b055ae, 0xe415de35c0f5bc2, 0x885e615e605e605, 0x5f825f805e]) 16 (i - 407)) else (unpack (packDigits [0xfe05fe05fc15fc0, 0x5fe15fe05fe05, 0x260216020600160, 0x612160a46081604, 0x1c061a161a06143, 0x206201620061c26, 0x6263622262]) 16 (i - 432))) else (if Nat.blt i 482 then (unpack (packDigits [0x540650262f162c1, 0xe065c1654465406, 0x16602660065e165, 0x67c067a1666a664, 0x8066800680067c2, 0xc068c068c068c06, 0x68c068c068]) 16 (i - 457)) else (unpack (packDigits [0x9226920692068c3, 0xc069a169a069626, 0x26ac06a0669c269, 0x6b406b406b026ac, 0xc016ba36b816b42, 0xc16da16c4b6c216, 0x6e006e006de16d]) 16 (i - 482)))) else (if Nat.blt i 559 then (if Nat.blt i 533 then (unpack (packDigits [0xea06e816e616e03, 0x646f416f216ea46, 0x1706470416fe36f, 0x71647103710070e, 0x2a07243722171e2, 0x6c734172a572a07, 0x74e274e073]) 16 (i - 508)) else (unpack (packDigits [0x5e375e075c17525, 0x417640764076407, 0x176c576a1766276, 0x77a077817780776, 0x7ca77c077c077a1, 0x427940794079027, 0x79a179a0798179]) 16 (i - 533))) else (if Nat.blt i 584 then (unpack (packDigits [0xa817a8079c679c0, 0xe07ac17aa17aa07, 0x37b207b207ae27a, 0x7be17b837b807b2, 0xc8a7c617c037c00, 0x27e007e007dc27, 0x7e607e417e]) 16 (i - 559)) else (unpack (packDigits [0xee07e837e807e61, 0xc07fa17ee67ee07, 0x7fe17fe07fc17f, 0x804380408002800, 0x1218101810080a3, 0x608303826581498, 0x83808380836183]) 16 (i - 584))))) else (if Nat.blt i 712 then (if Nat.blt i 661 then (if Nat.blt i 635 then (unpack (packDigits [0x3e183a283818380, 0x458440842184018, 0x1850284e184e084, 0x85a185818561854, 0x643864085e385c1, 0xe2874586e386a28, 0x8840882187]) 16 (i - 610)) else (unpack (packDigits [0x8c088a188628841, 0xa1890588c288c08, 0x8a2189c389c089, 0x8a628a608a418a4, 0xb458b028ac28aa1, 0x618c038c008be18, 0x8ca08c818c808c]) 16 (i - 635))) else (if Nat.blt i 686 then (unpack (packDigits [0xd428d028ce18ca2, 0xa390a090818d988, 0x191409140910290, 0x91e191839161914, 0x241924092029200, 0xe093c1938292699, 0x940293e193]) 16 (i - 661)) else (unpack (packDigits [0x4c0944494409440, 0x19500950094c29, 0x295a19543952195, 0x96029600960095c, 0x6a396a096439640, 0xc397a1972497019, 0x998098e5982697]) 16 (i - 686)))) else (if Nat.blt i 763 then (if Nat.blt i 737 then (unpack (packDigits [0x9c099a199a09981, 0x229a0199e199c19, 0x29ac19a829a619a, 0x9b809b619b229ae, 0xc219c209be29b83, 0xe99cc19ca19c439, 0x9e419e029c]) 16 (i - 712)) else (unpack (packDigits [0xec09e829e619e60, 0x809f429ec49ec09, 0x19f819f809f809f, 0xa020a0209fc39fa, 0xe0a0a2a081a023, 0xa1a124a0e2a0e0a, 0xa243a1e3a1c1a1]) 16 (i - 737))) else (if Nat.blt i 788 then (unpack (packDigits [0x3c1a382a361a2a6, 0x82a442a421a3e2a, 0x3a5e2a583a4c6a4, 0xa742a702a684a62, 0x981a961a8c5a78a, 0x83aa61aa41a9a5a, 0xaae3aae0aa]) 16 (i - 763)) else (unpack (packDigits [0xc07aba3ab43ab40, 0x85ad23ad20ace2a, 0x2ae87ae61ae22ad, 0xb005afa3afa0af6, 0x244b148b0c4b0a1, 0x82b423b328b2c3b, 0xb682b5a7b4c7b4]) 16 (i - 788))))))) (fun i : Nat => if Nat.blt i 731 then (if Nat.blt i 365 then (if Nat.blt i 182 then (if Nat.blt i 91 then (if Nat.blt i 45 then (unpack (packDigits [0x81bc2e02f80003f, 0xd96a07f2600ee31, 0xcc17c7082f4cc05, 0x3750a06da0a0bf3, 0xb140df59c1bc8e0, 0x41dcd303b594075, 0xd61e079c280ef72, 0xb40f79001ed1303, 0x1fd4003f67607dc, 0x80100f5300ffa30, 0xc31e0380800200a, 0x40118cd01f19503, 0x2b49a85492c0a4c, 0x3400802016a504, 0x80480d00500e006, 0x619a01a94002cc6, 0x2801c6380418a00, 0xe3]) 23 i) else (unpack (packDigits [0x8c700a31a010328, 0xe01863402005003, 0x280500300700700, 0x780f0090186280, 0x32314048050080, 0xc520d98801a19b, 0xd01d61c01a63507, 0xe328044c50030c, 0x540a0078130040, 0x41118e82c314054, 0x92c05cc40050ca, 0x380a80701300e03, 0xc31a0220280580, 0x400080200c00a0, 0x801000500e01e, 0x601a044934080c8, 0x1c01c0501098a00, 0x1101a0100]) 23 (i - 45))) else (if Nat.blt i 136 then (unpack (packDigits [0x807803009042634, 0x504831404806804, 0x88c521318802519, 0xa02849604e6350, 0x2c028050068098, 0xc0501098a00a01a, 0xd02419403203405, 0x160280986500d80, 0x280110cd01c0200, 0x211940180340b1, 0xe33408065006810, 0x541780782c49a04, 0x3b19406e31e0c80, 0x629134c40258ca8, 0x42c98d45031a09c, 0xc49a8b692c168c8, 0x4217d2842f25045, 0xc2c]) 23 (i - 91)) else (unpack (packDigits [0x80a0300080c4f44, 0xa06a3340cc03818, 0xd00201a00a03631, 0x8a03819a0600100, 0x723280e46381d1, 0x86281e007831009, 0xa43f19407431d0f, 0x8e62011866c228c, 0x502530e04949b0, 0x84018a07a0120f4, 0x662a108c40208c7, 0x681c8c704449608, 0x4819a08031c10cc, 0x1c110650218cd0, 0x81a00404c19a066, 0xf31a0743280f863, 0x1c0d403c1c8c704, 0x4c18f07e3]) 23 (i - 136)))) else (if Nat.blt i 273 then (if Nat.blt i 227 then (unpack (packDigits [0x98a8523100a232a, 0x60aa636150c6a29, 0x618702ba4d85649, 0xc70411940823281, 0x8831c10c638210, 0xcc50228ca03818e, 0xa0574a008c31c13, 0xba9400d80502918, 0xc502ea4d05431a0, 0x491940c0934154, 0x43281812682b990, 0x503200785831a09, 0x7e18f0f402a1a40, 0x629208c403f8ca8, 0x44718d48531a106, 0x149a92092c23cc8, 0x4225128449a5049, 0x12cc]) 23 (i - 182)) else (unpack (packDigits [0xcd06500812ef44, 0x40ce31c1a0c5033, 0xac03c3500486719, 0xca06818e8da3141, 0xea3361d0652370, 0x58703c24d876310, 0x506c0090d80281e, 0xe26201c063c378c, 0x63839a4b0723150, 0x6f18e0e463419c, 0x63281c86683b8cd, 0x503e8cd07b00e0e, 0x650080f80101f00, 0x3341ec0383500a0, 0x83e00408131a100, 0x431a0d00281b403, 0x1e1b80383380708, 0x860150fa0]) 23 (i - 227))) else (if Nat.blt i 319 then (unpack (packDigits [0x18a88731010031e, 0x6114636224c6a44, 0x358704624d88b49, 0x70700140e03282, 0xe601c1c8038388, 0xc503a00a06600e, 0xa08c4a00ea01c21, 0x249402046504398, 0xc504924d08931a1, 0x7801412a934228, 0x202825526846190, 0x3c4c80788d31a0f, 0x9f31413c6202706, 0x6352a0c685318a4, 0x458a508b032115e, 0xa008168f442cd88, 0x282680204d8cd09, 0xa018f13a3]) 23 (i - 273)) else (unpack (packDigits [0x98d8a2314942620, 0xe14ac3829126c51, 0xa40545398d09d18, 0x4b0ab31b15462a2, 0x15cc382b526c562, 0xcc805398a09b00e, 0xab31415a94028, 0x486282c92685199, 0xc505924d0ad3201, 0xb601415c634294, 0x83343046505d810, 0x806498d0c631218, 0xb701419664c328c, 0x342e86805c8cd0, 0x5e0070b800e170, 0xd01a1803402f805, 0x1c2f40205f80d0b, 0xbc01a17e0]) 23 (i - 319))))) else (if Nat.blt i 548 then (if Nat.blt i 456 then (if Nat.blt i 410 then (unpack (packDigits [0x80a0c31a0184328, 0x17c0342dc0385e, 0xfc0505c0040c51a, 0xc70c831a18e6282, 0x17401c2e4038610, 0x4650618c70c001a, 0x80d819419a03431, 0xc0635378c526e98, 0x63a6a0c50ce00e1, 0xd749a9ac92c354, 0x232934062867802, 0x206998a4d23101a, 0xd300e1a401c33c0, 0x3293646286700a0, 0x86e18d4db3101b4, 0x10141a001c33c03, 0x343646386a00a0d, 0x1aa0]) 23 (i - 365)) else (unpack (packDigits [0x98a0da1941be634, 0xa1ca01e3880246f, 0xacc40750d04e818, 0x900ee31a9d86293, 0x1c60403c8c82779, 0xc680730ca0e4320, 0x70e30081d233439, 0xda6283b4c687300, 0x6287800d8e40091, 0x8e700e1e2c383a4, 0x43143dc03c7a004, 0x527e9880fc1a09f, 0x13202006353f8c, 0x6403d4080821905, 0x87c8d00f819a1ec, 0xf31a1ea0103ec66, 0x123fcc507c0070f, 0x10201b1ec0]) 23 (i - 410))) else (if Nat.blt i 502 then (unpack (packDigits [0x80710361c1f6314, 0x62103344180807c, 0x1c0688380a1094a, 0x8d50d314a166204, 0x22c936444c6c879, 0xd8828d30e1184a0, 0xa10e31a21864046, 0x246284412808718, 0x2688aa501143202, 0x11331a22663444d, 0x662845d8808918a, 0x548818a50c31022, 0x1749aa3292c450c, 0x940454c688ca501, 0x89000791d00922e, 0x318a28003649c06, 0x29520650a28c754, 0x1551a0aa43]) 23 (i - 456)) else (unpack (packDigits [0x18d558314aac620, 0xb2c464157cc6cae, 0x99870b225016349, 0xa11f4a023c0405, 0x24a34048c650908, 0xc689100d1264a0, 0xd12431a24401c49, 0x540114a0010920c, 0x6a9a00752d00e2, 0x53a18ea703144dc, 0xe92c4f4c689e0cd, 0x689580712919427, 0x2f00925c0084b0c, 0x3294c46289800a5, 0x895804133310264, 0x500e26c6344d406, 0x344b80209b18d13, 0x13b31a2723]) 23 (i - 502)))) else (if Nat.blt i 639 then (if Nat.blt i 593 then (unpack (packDigits [0x80213b31a26001c, 0xa26c0294b002294, 0xf8c409d8ca53918, 0x713e31a26601c4, 0x250028508c80a08, 0x80689480714431a, 0xa1474a028c3284a, 0x420124b00509580, 0x628a080a92d0142, 0x94b194a9431e524, 0xe62053866aa68ca, 0x38a8a4b15031aa9, 0x4c19a25e0284b80, 0x3284c0050910041, 0x89900a13100e298, 0x31a028c31c4d006, 0x284d4050aa25015, 0x26c0]) 23 (i - 548)) else (unpack (packDigits [0x8ca13701a23c010, 0xe270028551280a9, 0xe4038ab99014918, 0x8d13a01a24601c4, 0x2b463456d280ac9, 0x8c509d80a12400e, 0x15931429632856, 0x9831c579280ae99, 0x638ad18d15a31a2, 0x1613202c0628534, 0xc3284f006892807, 0x50ada5015d31a29, 0x2600f23e012580c, 0x3145080549e80a1, 0xaa0cd54718ea88, 0x13152bc62955cc4, 0x28595258ad98d56, 0x1654a02a23]) 23 (i - 593))) else (if Nat.blt i 685 then (unpack (packDigits [0x796d00e2d0012, 0xeaf43145e006cbb, 0xfc682be8ca57b18, 0x8d581314b006205, 0x30e641614c6cc19, 0x4050c4b0e18849b, 0x416c18e2d60405a, 0xdc0085a8038b500, 0x6ab780756c008a, 0x97319aae43145c4, 0x40105d5258ba18a, 0x80b800717001a2d, 0x6e0082f26285dc6, 0x105f0650b60071, 0x8b78071690082d4, 0x82fc3405f063, 0x285c4038b580417, 0x18231a2fc3]) 23 (i - 639)) else (unpack (packDigits [0x18a184320304628, 0xe3086345dc038c3, 0x18c50bc80a17400, 0xca18b0202ea01c6, 0x324634644c50c78, 0x4650c60c7193626, 0xd19019431c94063, 0x2031c634068c600, 0xc52ca98818e01a3, 0x99b31b33263565c, 0x8c38689280d024d, 0x68cb1901a5620b4, 0x9a4a0330628660c, 0x940678c80ce18a1, 0x8ce98d19d49a33e, 0x1620338628674c6, 0x29658c40ce98a1a, 0x19e3153346]) 23 (i - 685)))))) else (if Nat.blt i 1096 then (if Nat.blt i 913 then (if Nat.blt i 822 then (if Nat.blt i 776 then (unpack (packDigits [0xa501a149ab4692c, 0x934294067cc68d1, 0xd403cd60071a700, 0xc75b918a36e0366, 0x37c3416f0652dd0, 0x8c6ae018a5bf310, 0xd9c6320b8863670, 0x50028721870e3a4, 0x20d58c71aa0203, 0x5ad00435201c6a4, 0x356b803ad5804, 0x54d90cd5b118a36, 0xa900836892c6ccc, 0x3406bc038d780d1, 0x8d68041b831436c, 0x90083763286ac03, 0x1c6b8038d40041a, 0x3763]) 23 (i - 731)) else (unpack (packDigits [0x41af00837a340, 0xa37a3286c0038d5, 0xcc80e098a1c131, 0x8d1b600e38a6287, 0x3700286cc038e19, 0x8024da0071c5314, 0xd9d401a39a01e72, 0xe431d7c0628f680, 0x682ff8ca5f51943, 0x605314c06620808, 0xe641830c6d0498d, 0x7108a5021049b41, 0xcc4a039604084d8, 0x340740650e700a1, 0x8e780d1d34a03a4, 0x131a39e01c744c6, 0x11754010e88cd1d, 0x1da00e3ae0]) 23 (i - 776))) else (if Nat.blt i 867 then (unpack (packDigits [0x8c51e401abc201d, 0xa3d233579c63af2, 0x58650f624b1ea31, 0x21d931a3b001c7, 0x3ba029770024ed8, 0xc40ef8ca5de18a, 0xd1e201a3b001078, 0xc6634788038f198, 0xc68f30cd1db0083, 0x1e831a3ba01c7a0, 0x6029764022eb002, 0x40f40ca5e618a3c, 0xeb31a3c001c7acc, 0x287bcc80f70071, 0x8eb0071f131a3aa, 0x44a03e632875c06, 0x12764050ec00a1f, 0x39c0]) 23 (i - 822)) else (unpack (packDigits [0xc51ee0153b4028, 0x53f03297dc63cfb, 0xf0c40fd8cd5fa19, 0x71fe4963fa6357, 0x3f2334770050ed8, 0x4650ee80a1cf008, 0xd1df0143bc01c7e, 0x3407cc638f080, 0x50f100a2014a04, 0x1e401a39601078c, 0xa028805281000ca, 0x39021901f618e3c, 0xe701a3a001c7980, 0x6348212810318d1, 0xf400a1d100e40e, 0x63143f032881cc5, 0x1c82d2810519020, 0x20731a3f23]) 23 (i - 867)))) else (if Nat.blt i 1004 then (if Nat.blt i 958 then (unpack (packDigits [0x98a1fa18e40e634, 0xa3a401c838c8106, 0x28c68fd8ca1e901, 0x4a0d3144109408, 0x3d402874c03ce60, 0x63af88c51ef015, 0xa6043104023357d, 0x10635838c550598, 0x280ff0ca2124964, 0x2171a042a028849, 0xac4c870c690d98a, 0x510c0c721619443, 0x1819a4349408646, 0x3348646690b0072, 0x110a4da1f31b434, 0x5620c46c4088987, 0x38880c511018a22, 0x448c]) 23 (i - 913)) else (unpack (packDigits [0xc522a01b44e012, 0x4c6c31d8bc63917, 0xf0c6d1d8d063919, 0xa23f61c47c9368, 0x4560108a4081140, 0x21160c722d314, 0x763018a45602a8b, 0x6862a8cc66b188c, 0x639190cd2354964, 0x23719445801c8c8, 0xe31c8a00211c0d0, 0x391480423a1a046, 0x3d3144743288e06, 0x6288d06391680a2, 0xd20804a3518e47a, 0x918ec9031491006, 0x4194c653260ca24, 0x25631b4aa3]) 23 (i - 958))) else (if Nat.blt i 1050 then (unpack (packDigits [0x725961c4b0936, 0x448a01c90c08121, 0x180212300724719, 0xd024a1944840109, 0x49a31e914055258, 0x4c6b2818824f195, 0x724e19a4a492c94, 0x9431c9386392300, 0x639218042541a04, 0x2470144a832892c, 0xe62895cc51278c7, 0x852d80a2521944a, 0x6e1a14d03349980, 0x6429c0c693798a2, 0x13abd36737a64e2, 0x219b4c232897005, 0x2a99588331b1026, 0x25e49a4ba0]) 23 (i - 1004)) else (unpack (packDigits [0x80725f0154c0935, 0xe4c83369780512e, 0x9c0693000a25f00, 0xcda6918e4b801c9, 0x4dac419ad881350, 0x66d2f00725d008, 0xd26000e4be0109b, 0xc201c9a46513380, 0x899350ca26200e4, 0xa6b19a4c60289c9, 0x83289900393a190, 0x81368cd2650144d, 0x7b1944ee0349c8c, 0xf4c9f98993ea532, 0x93d31027800e4fe, 0x80144f201c9e526, 0x349e40513e31027, 0x27c1944f40]) 23 (i - 1050))))) else (if Nat.blt i 1279 then (if Nat.blt i 1187 then (if Nat.blt i 1141 then (unpack (packDigits [0xca28302050201c, 0x51694ca28c9944, 0x186814200728232, 0x428501a50e640a, 0x512340a10069428, 0x46394300d285014, 0x728701a50401ca2, 0x28334a3c0814680, 0x2814bb132963265, 0x2921a0520028a39, 0x201ca4406949a50, 0x514a8d029001a52, 0x95194524034a440, 0x28a4c069470072, 0x95081029b01a532, 0x419458804ea9c09, 0x4cb686816b0cd2d, 0x5ba3]) 23 (i - 1096)) else (unpack (packDigits [0x18a7023145f434e, 0xae2c634c24c5583, 0x84c838e99031a31, 0x5072449ae4664cc, 0x654c58ca52b193a, 0x86819649632b7ac, 0x329f1a0538034a6, 0x3cc40a74069503d, 0x514f00d29d0145, 0xaa6314d4831ea88, 0xa328a8c05151804, 0x3b540c72a518e54, 0xb619455e31eab06, 0x629af466b5d8ca6, 0xb61a532c131ad7e, 0xa194556329aa463, 0x34ab4651550c72a, 0x2b019455c3]) 23 (i - 1141))) else (if Nat.blt i 1233 then (unpack (packDigits [0xa532b4314562334, 0x4566640ac86395a, 0xd063b598ca2b219, 0xc72b831956e329a, 0x574340ae4639590, 0x86395e0cd2ad18e, 0x72be4a6578328ab, 0x80634ad0651580c, 0x651588c72b218e5, 0x2c24a6580628adc, 0xc329ad463d598c7, 0x39628102c2314d7, 0xd019a59c328b346, 0x10b4d8b1692562, 0x96480a2c700e58c, 0x832059894cb2cc9, 0x1cb28039650d02c, 0x2c601a5900]) 23 (i - 1187)) else (unpack (packDigits [0xa2cf4a658e034, 0x45a264cb2406964, 0x446516580d2ca01, 0xd02cf194598034b, 0xdae31ea880696a8, 0x6695180d2d931a, 0x29c0145b031cb6, 0x3a01cb71e996d8d, 0x63b6f0c729e0145, 0x2ec194dca31eb88, 0xa629bd066b778cd, 0x3b7cb132f831ade, 0xe01945c2329b7c6, 0x334b8c651700c72, 0x9748cd2e61945c8, 0x71945d6c4cba8c6, 0x28b9c639742502e, 0x2e318e5d03]) 23 (i - 1233)))) else (if Nat.blt i 1370 then (if Nat.blt i 1324 then (unpack (packDigits [0xc76ee6265da334, 0x45e2932ba865378, 0xcc681790c72e719, 0xc72ed1945c831cb, 0x5ec634bc0669730, 0x639738ca2f7626, 0xa2ea19a5d231cba, 0xdc329bac63d7b18, 0x639628102f7314d, 0x2fe19a5f8328bec, 0xc034c058b180256, 0x517ea532c701a58, 0xff326592034b200, 0x328b2c0696500a2, 0x17e8ca2cc01a5fe, 0xe1a059a042aa008, 0x35c0cc537d8d0ad, 0x60a6]) 23 (i - 1279)) else (unpack (packDigits [0x18d2df1a0552040, 0x5c0334aa806982, 0x10c51708d02ab02, 0x8d2e21a655804cc, 0x55a040c20c81839, 0x681570102e31a0, 0xd2af026548040b9, 0x14634b946996b8c, 0x2818824d30d3206, 0x3157ac628c58c49, 0xc340ac00815280d, 0x698631330b31a5c, 0xb10205d0334b9c6, 0x628ba46816c0ca2, 0x95900d30f4a661c, 0xe31a568040acc06, 0x28ba868188b1330, 0x3134a66166]) 23 (i - 1324))) else (if Nat.blt i 1416 then (unpack (packDigits [0xa4d30f31a56a040, 0xa618634bac68189, 0x380855b01031149, 0x8d710314df8342b, 0x632c4cc60c998b9, 0xc06d8718a2b7020, 0x3311314dfa336b3, 0xe628bb06995d81, 0x818e3d631b3206, 0xaee1a05da340af0, 0xc342bbc68168010, 0x998918d71e314df, 0xf01a064094cc7cc, 0x336b4406d8598d2, 0x95e813313314dfe, 0xb31a610628bd069, 0x1caf80819131631, 0x29f0145340]) 23 (i - 1370)) else (unpack (packDigits [0x102db19a5aa31c, 0x45ea34cafc09953, 0x78c818818d30a31, 0x103267ac64a940c, 0x61c628bd8681600, 0xc517b8d030b31a, 0xd2c1026622634c3, 0x1a628be06996c8c, 0x2698919031731a6, 0x2c2020650c58c95, 0x628c4cc698798a, 0x856181031f31a63, 0x14315600342b480, 0x935c88c6b9018d3, 0x57c8d02d3021650, 0x931a62a62ac0468, 0x34c9926b8e18d71, 0x2dc1a05400]) 23 (i - 1416))))))) 5 13 6
def m16220655root := rootAt 16220655 9699491 m16220655stock 8 813 m16220655bounds m16220655forest m16220655links
def m16220655node := nodeAt 16220655 9699491 m16220655stock 8 813 m16220655bounds m16220655forest m16220655links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655roots_0 : treeBlock 0 256 m16220655root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655roots : treeBlock 0 256 m16220655root = true := m16220655roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_0 : treeBlock 0 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_12 : treeBlock 12 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_18 : treeBlock 18 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_25 : treeBlock 25 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_37 : treeBlock 37 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_43 : treeBlock 43 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_50 : treeBlock 50 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_62 : treeBlock 62 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_68 : treeBlock 68 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_75 : treeBlock 75 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_81 : treeBlock 81 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_88 : treeBlock 88 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_94 : treeBlock 94 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_101 : treeBlock 101 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_113 : treeBlock 113 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_119 : treeBlock 119 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_126 : treeBlock 126 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_132 : treeBlock 132 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_139 : treeBlock 139 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_145 : treeBlock 145 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_152 : treeBlock 152 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_164 : treeBlock 164 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_170 : treeBlock 170 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_177 : treeBlock 177 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_183 : treeBlock 183 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_190 : treeBlock 190 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_196 : treeBlock 196 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_203 : treeBlock 203 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_215 : treeBlock 215 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_221 : treeBlock 221 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_228 : treeBlock 228 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_240 : treeBlock 240 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_246 : treeBlock 246 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_253 : treeBlock 253 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_265 : treeBlock 265 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_271 : treeBlock 271 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_278 : treeBlock 278 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_284 : treeBlock 284 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_291 : treeBlock 291 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_297 : treeBlock 297 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_304 : treeBlock 304 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_316 : treeBlock 316 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_322 : treeBlock 322 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_329 : treeBlock 329 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_335 : treeBlock 335 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_342 : treeBlock 342 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_348 : treeBlock 348 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_355 : treeBlock 355 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_367 : treeBlock 367 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_373 : treeBlock 373 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_380 : treeBlock 380 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_386 : treeBlock 386 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_393 : treeBlock 393 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_399 : treeBlock 399 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_406 : treeBlock 406 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_418 : treeBlock 418 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_424 : treeBlock 424 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_431 : treeBlock 431 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_443 : treeBlock 443 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_449 : treeBlock 449 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_456 : treeBlock 456 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_468 : treeBlock 468 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_474 : treeBlock 474 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_481 : treeBlock 481 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_487 : treeBlock 487 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_494 : treeBlock 494 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_500 : treeBlock 500 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_507 : treeBlock 507 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_519 : treeBlock 519 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_525 : treeBlock 525 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_532 : treeBlock 532 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_538 : treeBlock 538 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_545 : treeBlock 545 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_551 : treeBlock 551 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_558 : treeBlock 558 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_570 : treeBlock 570 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_576 : treeBlock 576 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_583 : treeBlock 583 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_589 : treeBlock 589 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_596 : treeBlock 596 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_602 : treeBlock 602 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_609 : treeBlock 609 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_621 : treeBlock 621 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_627 : treeBlock 627 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_634 : treeBlock 634 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_640 : treeBlock 640 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_647 : treeBlock 647 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_653 : treeBlock 653 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_660 : treeBlock 660 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_672 : treeBlock 672 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_678 : treeBlock 678 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_685 : treeBlock 685 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_691 : treeBlock 691 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_698 : treeBlock 698 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_704 : treeBlock 704 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_711 : treeBlock 711 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_723 : treeBlock 723 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_729 : treeBlock 729 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_736 : treeBlock 736 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_742 : treeBlock 742 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_749 : treeBlock 749 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_755 : treeBlock 755 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_762 : treeBlock 762 12 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_774 : treeBlock 774 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_780 : treeBlock 780 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_787 : treeBlock 787 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_793 : treeBlock 793 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_800 : treeBlock 800 6 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes_806 : treeBlock 806 7 m16220655node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655nodes : treeBlock 0 813 m16220655node = true := (@treeBlock_merge 0 406 407 m16220655node (@treeBlock_merge 0 203 203 m16220655node (@treeBlock_merge 0 101 102 m16220655node (@treeBlock_merge 0 50 51 m16220655node (@treeBlock_merge 0 25 25 m16220655node (@treeBlock_merge 0 12 13 m16220655node m16220655nodes_0 (@treeBlock_merge 12 6 7 m16220655node m16220655nodes_12 m16220655nodes_18)) (@treeBlock_merge 25 12 13 m16220655node m16220655nodes_25 (@treeBlock_merge 37 6 7 m16220655node m16220655nodes_37 m16220655nodes_43))) (@treeBlock_merge 50 25 26 m16220655node (@treeBlock_merge 50 12 13 m16220655node m16220655nodes_50 (@treeBlock_merge 62 6 7 m16220655node m16220655nodes_62 m16220655nodes_68)) (@treeBlock_merge 75 13 13 m16220655node (@treeBlock_merge 75 6 7 m16220655node m16220655nodes_75 m16220655nodes_81) (@treeBlock_merge 88 6 7 m16220655node m16220655nodes_88 m16220655nodes_94)))) (@treeBlock_merge 101 51 51 m16220655node (@treeBlock_merge 101 25 26 m16220655node (@treeBlock_merge 101 12 13 m16220655node m16220655nodes_101 (@treeBlock_merge 113 6 7 m16220655node m16220655nodes_113 m16220655nodes_119)) (@treeBlock_merge 126 13 13 m16220655node (@treeBlock_merge 126 6 7 m16220655node m16220655nodes_126 m16220655nodes_132) (@treeBlock_merge 139 6 7 m16220655node m16220655nodes_139 m16220655nodes_145))) (@treeBlock_merge 152 25 26 m16220655node (@treeBlock_merge 152 12 13 m16220655node m16220655nodes_152 (@treeBlock_merge 164 6 7 m16220655node m16220655nodes_164 m16220655nodes_170)) (@treeBlock_merge 177 13 13 m16220655node (@treeBlock_merge 177 6 7 m16220655node m16220655nodes_177 m16220655nodes_183) (@treeBlock_merge 190 6 7 m16220655node m16220655nodes_190 m16220655nodes_196))))) (@treeBlock_merge 203 101 102 m16220655node (@treeBlock_merge 203 50 51 m16220655node (@treeBlock_merge 203 25 25 m16220655node (@treeBlock_merge 203 12 13 m16220655node m16220655nodes_203 (@treeBlock_merge 215 6 7 m16220655node m16220655nodes_215 m16220655nodes_221)) (@treeBlock_merge 228 12 13 m16220655node m16220655nodes_228 (@treeBlock_merge 240 6 7 m16220655node m16220655nodes_240 m16220655nodes_246))) (@treeBlock_merge 253 25 26 m16220655node (@treeBlock_merge 253 12 13 m16220655node m16220655nodes_253 (@treeBlock_merge 265 6 7 m16220655node m16220655nodes_265 m16220655nodes_271)) (@treeBlock_merge 278 13 13 m16220655node (@treeBlock_merge 278 6 7 m16220655node m16220655nodes_278 m16220655nodes_284) (@treeBlock_merge 291 6 7 m16220655node m16220655nodes_291 m16220655nodes_297)))) (@treeBlock_merge 304 51 51 m16220655node (@treeBlock_merge 304 25 26 m16220655node (@treeBlock_merge 304 12 13 m16220655node m16220655nodes_304 (@treeBlock_merge 316 6 7 m16220655node m16220655nodes_316 m16220655nodes_322)) (@treeBlock_merge 329 13 13 m16220655node (@treeBlock_merge 329 6 7 m16220655node m16220655nodes_329 m16220655nodes_335) (@treeBlock_merge 342 6 7 m16220655node m16220655nodes_342 m16220655nodes_348))) (@treeBlock_merge 355 25 26 m16220655node (@treeBlock_merge 355 12 13 m16220655node m16220655nodes_355 (@treeBlock_merge 367 6 7 m16220655node m16220655nodes_367 m16220655nodes_373)) (@treeBlock_merge 380 13 13 m16220655node (@treeBlock_merge 380 6 7 m16220655node m16220655nodes_380 m16220655nodes_386) (@treeBlock_merge 393 6 7 m16220655node m16220655nodes_393 m16220655nodes_399)))))) (@treeBlock_merge 406 203 204 m16220655node (@treeBlock_merge 406 101 102 m16220655node (@treeBlock_merge 406 50 51 m16220655node (@treeBlock_merge 406 25 25 m16220655node (@treeBlock_merge 406 12 13 m16220655node m16220655nodes_406 (@treeBlock_merge 418 6 7 m16220655node m16220655nodes_418 m16220655nodes_424)) (@treeBlock_merge 431 12 13 m16220655node m16220655nodes_431 (@treeBlock_merge 443 6 7 m16220655node m16220655nodes_443 m16220655nodes_449))) (@treeBlock_merge 456 25 26 m16220655node (@treeBlock_merge 456 12 13 m16220655node m16220655nodes_456 (@treeBlock_merge 468 6 7 m16220655node m16220655nodes_468 m16220655nodes_474)) (@treeBlock_merge 481 13 13 m16220655node (@treeBlock_merge 481 6 7 m16220655node m16220655nodes_481 m16220655nodes_487) (@treeBlock_merge 494 6 7 m16220655node m16220655nodes_494 m16220655nodes_500)))) (@treeBlock_merge 507 51 51 m16220655node (@treeBlock_merge 507 25 26 m16220655node (@treeBlock_merge 507 12 13 m16220655node m16220655nodes_507 (@treeBlock_merge 519 6 7 m16220655node m16220655nodes_519 m16220655nodes_525)) (@treeBlock_merge 532 13 13 m16220655node (@treeBlock_merge 532 6 7 m16220655node m16220655nodes_532 m16220655nodes_538) (@treeBlock_merge 545 6 7 m16220655node m16220655nodes_545 m16220655nodes_551))) (@treeBlock_merge 558 25 26 m16220655node (@treeBlock_merge 558 12 13 m16220655node m16220655nodes_558 (@treeBlock_merge 570 6 7 m16220655node m16220655nodes_570 m16220655nodes_576)) (@treeBlock_merge 583 13 13 m16220655node (@treeBlock_merge 583 6 7 m16220655node m16220655nodes_583 m16220655nodes_589) (@treeBlock_merge 596 6 7 m16220655node m16220655nodes_596 m16220655nodes_602))))) (@treeBlock_merge 609 102 102 m16220655node (@treeBlock_merge 609 51 51 m16220655node (@treeBlock_merge 609 25 26 m16220655node (@treeBlock_merge 609 12 13 m16220655node m16220655nodes_609 (@treeBlock_merge 621 6 7 m16220655node m16220655nodes_621 m16220655nodes_627)) (@treeBlock_merge 634 13 13 m16220655node (@treeBlock_merge 634 6 7 m16220655node m16220655nodes_634 m16220655nodes_640) (@treeBlock_merge 647 6 7 m16220655node m16220655nodes_647 m16220655nodes_653))) (@treeBlock_merge 660 25 26 m16220655node (@treeBlock_merge 660 12 13 m16220655node m16220655nodes_660 (@treeBlock_merge 672 6 7 m16220655node m16220655nodes_672 m16220655nodes_678)) (@treeBlock_merge 685 13 13 m16220655node (@treeBlock_merge 685 6 7 m16220655node m16220655nodes_685 m16220655nodes_691) (@treeBlock_merge 698 6 7 m16220655node m16220655nodes_698 m16220655nodes_704)))) (@treeBlock_merge 711 51 51 m16220655node (@treeBlock_merge 711 25 26 m16220655node (@treeBlock_merge 711 12 13 m16220655node m16220655nodes_711 (@treeBlock_merge 723 6 7 m16220655node m16220655nodes_723 m16220655nodes_729)) (@treeBlock_merge 736 13 13 m16220655node (@treeBlock_merge 736 6 7 m16220655node m16220655nodes_736 m16220655nodes_742) (@treeBlock_merge 749 6 7 m16220655node m16220655nodes_749 m16220655nodes_755))) (@treeBlock_merge 762 25 26 m16220655node (@treeBlock_merge 762 12 13 m16220655node m16220655nodes_762 (@treeBlock_merge 774 6 7 m16220655node m16220655nodes_774 m16220655nodes_780)) (@treeBlock_merge 787 13 13 m16220655node (@treeBlock_merge 787 6 7 m16220655node m16220655nodes_787 m16220655nodes_793) (@treeBlock_merge 800 6 7 m16220655node m16220655nodes_800 m16220655nodes_806)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16220655lower : Lower 16220655 m16220655stock 9699491 9 :=
  checkedBound (bounds := m16220655bounds) (count := 813) (fuel := 8) (forest := m16220655forest) (links := m16220655links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m9732393lower) m426413lower) m360811lower) m7569639lower) m15139278lower) m11895147lower) m14057901lower) m492015lower) m16220175lower) m16220640lower) (by decide +kernel) m16220655roots m16220655nodes
def m33522687stock : List Nat := [31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 17302032, 32505856]
def m33522687fact : Nat × List Nat × Nat × Nat := (33522687, m33522687stock, 9, 9699491)
def m33522687bounds : BoundsList := [m16220655fact]
def m33522687forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m33522687links : LinksFn := fun _ _ => none
def m33522687root := rootAt 33522687 9699491 m33522687stock 8 0 m33522687bounds m33522687forest m33522687links
def m33522687node := nodeAt 33522687 9699491 m33522687stock 8 0 m33522687bounds m33522687forest m33522687links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522687roots_0 : treeBlock 0 256 m33522687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522687roots_256 : treeBlock 256 256 m33522687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522687roots : treeBlock 0 512 m33522687root = true := (@treeBlock_merge 0 256 256 m33522687root m33522687roots_0 m33522687roots_256)
theorem m33522687nodes : treeBlock 0 0 m33522687node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33522687lower : Lower 33522687 m33522687stock 9699491 9 :=
  checkedBound (bounds := m33522687bounds) (count := 0) (fuel := 8) (forest := m33522687forest) (links := m33522687links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m16220655lower) (by decide +kernel) m33522687roots m33522687nodes
def m506895stock : List Nat := [15, 15360, 33793, 67586, 135172, 270344, 491520]
def m506895fact : Nat × List Nat × Nat × Nat := (506895, m506895stock, 7, 268291)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m506895lower : Lower 506895 m506895stock 268291 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x9091608847a804, 0x93464210842120b, 0x4]) 5 i.val)) m14694862lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m15855stock : List Nat := [15, 480, 1057, 2114, 4228, 8456, 15360]
def m15855fact : Nat × List Nat × Nat × Nat := (15855, m15855stock, 7, 6307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m15855lower : Lower 15855 m15855stock 6307 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x5a904398a320820, 0x21084210842348c, 0x4]) 5 i.val)) m24311lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m473550stock : List Nat := [14, 448, 14336, 67650, 135300, 270600, 458752]
def m473550fact : Nat × List Nat × Nat × Nat := (473550, m473550stock, 7, 268418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473550lower : Lower 473550 m473550stock 268418 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x580083980018820, 0x9460000000001ac]) 5 i.val)) m14694862lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m439725stock : List Nat := [13, 416, 13312, 33825, 135300, 270600, 425984]
def m439725fact : Nat × List Nat × Nat × Nat := (439725, m439725stock, 7, 266401)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439725lower : Lower 439725 m439725stock 266401 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2842d6282118801, 0x945e10842108507, 0x1]) 5 i.val)) m14694862lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m372075stock : List Nat := [11, 352, 11264, 33825, 67650, 270600, 360448]
def m372075fact : Nat × List Nat × Nat × Nat := (372075, m372075stock, 7, 264227)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m372075lower : Lower 372075 m372075stock 264227 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x84d5a842418a2, 0x941e21084210861, 0x2]) 5 i.val)) m14694862lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m236775stock : List Nat := [7, 224, 7168, 33825, 67650, 135300, 229376]
def m236775fact : Nat × List Nat × Nat × Nat := (236775, m236775stock, 7, 6307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m236775lower : Lower 236775 m236775stock 6307 7 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x38a035982f1a8a0, 0x18c6318c631c46c, 0x3]) 5 i.val)) m24311lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m371723stock : List Nat := [11, 11264, 33793, 67586, 270344, 360448]
def m371723fact : Nat × List Nat × Nat × Nat := (371723, m371723stock, 6, 264195)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m371723lower : Lower 371723 m371723stock 264195 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x84d5a84210842, 0x941e21084210861, 0x2]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m439712stock : List Nat := [416, 13312, 33824, 135296, 270592, 425984]
def m439712fact : Nat × List Nat × Nat × Nat := (439712, m439712stock, 6, 266400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m439712lower : Lower 439712 m439712stock 266400 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x2800d6280000000, 0x945e00000000107]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m473102stock : List Nat := [14, 14336, 67586, 135172, 270344, 458752]
def m473102fact : Nat × List Nat × Nat × Nat := (473102, m473102stock, 6, 268290)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473102lower : Lower 473102 m473102stock 268290 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x600030880000000, 0x9422000000001ab]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m473536stock : List Nat := [448, 14336, 67648, 135296, 270592, 458752]
def m473536fact : Nat × List Nat × Nat × Nat := (473536, m473536stock, 6, 268416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m473536lower : Lower 473536 m473536stock 268416 6 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x580083980000000, 0x9460000000001ac]) 5 i.val)) m14694848lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m507375stock : List Nat := [15, 480, 15360, 33825, 67650, 135300, 270600, 491520]
def m507375fact : Nat × List Nat × Nat × Nat := (507375, m507375stock, 9, 268451)
def m507375bounds : BoundsList := [m507360fact, m506895fact, m492015fact, m15855fact, m473550fact, m439725fact, m372075fact, m236775fact, m360811fact, m371723fact, m426413fact, m439712fact, m473102fact, m473536fact]
def m507375forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 115 then (if Nat.blt i 57 then (if Nat.blt i 28 then (unpack (packDigits [0xa0080800203f00, 0x280800804008018, 0xc03310019880106, 0x50c50286380492, 0x3866802c3802496, 0xc6200f18a078c70, 0x3100998a0052581, 0x1dc000de0005f00, 0x50320401803f800, 0x18e0c8040680]) 21 i) else (unpack (packDigits [0x8a0606383a33418, 0x7c000bd0005d801, 0x8240201182fc001, 0x118c70900204a02, 0xc504631c2819a, 0xa02a2c01a15836c, 0x195178cd0b00685, 0x4b0b12585e6202f, 0x70686363432015a, 0xa3801a1b8374018, 0x2]) 21 (i - 28))) else (if Nat.blt i 86 then (unpack (packDigits [0xca8ecc687033439, 0x587092c3b3101d8, 0x84031b202500dd2, 0x2200710c1bc00c3, 0x1c1be003284300e, 0xe94048320240101, 0x4a0258ca12c6508, 0x5311cc809c63447, 0x68a40eb0062623a, 0x45301a2a00a94c6, 0x33]) 21 (i - 57)) else (unpack (packDigits [0x4b158c40ac32a56, 0x6cb66405249629a, 0xc5e0768030e16cc, 0xca178038be01, 0x90054c603462077, 0xc32a6631a318cd1, 0x49631a4b198c40c, 0xe1acc6cd694062, 0x50de0286e077803, 0x721a0372501bc6, 0x64]) 21 (i - 86)))) else (if Nat.blt i 173 then (if Nat.blt i 144 then (unpack (packDigits [0x901d4c68dc94072, 0xe600c4c6e4a6371, 0x87900e3d0071e41, 0x3f0cd1f41ea0032, 0x4668fc0347f015, 0xc92c81310408caa, 0x31b431901f5258f, 0xcd2241ec00c3886, 0x69143348b015450, 0xc8d310468caa34c, 0x92]) 21 (i - 115)) else (unpack (packDigits [0x8da492811292c8a, 0x512a0f70061c491, 0x4954a04b00a2580, 0x4d990254c813233, 0x552992a9409b320, 0x2028a007d803132, 0x205000d2840514, 0xcd28068148028a4, 0x9940340a81a0500, 0x8ac00e5583f400c, 0x2]) 21 (i - 144))) else (if Nat.blt i 202 then (unpack (packDigits [0xa2bc08156034ac, 0x8156334ab320578, 0xe004a6559902cc6, 0x5b8072dc0396c0f, 0xe803974040b601a, 0xc340b61945b2502, 0x7f803132d92817, 0x1030c66984028c1, 0x698c034c17a6613, 0xc17a66331031c0, 0x4]) 21 (i - 173)) else (unpack (packDigits [0xc732802196028ca, 0x999c64cce026608, 0xd2194688ca3052, 0x6a8cd305e99a2c4, 0x5e99ae340c118e, 0x2c4cd93266c8d33, 0x7a66e98d304c518, 0x93305e99be640c1, 0xb182c4ce14a6709, 0x8c17ac60b163052, 0x125]) 21 (i - 202))))) i; (w &&& 255, w >>> 8)
def m507375links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 116 then (if Nat.blt i 58 then (if Nat.blt i 29 then (unpack (packDigits [0x30f8c3830c8c019, 0xa112804a0128044, 0x56115044e313044, 0x4681188c5c31608, 0x807621c0c6c21a8, 0x87a31e807a01e, 0x86121808412]) 14 i) else (unpack (packDigits [0x24808e22304882, 0xc12608923248092, 0xa4128089e127809, 0xb412b8caa22988, 0x80be02f80b642d8, 0x204c61300cbe12f, 0xd41338cca23]) 14 (i - 29))) else (if Nat.blt i 87 then (unpack (packDigits [0x3780de03590d60, 0x813984e033784de, 0xf013c00ee13a88e, 0x90004000fc23c94, 0x10424101040400, 0x50d102430908242, 0x11c447011a14]) 14 (i - 58)) else (unpack (packDigits [0x349052404901240, 0x414c092e14b0526, 0x3c34e093614d813, 0x14c051114405085, 0x54e353054c0530, 0x981622561556155, 0x16a059896605]) 14 (i - 87)))) else (if Nat.blt i 174 then (if Nat.blt i 145 then (unpack (packDigits [0x25b896e05a896a0, 0xc15f017a15d8972, 0x8a062058235f897, 0x592064819206291, 0x899c16685943648, 0xa91aa06a05a2367, 0x1b206c81b206]) 14 (i - 116)) else (unpack (packDigits [0x56f05ba16d0db21, 0xc27301cc07209be, 0xd407501d027401c, 0x1e627715d827509, 0x81ee07a89ea07a8, 0xd89f607c89ee27b, 0x20808109fa57]) 14 (i - 145))) else (if Nat.blt i 203 then (unpack (packDigits [0x283020c0820a080, 0x85850a140840a0c, 0x2628982260888a1, 0x22e28a8a2a08a82, 0x865628dc23228c8, 0x8865e297065c096, 0x266299066409]) 14 (i - 174)) else (unpack (packDigits [0x9b8a6c19b026a1, 0x809d867229c8272, 0x8029f867a29e067, 0xa8a0a282862a106, 0x6942a4868e2a28, 0x78a9e0a7829a2a6, 0x2aa6a98aa22a]) 14 (i - 203))))) (fun i : Nat => if Nat.blt i 173 then (if Nat.blt i 86 then (if Nat.blt i 43 then (unpack (packDigits [0xa81bc500be0003f, 0xc1762e07f1603b8, 0xbf2105f1002f47, 0x6f1b0374a81b644, 0xb5441d68c0df420, 0x6da0ef610772e83, 0x8807b3e03d5e01e, 0x503f67c1f7280f7, 0x4081800ffb507f5, 0x2812314068cd00, 0x80630e02463804, 0x20212580e620030, 0xc6200518a0200, 0x300e0300401402, 0x200402d25814314]) 21 i) else (unpack (packDigits [0x58c70200500c01c, 0x52581c31c0201a0, 0x6200f18a0180a04, 0x140280701003820, 0xa0240682031c070, 0x81402813310070c, 0x1c19a0c01003c63, 0xd8c70640503c628, 0x40683401c1a0080, 0x341a0140e8c706, 0x9a1181007465036, 0x709005052628271, 0x84a01c25008130c, 0x25014140c709006, 0x580d0a06504c034, 0x1]) 21 (i - 43))) else (if Nat.blt i 129 then (unpack (packDigits [0x70cd0b005466640, 0x403c5a034324961, 0x92c30310178ca8b, 0x1b1700a0c066862, 0xd0bc0386ac38343, 0x47e9403701a1880, 0x3e4961d18d0e005, 0xd8ca8e403c72334, 0xc687a92c3c3101, 0xc384031b1d00a0f, 0xe1e80d0ec03882, 0x41100388a328430, 0x894328470202200, 0x5062627a53134c6, 0x58ca12528090640, 0x2]) 21 (i - 86)) else (unpack (packDigits [0x719012c63898940, 0x40689c6284801a2, 0x6405219a260ca12, 0x962a8cd14c054b4, 0xa95003ca8034594, 0x8b092c573102b0c, 0x5b31b2a8ca15c66, 0xc0cd158638b8c38, 0xc038c03285e00e2, 0x9406201a2f80417, 0x963298d18c054d4, 0xa99003cc8334694, 0x8d092c67310330c, 0x6b31b3280a19cc6, 0x400d198038d8c38, 0x6e0143]) 21 (i - 129)))) else (if Nat.blt i 260 then (if Nat.blt i 216 then (unpack (packDigits [0xb2531d0c68e2340, 0x1280de328776263, 0x1c734a0391901c, 0x14390cd1d4c80de, 0x71cc668e0028753, 0xf401c7b1943c80, 0x853203e8cd1e802, 0x224b200668fc02a, 0x4654fe01e7f01a4, 0x334834964118820, 0x1c4318da0065104, 0xd20cc690231c876, 0x91402a914a0448c, 0x8b19a4824b230c6, 0x71882346551601e, 0x4]) 21 (i - 173)) else (unpack (packDigits [0x60ca238c691e92c, 0x463926c389231b4, 0x334950144798d23, 0x264ea53268c8130, 0x725d2812c0289e6, 0x136640993204b00, 0x9b31a4c8ca27128, 0xa270c692e028, 0xc6814c334a30205, 0x34a10145499329, 0xe528d029005144, 0x28803948034a10, 0x950334a501a540d, 0xb119a570102ac03, 0x600a2d129964340, 0xad01a5]) 21 (i - 216))) else (if Nat.blt i 303 then (unpack (packDigits [0x60042c0c815e028, 0xcc815a010af01a5, 0x1cb319a5800d2c, 0xa05e0ca2e40816c, 0xd2dc0397ec4cbd1, 0x176940ba00e5c00, 0xb80085d00d2dc02, 0xf0cd2ec0697c940, 0x40818a034c10145, 0x334d01946681332, 0x146c0d3358681a8, 0x3378c81b8634db3, 0x1c8c58e34ac7019, 0xc219a73496395eb, 0x18cd30d88188f4c, 0x6]) 21 (i - 260)) else (unpack (packDigits [0x3b10321e998c034, 0x63994028c701a6, 0x64ccb00e6580433, 0xa6688ca33d2999c, 0xd348651a4c40d37, 0x196028d518e6500, 0xc70146bbd331805, 0x600d369899b264c, 0x5e99a231cd51946, 0xf4cc200e690c737, 0x2670a5330c039be, 0x3646819c040e26, 0x1b4340e13206781, 0xc801a6200a388c8, 0xe98d35c681a6328, 0xdf3206]) 21 (i - 303))))) 5 13 6
def m507375root := rootAt 507375 268451 m507375stock 8 231 m507375bounds m507375forest m507375links
def m507375node := nodeAt 507375 268451 m507375stock 8 231 m507375bounds m507375forest m507375links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375roots_0 : treeBlock 0 256 m507375root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375roots : treeBlock 0 256 m507375root = true := m507375roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_0 : treeBlock 0 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_7 : treeBlock 7 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_14 : treeBlock 14 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_21 : treeBlock 21 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_28 : treeBlock 28 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_35 : treeBlock 35 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_42 : treeBlock 42 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_49 : treeBlock 49 8 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_57 : treeBlock 57 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_64 : treeBlock 64 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_71 : treeBlock 71 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_78 : treeBlock 78 8 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_86 : treeBlock 86 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_93 : treeBlock 93 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_100 : treeBlock 100 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_107 : treeBlock 107 8 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_115 : treeBlock 115 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_122 : treeBlock 122 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_129 : treeBlock 129 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_136 : treeBlock 136 8 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_144 : treeBlock 144 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_151 : treeBlock 151 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_158 : treeBlock 158 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_165 : treeBlock 165 8 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_173 : treeBlock 173 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_180 : treeBlock 180 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_187 : treeBlock 187 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_194 : treeBlock 194 8 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_202 : treeBlock 202 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_209 : treeBlock 209 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_216 : treeBlock 216 7 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes_223 : treeBlock 223 8 m507375node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375nodes : treeBlock 0 231 m507375node = true := (@treeBlock_merge 0 115 116 m507375node (@treeBlock_merge 0 57 58 m507375node (@treeBlock_merge 0 28 29 m507375node (@treeBlock_merge 0 14 14 m507375node (@treeBlock_merge 0 7 7 m507375node m507375nodes_0 m507375nodes_7) (@treeBlock_merge 14 7 7 m507375node m507375nodes_14 m507375nodes_21)) (@treeBlock_merge 28 14 15 m507375node (@treeBlock_merge 28 7 7 m507375node m507375nodes_28 m507375nodes_35) (@treeBlock_merge 42 7 8 m507375node m507375nodes_42 m507375nodes_49))) (@treeBlock_merge 57 29 29 m507375node (@treeBlock_merge 57 14 15 m507375node (@treeBlock_merge 57 7 7 m507375node m507375nodes_57 m507375nodes_64) (@treeBlock_merge 71 7 8 m507375node m507375nodes_71 m507375nodes_78)) (@treeBlock_merge 86 14 15 m507375node (@treeBlock_merge 86 7 7 m507375node m507375nodes_86 m507375nodes_93) (@treeBlock_merge 100 7 8 m507375node m507375nodes_100 m507375nodes_107)))) (@treeBlock_merge 115 58 58 m507375node (@treeBlock_merge 115 29 29 m507375node (@treeBlock_merge 115 14 15 m507375node (@treeBlock_merge 115 7 7 m507375node m507375nodes_115 m507375nodes_122) (@treeBlock_merge 129 7 8 m507375node m507375nodes_129 m507375nodes_136)) (@treeBlock_merge 144 14 15 m507375node (@treeBlock_merge 144 7 7 m507375node m507375nodes_144 m507375nodes_151) (@treeBlock_merge 158 7 8 m507375node m507375nodes_158 m507375nodes_165))) (@treeBlock_merge 173 29 29 m507375node (@treeBlock_merge 173 14 15 m507375node (@treeBlock_merge 173 7 7 m507375node m507375nodes_173 m507375nodes_180) (@treeBlock_merge 187 7 8 m507375node m507375nodes_187 m507375nodes_194)) (@treeBlock_merge 202 14 15 m507375node (@treeBlock_merge 202 7 7 m507375node m507375nodes_202 m507375nodes_209) (@treeBlock_merge 216 7 8 m507375node m507375nodes_216 m507375nodes_223)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m507375lower : Lower 507375 m507375stock 268451 9 :=
  checkedBound (bounds := m507375bounds) (count := 231) (fuel := 8) (forest := m507375forest) (links := m507375links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m473536lower) m473102lower) m439712lower) m426413lower) m371723lower) m360811lower) m236775lower) m372075lower) m439725lower) m473550lower) m15855lower) m492015lower) m506895lower) m507360lower) (by decide +kernel) m507375roots m507375nodes
def m1048575stock : List Nat := [31, 992, 31744, 33825, 67650, 135300, 270600, 541200, 1015808]
def m1048575fact : Nat × List Nat × Nat × Nat := (1048575, m1048575stock, 9, 268451)
def m1048575bounds : BoundsList := [m507375fact]
def m1048575forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m1048575links : LinksFn := fun _ _ => none
def m1048575root := rootAt 1048575 268451 m1048575stock 8 0 m1048575bounds m1048575forest m1048575links
def m1048575node := nodeAt 1048575 268451 m1048575stock 8 0 m1048575bounds m1048575forest m1048575links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1048575roots_0 : treeBlock 0 256 m1048575root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1048575roots_256 : treeBlock 256 256 m1048575root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1048575roots : treeBlock 0 512 m1048575root = true := (@treeBlock_merge 0 256 256 m1048575root m1048575roots_0 m1048575roots_256)
theorem m1048575nodes : treeBlock 0 0 m1048575node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m1048575lower : Lower 1048575 m1048575stock 268451 9 :=
  checkedBound (bounds := m1048575bounds) (count := 0) (fuel := 8) (forest := m1048575forest) (links := m1048575links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m507375lower) (by decide +kernel) m1048575roots m1048575nodes
def m31389600stock : List Nat := [928, 29696, 950272, 1082400, 4329600, 8659200, 17318400, 30408704]
def m31389600fact : Nat × List Nat × Nat × Nat := (31389600, m31389600stock, 8, 9703584)
def m31389600bounds : BoundsList := [m14071200fact]
def m31389600forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m31389600links : LinksFn := fun _ _ => none
def m31389600root := rootAt 31389600 9703584 m31389600stock 7 0 m31389600bounds m31389600forest m31389600links
def m31389600node := nodeAt 31389600 9703584 m31389600stock 7 0 m31389600bounds m31389600forest m31389600links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600roots_0 : treeBlock 0 256 m31389600root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600roots : treeBlock 0 256 m31389600root = true := m31389600roots_0
theorem m31389600nodes : treeBlock 0 0 m31389600node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389600lower : Lower 31389600 m31389600stock 9703584 8 :=
  checkedBound (bounds := m31389600bounds) (count := 0) (fuel := 7) (forest := m31389600forest) (links := m31389600links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14071200lower) (by decide +kernel) m31389600roots m31389600nodes
def m14071213stock : List Nat := [13, 416, 13312, 425984, 1082401, 4329604, 8659208, 13631488]
def m14071213fact : Nat × List Nat × Nat × Nat := (14071213, m14071213stock, 8, 9703585)
def m14071213bounds : BoundsList := [m14071200fact]
def m14071213forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m14071213links : LinksFn := fun _ _ => none
def m14071213root := rootAt 14071213 9703585 m14071213stock 7 0 m14071213bounds m14071213forest m14071213links
def m14071213node := nodeAt 14071213 9703585 m14071213stock 7 0 m14071213bounds m14071213forest m14071213links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071213roots_0 : treeBlock 0 256 m14071213root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071213roots : treeBlock 0 256 m14071213root = true := m14071213roots_0
theorem m14071213nodes : treeBlock 0 0 m14071213node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m14071213lower : Lower 14071213 m14071213stock 9703585 8 :=
  checkedBound (bounds := m14071213bounds) (count := 0) (fuel := 7) (forest := m14071213forest) (links := m14071213links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14071200lower) (by decide +kernel) m14071213roots m14071213nodes
def m31389629stock : List Nat := [29, 928, 29696, 950272, 1082401, 4329604, 8659208, 17318416, 30408704]
def m31389629fact : Nat × List Nat × Nat × Nat := (31389629, m31389629stock, 9, 9703585)
def m31389629bounds : BoundsList := [m31389600fact, m14071213fact]
def m31389629forest : ForestFn := fun i => decodeNode 3 15 (packDigits [0x940465081008bf0, 0x63432814ca29a01, 0x6261]) i
def m31389629links : LinksFn := dagLookupLinks (packDigits [0xa9121d3870a8601, 0x2d4]) (packDigits [0x1a10d002080017e, 0xe50046508c4c3b, 0xcd0406869402994, 0x6334181a14]) 7 3 12 4 1 4
def m31389629root := rootAt 31389629 9703585 m31389629stock 8 9 m31389629bounds m31389629forest m31389629links
def m31389629node := nodeAt 31389629 9703585 m31389629stock 8 9 m31389629bounds m31389629forest m31389629links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389629roots_0 : treeBlock 0 256 m31389629root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389629roots_256 : treeBlock 256 256 m31389629root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389629roots : treeBlock 0 512 m31389629root = true := (@treeBlock_merge 0 256 256 m31389629root m31389629roots_0 m31389629roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389629nodes_0 : treeBlock 0 9 m31389629node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389629nodes : treeBlock 0 9 m31389629node = true := m31389629nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m31389629lower : Lower 31389629 m31389629stock 9703585 9 :=
  checkedBound (bounds := m31389629bounds) (count := 9) (fuel := 8) (forest := m31389629forest) (links := m31389629links)
    (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m14071213lower) m31389600lower) (by decide +kernel) m31389629roots m31389629nodes
def m29224827stock : List Nat := [27, 864, 27648, 884736, 1082401, 2164802, 8659208, 17318416, 28311552]
def m29224827fact : Nat × List Nat × Nat × Nat := (29224827, m29224827stock, 9, 9701411)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29224827lower : Lower 29224827 m29224827stock 9701411 9 := by
  apply lowerRelabelMasked (fun i : Fin 25 => Fin.ofNat 25 (unpack (packDigits [0x128830880941845, 0xbd4549ca027b9ab, 0x18]) 5 i.val)) m31389629lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m33554431stock : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def m33554431fact : Nat × List Nat × Nat × Nat := (33554431, m33554431stock, 11, 9705635)
def m33554431bounds : BoundsList := [m32538623fact, m16236015fact, m33554400fact, m33553439fact, m33522687fact, m1048575fact, m31389629fact, m29224827fact]
def m33554431forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 76 then (if Nat.blt i 38 then (unpack (packDigits [0xa008080022f700, 0x520800804008018, 0x504194820c50100, 0x8218a410c400833, 0xd26a0892c0431a, 0x63140301a078048, 0x4a0098cd80c66a0, 0x9040cc6a0662003, 0x820693503496019, 0xc0262081b0e00d2, 0xe8cd4746283a31, 0x7526a3a92c1d31b, 0x4c411d61c0ea504, 0x63c0]) 21 i) else (unpack (packDigits [0x8a408c400434026, 0x840464102320149, 0x2026261618d0b0c, 0x813104098700494, 0x5e9a04f4402626, 0xc3143618e1a8cd0, 0x31a9b1880d866a6, 0xe0d926c6c64136, 0x807e31e356209b3, 0x4231a9a9880d46, 0x229908d4c826a64, 0xd52586ac4c4549a, 0xac42354a69aa504, 0x1e886]) 21 (i - 38))) else (if Nat.blt i 114 then (unpack (packDigits [0x88138c5002f4d35, 0x829c94c4f326279, 0x24e62629253148c, 0x2aa53155268aa94, 0x64684b294c4e7a6, 0x2c38594a12ca4d9, 0x7a62fb10939e88b, 0x50984084c2c4c4e, 0x889cf446161c30a, 0xc6831500bd3539e, 0x343131a5298d264, 0xb925802f586862c, 0x29350162c372561, 0x1280e]) 21 (i - 76)) else (unpack (packDigits [0xd61c5898e694c71, 0x98ee94c764a080b, 0x87a4a680b161d92, 0x3ea53805eb0f4c5, 0xf5e98fc94c7e4a0, 0x6c407d49a40a561, 0x7ac3eb161f5e990, 0x1621d8810ec4e01, 0x9d16c580192c43b, 0x48b62745b10a2c6, 0x48bd38064a116f4, 0x4c09d26f580192c, 0x3250937a249b13a, 0x4964064a00]) 21 (i - 114)))) i; (w &&& 255, w >>> 8)
def m33554431links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 77 then (if Nat.blt i 38 then (unpack (packDigits [0xaa0ee843403e001, 0x3401a00d006802, 0x6803401a00d0068, 0x446a03501a08d00, 0x8e046e23701b08d, 0xe88f047623a11c8, 0x25092448123e21, 0x4e126893049624b, 0x9e2]) 13 i) else (unpack (packDigits [0x502a094c4a42502, 0x45b12d8160caa65, 0xc846223011788b8, 0x4fe276934e998c, 0xa101062821408a0, 0x48a2050c4851420, 0x471a2cd1608a14, 0x9624a1248922291, 0x2689304]) 13 (i - 38))) else (if Nat.blt i 115 then (unpack (packDigits [0xd05682a513f49c3, 0xb145882c415a8a, 0x7a0b585a82d416a, 0x517a0bd05e82f41, 0x3241920c186082f, 0x8ab351928c90648, 0x16d0b681b40d646, 0xe047003801b88db, 0x1c80]) 13 (i - 77)) else (unpack (packDigits [0xb273a3985cc0e42, 0x4f52773bb45da0e, 0x61030801be5dee, 0xa10105382840ca, 0x454a2830e685242, 0x40c98a4a319c8b9, 0xc9894ada5432919, 0x421a08d0067e333, 0x521a86b]) 13 (i - 115)))) (fun i : Nat => if Nat.blt i 167 then (if Nat.blt i 83 then (if Nat.blt i 41 then (unpack (packDigits [0xa0cd004080002f7, 0x5258ce62a4d3141, 0x94d754a0b824d5b, 0x2c433139f129cf2, 0x4249eb120f4e8a6, 0x8040289892ccbc9, 0x27310128c787063, 0x59908a8c8250629, 0x18825ec382e4a11, 0xf4d327a218b134c, 0x8a0700480c02066, 0x804866c22335101, 0x82c6411531a8a18, 0x194a08c24d45d25, 0x34c38]) 21 i) else (unpack (packDigits [0x280a41001036c41, 0x66a0e3290618a0, 0x6350a3148498802, 0x1a06a4d43125816, 0x404d2801e0100f0, 0x10010070080300, 0xb0080500402402, 0x98cd03402018010, 0x866a3a3140300e0, 0x935204960f98d87, 0x2091b0e08928242, 0x701403808010246, 0x81601c0a00e0480, 0xe0140680703003, 0x3c0384c340]) 21 (i - 41))) else (if Nat.blt i 125 then (unpack (packDigits [0x880a0a4c802001c, 0x8038526282618e0, 0x1c2d6261618d04, 0x141618d07c63826, 0x70600504031c170, 0x4431c19014108c, 0x1b014118c706805, 0x100d0b4c804831c, 0xc407c31e3518e0, 0x64243320a098d50, 0xa6a425051d25888, 0x352de8894c42494, 0xa6c31403014263d, 0x3931a9c1880dc66, 0xed26c74641]) 21 (i - 83)) else (unpack (packDigits [0x20070f588278c38, 0xc0500c01c050140, 0x280c0140400a01, 0x141f8d00380681a, 0xd108c80200280f0, 0x846343f18e0880, 0x4662622a4d04805, 0xc0c705005026028, 0x80687231c1501a1, 0x6343b18e1d0c705, 0x1a1e0c70680688a, 0xd118c807a31c1b0, 0x29c620351940e00, 0x584a62a250944c8, 0x181898bcc42]) 21 (i - 125)))) else (if Nat.blt i 250 then (if Nat.blt i 208 then (unpack (packDigits [0xe80a199e9acaf44, 0x12989e64c3618e0, 0x94c371940f00d14, 0x9a0f80a14d898a4, 0x95de98ac94c554, 0xca46354f3102c8d, 0x5c61c2da5096926, 0xd8ca175e88aec41, 0xde98b494c5549a1, 0x635503103081097, 0x1c3125095926ca6, 0xd191e88bec41636, 0x8b894c3c1941180, 0x3d1941200d18d89, 0xae94c]) 21 (i - 167)) else (unpack (packDigits [0xf0cd094080bec4c, 0x1eb0d6c58683261, 0x94c3f1941300d1b, 0x20349901a9898d2, 0x61006504e0346a3, 0x500406f62c3725, 0x747ac392531c528, 0x9a501cd89852034, 0x9298e29344119a3, 0x94c421943c3161d, 0x9a150101dd280ee, 0x1c9268d0628431, 0xf6f587a62c3b25, 0x6a3143ba4d1a4c5, 0xac068e6934]) 21 (i - 208))) else (if Nat.blt i 292 then (unpack (packDigits [0x2561f528088328, 0x5eb108c58826204, 0xf4c7e4a61600a21, 0x943fb13205268fe, 0xd20de990294c451, 0x5a034836263f24, 0x836263fa5311865, 0xea50150c505c034, 0x64b110c58876203, 0x934563142a98a22, 0xa73fa5015cc50fc, 0xb1acc54b06288b1, 0x4f49417849ab724, 0x8d62746310a0128, 0x225e9b1cf44]) 21 (i - 250)) else (unpack (packDigits [0xd18a1646391f250, 0xc50b66288149a2, 0x6284a19a2e98d17, 0x2c43b10209280bc, 0x17cc51232588c6, 0x4c06289302741a5, 0x7449ab7a4b1b0c5, 0x4310a11284f6941, 0x5e9b2af44946274, 0x6286118e4b49424, 0x203218d18cc50c4, 0x6194c5096334320, 0x866040957ac4731, 0x854a63318a13066, 0x245eb112c58]) 21 (i - 292))))) 4 13 5
def m33554431root := rootAt 33554431 9705635 m33554431stock 10 153 m33554431bounds m33554431forest m33554431links
def m33554431node := nodeAt 33554431 9705635 m33554431stock 10 153 m33554431bounds m33554431forest m33554431links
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
theorem m33554431nodes_0 : treeBlock 0 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_9 : treeBlock 9 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_19 : treeBlock 19 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_28 : treeBlock 28 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_38 : treeBlock 38 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_47 : treeBlock 47 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_57 : treeBlock 57 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_66 : treeBlock 66 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_76 : treeBlock 76 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_85 : treeBlock 85 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_95 : treeBlock 95 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_104 : treeBlock 104 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_114 : treeBlock 114 9 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_123 : treeBlock 123 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_133 : treeBlock 133 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes_143 : treeBlock 143 10 m33554431node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431nodes : treeBlock 0 153 m33554431node = true := (@treeBlock_merge 0 76 77 m33554431node (@treeBlock_merge 0 38 38 m33554431node (@treeBlock_merge 0 19 19 m33554431node (@treeBlock_merge 0 9 10 m33554431node m33554431nodes_0 m33554431nodes_9) (@treeBlock_merge 19 9 10 m33554431node m33554431nodes_19 m33554431nodes_28)) (@treeBlock_merge 38 19 19 m33554431node (@treeBlock_merge 38 9 10 m33554431node m33554431nodes_38 m33554431nodes_47) (@treeBlock_merge 57 9 10 m33554431node m33554431nodes_57 m33554431nodes_66))) (@treeBlock_merge 76 38 39 m33554431node (@treeBlock_merge 76 19 19 m33554431node (@treeBlock_merge 76 9 10 m33554431node m33554431nodes_76 m33554431nodes_85) (@treeBlock_merge 95 9 10 m33554431node m33554431nodes_95 m33554431nodes_104)) (@treeBlock_merge 114 19 20 m33554431node (@treeBlock_merge 114 9 10 m33554431node m33554431nodes_114 m33554431nodes_123) (@treeBlock_merge 133 10 10 m33554431node m33554431nodes_133 m33554431nodes_143))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33554431lower : Lower 33554431 m33554431stock 9705635 11 :=
  checkedBound (bounds := m33554431bounds) (count := 153) (fuel := 10) (forest := m33554431forest) (links := m33554431links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m29224827lower) m31389629lower) m1048575lower) m33522687lower) m33553439lower) m33554400lower) m16236015lower) m32538623lower) (by decide +kernel) m33554431roots m33554431nodes

end PEqualNP.Outside.V_meta_123639__k11

open PEqualNP.Outside.V_meta_123639__k11 in
theorem PEqualNP.Outside.V_meta_123639__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9705635 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9705635 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  constructor
  ·
    refine ⟨{ gates := [
      ⟨.or, [0, 7]⟩,
      ⟨.or, [1, 6]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.or, [12, 11]⟩,
      ⟨.or, [11, 4]⟩,
      ⟨.and, [12, 15]⟩,
      ⟨.or, [16, 10]⟩,
      ⟨.and, [14, 17]⟩,
      ⟨.and, [8, 13]⟩,
      ⟨.or, [18, 19]⟩], output := 20 }, ?_, by decide, by decide, by decide +kernel⟩
    simp [PEqualNP.MetaComplexity.FanInTwo]
  ·
    intro C hfan _ hrep
    by_contra! hsmall
    let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000,
      0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
    let goal : BitVec 25 := 9705635
    have checked : Lower (fullMask 25) (raw.map BitVec.toNat) goal.toNat 11 := by
      apply promiseLowerStock (stock := m33554431stock) (by decide +kernel)
      exact m33554431lower
    exact promiseLower raw goal (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9705635 (5*i.val+j.val))
      (by decide +kernel) (by decide +kernel) checked (by decide : 10 < 11)
      ⟨C, hfan, (by omega), hrep⟩
