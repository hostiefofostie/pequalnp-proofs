import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124563__k15

def packDigits (digits : List Nat) : Nat :=
  digits.foldr (fun digit rest => digit ||| (rest <<< 60)) 0

abbrev Forest := Nat → Nat × Nat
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
abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool
def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])
def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def childState (mask token : Nat) (state : RowState) : Option RowState :=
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
abbrev Bound := Nat × List Word × Nat × Word
def stockWord (mask : Nat) (stock : List Word) (needed : List Word) (word : Word) : List Word :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def recipeStart (mask : Nat) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []
def recipeClosure (mask : Nat) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start
def recipeNeeded (mask : Nat) (stock words : List Word) (history : List (Word × Word × Word)) :
    List Word :=
  recipeClosure mask stock history (recipeStart mask stock words)
def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words
def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w
def recipeGate (mask : Nat) (bank : List Word) (w a b : Word) : Bool :=
  availableB mask bank a &&
    (availableB mask bank b && (w == a &&& b || w == a ||| b))
def replayRecipes (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank
def boundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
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
def knownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds
def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws
def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length
def Known (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩
theorem extendKnown {bound : Bound} {bounds : List Bound}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j
theorem buildsMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Word} {bank : List Word}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Word} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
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
    · rcases h.1 with ⟨a, b, ha, hb, eq | eq⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
theorem lowerMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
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
theorem buildsWeaken {mask : Nat} {small big values : List Word}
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
def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask
def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b
theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Word}
def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact binary ha hb hab hf tail (ih tail)
theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem liveZero {k t S} (h : LiveWord mask target k t S) : t = 0 := by
  induction h using LiveWord.ind with
  | stop hp => rfl
  | binary ha hb hab hf _ ih => exact ih
theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w
def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b
theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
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
      rcases hz with hr | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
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
theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw
theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, b, ha, hb, ea | ea⟩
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
def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b
theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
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
theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact classifyBinary all false ha hb
  · subst out; exact classifyBinary all true ha hb
theorem extractWordLive {roots values : List Word}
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
theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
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
theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]
theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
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
def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w
theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]
theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h
theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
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
def WordViable (mask : Nat) (target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset
def HasChild (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4) ∧
    childState mask (gateToken a b op keep) state = some child
theorem binaryProgress {mask fuel k t : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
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
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail
theorem wordProgress {mask : Nat} {target : Word} {state : RowState}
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
    rcases live with ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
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
theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem rootToken (base : List Word) (S : Finset Word) :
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
theorem liveAgrees {i j k t : Nat} {S : Finset Word}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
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
theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))
theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩
abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m
def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m
theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]
theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]
theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..
theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]
theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]
def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))
theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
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
      refine ⟨n+1,by omega,Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto
theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]
theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  exact ⟨a, b, h.1, h.2.1, h.2.2⟩
theorem replayRecipesBuilds (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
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
theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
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
theorem buildsAppend {mask : Nat} {roots first second : List Word}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Word) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right
theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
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
    rcases h with h | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · apply add (w := binWord d a b) ?_ h
      exact ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩
theorem boundClosesSound {state : RowState} {bound : Bound}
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
theorem knownClosesSound {bounds : List Bound} {state : RowState}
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
abbrev PointWire (rows : Nat) := Fin rows → Bool
def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat
def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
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
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]
theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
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
    {oldMask newMask : Nat} {bank roots : List Word} {src dst : Word} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]
theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i
theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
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
theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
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
theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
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
abbrev Witness := Word × Nat × Nat
def witnessWord (w : Witness) : Word := w.1
def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
theorem essentialRequired {stock : List Word} {entry : Witness} {S : Finset Word} {k t : Nat}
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
def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal
abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep
def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]
theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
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
theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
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
def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w
theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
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
theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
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
theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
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
theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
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
def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws
theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
abbrev RowChart := { rows : List Nat // rows.length = 24 }
def chartRow (chart : RowChart) (i : Nat) : Nat :=
  chart.val.getD i 0
def chartBits (w : Word) (rows : List Nat) : Word :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem chartBitsBit (w : Word) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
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
def chartWord (chart : RowChart) (w : Word) : Word := chartBits w chart.val
def ChartOK (goal : Word) (chart : RowChart) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)
def chartCheck (goal : Word) (chart : Option RowChart) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)
theorem chartOfCheck {goal : Word} {chart : Option RowChart}
    (ok : chartCheck goal chart = true) (c : RowChart) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok
theorem chartWordBit (chart : RowChart) (w : Word) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)
theorem chartPos {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩
theorem chartNeg {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩
theorem chartRectangles {goal : Word} {chart : RowChart} {ws : List Word}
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
theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Word).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)
def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl
def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]
def dagBoundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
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
theorem dagBoundClosesEq (target : Word) (state : RowState) (bound : Bound) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]
def dagKnownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds
theorem dagKnownClosesEq (target : Word) (bounds : List Bound) (state : RowState) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]
abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink
def dagAllowedRoot (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))
def dagTrace (mask : Word) (stock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i
def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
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
def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws
theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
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
theorem dagPartitionLive {mask goal : Word} {ws : List Word} {k t : Nat} {directed : Bool}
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
abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word
def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use
theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]
def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use
theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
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
def dagLocal (mask goal : Word) (chart : Option RowChart)
    (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 || !dagPartition true ws goal (mask ^^^ goal) || cut state ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false)))
def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1
def dagKept (ws : List Word) (op keep x y : Nat) : List Word :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
def dagGateWord (mask op x y : Word) : Word :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def dagDirectChild (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)
theorem dagDirectChildEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl
def dagCheckChildren (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
    treeBlock 0 n (fun a =>
      treeBlock (a+1) (n-(a+1)) (fun b =>
        treeBlock 0 2 (fun op =>
          dagForceWord (state.2.1.getD a 0) (fun x =>
            dagForceWord (state.2.1.getD b 0) (fun y =>
              dagForceWord (dagGateWord mask op x y) (fun out =>
                treeBlock 0 4 (fun keep =>
                  let token := gateToken a b op keep
                  if dagTooWide n state.1 token then true else
                    match dagDirectChild mask state a b op keep x y out with
                    | none => true
                    | some (fuel,ws,history) => dagForceWords ws (fun forced =>
                        let child := (fuel,forced,history)
                        reference token child || dagLocal mask goal chart cut child))))))))
def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def dagCheckNode (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (links : DagLinks)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))
def dagCheckRoots (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (stock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state
theorem dagLocalOpen {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {state : RowState}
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
  · have dir := dagPartitionLive (directed := true) masked live (fun _ => liveZero live)
    simp [dagLocal, fit, hz, tight, dir, noCut]
theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]
theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]
theorem dagWideChild {mask token : Nat} {state child : RowState}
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
theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)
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
  obtain ⟨ab,hb,hop,hk⟩ := legal
  · have atB := treeBlock_at atA (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,openChild,Bool.or_false] using atKeep
theorem childStateData {mask token : Nat} {state child : RowState}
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
  have mx : Masked mask x := maskedAvailable masked (read _)
  have my : Masked mask y := maskedAvailable masked (read _)
  have hm : Masked mask z := by
    unfold z
    unfold Masked at mx my ⊢
    split
    · rw [Nat.land_assoc, my]
    split <;>
    · apply Nat.eq_of_testBit_eq
      intro i
      have bitA := congrArg (fun n : Nat => n.testBit i) mx
      have bitB := congrArg (fun n : Nat => n.testBit i) my
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at bitA bitB ⊢
      cases hm : mask.testBit i <;> simp_all
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other
def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w
abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)
def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray
def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal
def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)
theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok
theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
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
theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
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
theorem dagAllNodes {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {cut : CutCheck} {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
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
    let s : RowState := (remaining, words, history)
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
theorem lowerDag {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    {bounds : List Bound} {witnesses : List Witness}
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
  have cutOpen (s : RowState) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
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
    DagLinks := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option DagLink) (fun _ _ => none)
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
theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem suppliesOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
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
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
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
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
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
theorem promLower (raw : List (BitVec 36)) (goal : BitVec 36) (min : Nat) (A : Fin 6 → Fin 6 → Bool)
    (hRaw : ∀ u v : Fin 6, raw.map (fun w => w.getLsbD (6 * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ u v : Fin 6, goal.getLsbD (6 * u.val + v.val) = A u v)
    (claim : Lower (fullMask 36) (raw.map BitVec.toNat) goal.toNat min)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hrep : PEqualNP.Represents.Represents A C) : min ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hm
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let u : Fin 6 := ⟨j / 6, by omega⟩
    let v : Fin 6 := ⟨j % 6, by omega⟩
    have e : 6 * u.val + v.val = j := by
      show 6 * (j / 6) + j % 6 = j
      omega
    have hbank := hRaw u v
    rw [e] at hbank
    have hfg := hGoal u v
    rw [e] at hfg
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj : (C.wires (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v := hrep u v
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask 36) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length = C.size := rfl
  omega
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
theorem inheritedLower {mask cut goal target low : Nat} {stock other : List Nat}
    (submask : mask &&& cut = cut) (same : goal &&& cut = target)
    (supply : stock.all (fun w => availableB cut other (w &&& cut)) = true)
    (proved : Lower cut other target low) : Lower mask stock goal low := by
  apply lowerMap (fun w => w &&& cut) (by simp) submask
    (fun a => by change (mask ^^^ a) &&& cut = _; rw [Nat.and_xor_distrib_right, submask])
    (fun a b => by change (a &&& b) &&& cut = _; simp [Nat.and_assoc, Nat.and_left_comm, Nat.and_comm])
    (fun a b => Nat.and_or_distrib_right a b cut) (suppliesOfCheck supply)
  rwa [same]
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
abbrev MoveCertificate := List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))
def rootAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (moves : MoveTable) (chart : Option RowChart) (links : LinksFn) (token : Nat) : Bool :=
  let state := rootState stock fuel token
  dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state
def nodeAt (mask goal : Nat) (stock : List Nat) (fuel count : Nat) (bounds : BoundsList)
    (forest : ForestFn) (moves : MoveTable) (chart : Option RowChart) (links : LinksFn) : Nat → Bool :=
  dagCheckNode mask goal chart (dagKnownCloses goal bounds) count
    (dagTrace mask stock fuel forest) moves links (0,0) (fun _ => [])
def inputsOK (mask goal : Nat) (stock : List Nat) (bounds : BoundsList) : Bool :=
  (mask &&& fullMask 36 == mask) && (goal &&& mask == goal) &&
    (goal != 0 && goal != mask) && stock.all (fun w => w &&& mask == w) &&
    decide stock.Nodup && bounds.all (fun b => mask &&& b.1 == b.1)
theorem checkedBound {mask goal fuel count : Nat} {stock : List Nat} {bounds : BoundsList}
    {forest : ForestFn} {moves : MoveTable} {chart : Option RowChart} {links : LinksFn} (known : Known bounds)
    (autoOK : DagMovesOK mask goal 36 moves) (chartOK : chartCheck goal chart = true)
    (ok : inputsOK mask goal stock bounds = true)
    (roots : treeBlock 0 (2^stock.length) (rootAt mask goal stock fuel count bounds forest moves chart links) = true)
    (nodes : treeBlock 0 count (nodeAt mask goal stock fuel count bounds forest moves chart links) = true) :
    Lower mask stock goal (fuel+1) := by
  simp only [inputsOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hm,hg⟩,proper⟩,hs⟩,nd⟩,sub⟩ := ok
  apply lowerDag (width := 36) (chart := chart) (moves := moves) (witnesses := [])
    (sample := (0,0)) (tags := fun _ => []) (forest := forest) (links := links)
    hm hg proper (chartOfCheck chartOK) autoOK (stockMaskedOfCheck hs) nd
    (by rfl) known (fun b hb => beq_iff_eq.mp (List.all_eq_true.mp sub b hb)) _ nodes
  exact roots

def m54525952050stock : List Nat := [50, 838860800, 2181038082, 17448304656, 34896609312, 53687091200]
def m54525952050fact : Nat × List Nat × Nat × Nat := (54525952050, m54525952050stock, 6, 17213423650)
def m54525952050bounds : BoundsList := []
def m54525952050forest : ForestFn := fun i => decodeNode 3 15 (packDigits [0x934466880a081f8, 0x630e6684cd29941, 0x188064f0b201]) i
def m54525952050links : LinksFn := dagLookupLinks (packDigits [0x8a3424c890e8701, 0xe3a6d5]) (packDigits [0x9a10ca02050003f, 0x2b1013278864031, 0x8c0a6683934119a, 0xe668531c100e1d, 0xc0a]) 7 3 12 4 1 4
def m54525952050root := rootAt 54525952050 17213423650 m54525952050stock 5 11 m54525952050bounds m54525952050forest #[] none m54525952050links
def m54525952050node := nodeAt 54525952050 17213423650 m54525952050stock 5 11 m54525952050bounds m54525952050forest #[] none m54525952050links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54525952050roots_0 : treeBlock 0 64 m54525952050root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54525952050roots : treeBlock 0 64 m54525952050root = true := m54525952050roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54525952050nodes_0 : treeBlock 0 11 m54525952050node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54525952050nodes : treeBlock 0 11 m54525952050node = true := m54525952050nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54525952050lower : Lower 54525952050 m54525952050stock 17213423650 6 :=
  checkedBound (bounds := m54525952050bounds) (count := 11) (fuel := 5) (forest := m54525952050forest) (moves := #[]) (chart := none) (links := m54525952050links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m54525952050roots m54525952050nodes
def m63250104378stock : List Nat := [58, 973078528, 2181038082, 8724152328, 17448304656, 34896609312, 62277025792]
def m63250104378fact : Nat × List Nat × Nat × Nat := (63250104378, m63250104378stock, 7, 17347641378)
def m63250104378bounds : BoundsList := [m54525952050fact]
def m63250104378forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m63250104378links : LinksFn := fun _ _ => none
def m63250104378root := rootAt 63250104378 17347641378 m63250104378stock 6 0 m63250104378bounds m63250104378forest #[] none m63250104378links
def m63250104378node := nodeAt 63250104378 17347641378 m63250104378stock 6 0 m63250104378bounds m63250104378forest #[] none m63250104378links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63250104378roots_0 : treeBlock 0 128 m63250104378root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63250104378roots : treeBlock 0 128 m63250104378root = true := m63250104378roots_0
theorem m63250104378nodes : treeBlock 0 0 m63250104378node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63250104378lower : Lower 63250104378 m63250104378stock 17347641378 7 :=
  checkedBound (bounds := m63250104378bounds) (count := 0) (fuel := 6) (forest := m63250104378forest) (moves := #[]) (chart := none) (links := m63250104378links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m54525952050lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m63250104378roots m63250104378nodes
def m54539059250stock : List Nat := [50, 13107200, 838860800, 2181562370, 17452498960, 34904997920, 53687091200]
def m54539059250fact : Nat × List Nat × Nat × Nat := (54539059250, m54539059250stock, 7, 17213947938)
def m54539059250bounds : BoundsList := [m54525952050fact]
def m54539059250forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m54539059250links : LinksFn := fun _ _ => none
def m54539059250root := rootAt 54539059250 17213947938 m54539059250stock 6 0 m54539059250bounds m54539059250forest #[] none m54539059250links
def m54539059250node := nodeAt 54539059250 17213947938 m54539059250stock 6 0 m54539059250bounds m54539059250forest #[] none m54539059250links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54539059250roots_0 : treeBlock 0 128 m54539059250root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54539059250roots : treeBlock 0 128 m54539059250root = true := m54539059250roots_0
theorem m54539059250nodes : treeBlock 0 0 m54539059250node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54539059250lower : Lower 54539059250 m54539059250stock 17213947938 7 :=
  checkedBound (bounds := m54539059250bounds) (count := 0) (fuel := 6) (forest := m54539059250forest) (moves := #[]) (chart := none) (links := m54539059250links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m54525952050lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m54539059250roots m54539059250nodes
def m45801799722stock : List Nat := [42, 704643072, 2181038082, 8724152328, 34896609312, 45097156608]
def m45801799722fact : Nat × List Nat × Nat × Nat := (45801799722, m45801799722stock, 5, 167772194)
def m45801799722bounds : BoundsList := []
def m45801799722forest : ForestFn := fun i => decodeNode 2 12 0xcd10a20a107c i
def m45801799722links : LinksFn := dagLookupLinks 0x11834c1 0x81c4143cd085001f 5 2 10 2 1 3
def m45801799722root := rootAt 45801799722 167772194 m45801799722stock 4 4 m45801799722bounds m45801799722forest #[] none m45801799722links
def m45801799722node := nodeAt 45801799722 167772194 m45801799722stock 4 4 m45801799722bounds m45801799722forest #[] none m45801799722links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45801799722roots_0 : treeBlock 0 64 m45801799722root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45801799722roots : treeBlock 0 64 m45801799722root = true := m45801799722roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45801799722nodes_0 : treeBlock 0 4 m45801799722node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45801799722nodes : treeBlock 0 4 m45801799722node = true := m45801799722nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45801799722lower : Lower 45801799722 m45801799722stock 167772194 5 :=
  checkedBound (bounds := m45801799722bounds) (count := 4) (fuel := 4) (forest := m45801799722forest) (moves := #[]) (chart := none) (links := m45801799722links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m45801799722roots m45801799722nodes
def m45812809728stock : List Nat := [11010048, 704643072, 2181562368, 8726249472, 34904997888, 45097156608]
def m45812809728fact : Nat × List Nat × Nat × Nat := (45812809728, m45812809728stock, 4, 168296448)
def m45812809728bounds : BoundsList := []
def m45812809728forest : ForestFn := fun i => decodeNode 1 7 0x289e i
def m45812809728links : LinksFn := dagLookupLinks 0x119 0x680f 3 1 6 1 1 2
def m45812809728root := rootAt 45812809728 168296448 m45812809728stock 3 2 m45812809728bounds m45812809728forest #[] none m45812809728links
def m45812809728node := nodeAt 45812809728 168296448 m45812809728stock 3 2 m45812809728bounds m45812809728forest #[] none m45812809728links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809728roots_0 : treeBlock 0 64 m45812809728root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809728roots : treeBlock 0 64 m45812809728root = true := m45812809728roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809728nodes_0 : treeBlock 0 2 m45812809728node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809728nodes : treeBlock 0 2 m45812809728node = true := m45812809728nodes_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809728lower : Lower 45812809728 m45812809728stock 168296448 4 :=
  checkedBound (bounds := m45812809728bounds) (count := 2) (fuel := 3) (forest := m45812809728forest) (moves := #[]) (chart := none) (links := m45812809728links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m45812809728roots m45812809728nodes
def m45108166698stock : List Nat := [42, 11010048, 2148007938, 8592031752, 34368127008, 45097156608]
def m45108166698fact : Nat × List Nat × Nat × Nat := (45108166698, m45108166698stock, 4, 524322)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45108166698lower : Lower 45108166698 m45108166698stock 524322 4 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x0, 0x4c0000000000000, 0xc01400405405c0, 0x8408c07c0]) 6 i.val)) m45812809728lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m45812809770stock : List Nat := [42, 11010048, 704643072, 2181562370, 8726249480, 34904997920, 45097156608]
def m45812809770fact : Nat × List Nat × Nat × Nat := (45812809770, m45812809770stock, 7, 168296482)
def m45812809770bounds : BoundsList := [m45801799722fact, m45812809728fact, m45108166698fact]
def m45812809770forest : ForestFn := fun i => decodeNode 6 18 (packDigits [0xc0d02011040fc0, 0xd0164008cd02334, 0x2a1c0d080121c0, 0x1c0a0c0361c0d0a, 0xd873351c0a8e334, 0x3404c0d416351cc, 0x5c0a16036059013, 0x1a31e04d016034, 0x33574cd0164068d, 0x4d020336058d5d, 0xd24342058a62340, 0x62998cda664004c, 0xae4d41642059041, 0xd2e07f025041940, 0xc40c4cd2e334bc0, 0xb9902e940ccd02e, 0xf4cbb132e94c]) i
def m45812809770links : LinksFn := dagLookupLinks (packDigits [0x14026240c17002, 0x744e81c12ae504a, 0x14207c8f81e13c0, 0x38a704688c110a1, 0x2b0d58ab0542a09, 0x32660cc181b005e, 0xdd8b92720d8da8b, 0x4720a22440862f1, 0xd80ae341e69cd09, 0xc2d0da0b23642c0, 0x5c1b636]) (packDigits [0x804045683f8003f, 0x78a81b120350c06, 0xa01f3363866864c, 0x6414ac808cd0909, 0x9282aa4d54b2128, 0x15900219a020345, 0x838090302806668, 0xa8d3341606c240a, 0x3422c6a40cd8799, 0x3c300a0501a080, 0xa040080e02a14, 0x99a004334040203, 0x160280602051900, 0x42e0385c0d0c1a0, 0x506d900d1a00703, 0x8d4e99a84029100, 0x80e203402c05079, 0x26293666a4c0a4b, 0x1803890cd058142, 0x4500a4681405011, 0xa5319b2032a3005, 0x8e0f0341c0389d8, 0x283668074cd0d1, 0xec8088d01219a10, 0x78cd0881a2b9404, 0x1819a2e03457268, 0x63594c68c80c8d0, 0x405e668dfd31b62, 0x668bc0a19ca031c, 0x3133466]) 11 4 12 6 1 5
def m45812809770root := rootAt 45812809770 168296482 m45812809770stock 6 56 m45812809770bounds m45812809770forest #[] none m45812809770links
def m45812809770node := nodeAt 45812809770 168296482 m45812809770stock 6 56 m45812809770bounds m45812809770forest #[] none m45812809770links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770roots_0 : treeBlock 0 128 m45812809770root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770roots : treeBlock 0 128 m45812809770root = true := m45812809770roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes_0 : treeBlock 0 7 m45812809770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes_7 : treeBlock 7 7 m45812809770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes_14 : treeBlock 14 7 m45812809770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes_21 : treeBlock 21 7 m45812809770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes_28 : treeBlock 28 7 m45812809770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes_35 : treeBlock 35 7 m45812809770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes_42 : treeBlock 42 7 m45812809770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes_49 : treeBlock 49 7 m45812809770node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770nodes : treeBlock 0 56 m45812809770node = true := (@treeBlock_merge 0 28 28 m45812809770node (@treeBlock_merge 0 14 14 m45812809770node (@treeBlock_merge 0 7 7 m45812809770node m45812809770nodes_0 m45812809770nodes_7) (@treeBlock_merge 14 7 7 m45812809770node m45812809770nodes_14 m45812809770nodes_21)) (@treeBlock_merge 28 14 14 m45812809770node (@treeBlock_merge 28 7 7 m45812809770node m45812809770nodes_28 m45812809770nodes_35) (@treeBlock_merge 42 7 7 m45812809770node m45812809770nodes_42 m45812809770nodes_49)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812809770lower : Lower 45812809770 m45812809770stock 168296482 7 :=
  checkedBound (bounds := m45812809770bounds) (count := 56) (fuel := 6) (forest := m45812809770forest) (moves := #[]) (chart := none) (links := m45812809770links)
    (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m45108166698lower) m45812809728lower) m45801799722lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m45812809770roots m45812809770nodes
def m28360310810stock : List Nat := [26, 6815744, 436207616, 2181562370, 8726249480, 17452498960, 27917287424]
def m28360310810fact : Nat × List Nat × Nat × Nat := (28360310810, m28360310810stock, 7, 17348165634)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28360310810lower : Lower 28360310810 m28360310810stock 17348165634 7 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x6dc000640, 0x40000000000000, 0x5560004c00c4000, 0x8620007c0]) 6 i.val)) m54539059250lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m28360310784stock : List Nat := [6815744, 436207616, 2181562368, 8726249472, 17452498944, 27917287424]
def m28360310784fact : Nat × List Nat × Nat × Nat := (28360310784, m28360310784stock, 6, 17348165632)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28360310784lower : Lower 28360310784 m28360310784stock 17348165632 6 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x6dc000640, 0x0, 0x5560004c0000000, 0x8620007c0]) 6 i.val)) m54525952050lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m63265308672stock : List Nat := [15204352, 973078528, 2181562368, 8726249472, 17452498944, 34904997888, 62277025792]
def m63265308672fact : Nat × List Nat × Nat × Nat := (63265308672, m63265308672stock, 6, 17348165632)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308672lower : Lower 63265308672 m63265308672stock 17348165632 6 :=
  inheritedLower (cut := 28360310784) (by decide +kernel) (by decide +kernel) (by decide +kernel) m28360310784lower
def m62292230202stock : List Nat := [58, 15204352, 2148007938, 8592031752, 17184063504, 34368127008, 62277025792]
def m62292230202fact : Nat × List Nat × Nat × Nat := (62292230202, m62292230202stock, 6, 17180393506)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m62292230202lower : Lower 62292230202 m62292230202stock 17180393506 6 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x0, 0x4c0000000000000, 0xc41400405565c0, 0x8628c07c0]) 6 i.val)) m63265308672lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m53700198450stock : List Nat := [50, 13107200, 2148007938, 17184063504, 34368127008, 53687091200]
def m53700198450fact : Nat × List Nat × Nat × Nat := (53700198450, m53700198450stock, 6, 17180393506)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m53700198450lower : Lower 53700198450 m53700198450stock 17180393506 6 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x144000040, 0x0, 0x5d60004c0000000, 0x8e20007c0]) 6 i.val)) m54525952050lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m63265308730stock : List Nat := [58, 15204352, 973078528, 2181562370, 8726249480, 17452498960, 34904997920, 62277025792]
def m63265308730fact : Nat × List Nat × Nat × Nat := (63265308730, m63265308730stock, 9, 17348165666)
def m63265308730bounds : BoundsList := [m63250104378fact, m54539059250fact, m45812809770fact, m28360310810fact, m63265308672fact, m62292230202fact, m28360310784fact, m53700198450fact, m45801799722fact]
def m63265308730forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 81 then (if Nat.blt i 40 then (unpack (packDigits [0xa808068020ff00, 0x680a03402020018, 0x819a8280d4180, 0x58d00086820a34, 0x38c82043410b01b, 0x204001326811930, 0x1a0098cd4480502, 0xd04492602ac4013, 0x503293118620090, 0xc1c01b08b108486, 0xfa4f079e983834, 0x88c804262911194, 0x2f4c2132610b100, 0x7a613193098c822]) 21 i) else (unpack (packDigits [0x908a8c9822c3c28, 0x785ac422a49a159, 0x30327089934452, 0x19a538458806064, 0xd987a6af4c11620, 0x2334017a70898d0, 0x7a61d1930e8c827, 0xd38e5e987264d39, 0x3a82340401a000b, 0x9401a0a08d01086, 0xa0193114c808a62, 0x28c988064c48320, 0xa93e4a49a259909, 0x621250ca1340509, 0x64d40]) 21 (i - 40))) else (if Nat.blt i 122 then (unpack (packDigits [0x10148c80a464e40, 0x9c80c40554a7203, 0xd5919a2c0d3005e, 0x2e190168680b431, 0x7cc80b234159318, 0x6425918e3018c5, 0x4a63199318cc52b, 0x53961298b064d58, 0x98d43366932000a, 0xc6d31e361931a86, 0x381901bcc52d231, 0xcd298de64c6f320, 0xa64c75320b4a4f1, 0x3213c1931a5298e, 0x63c79]) 21 (i - 81)) else (unpack (packDigits [0x935a5884f093479, 0x80fc6407e327349, 0x88249ec0a531a58, 0x34b1021129cd262, 0x1c6850e64c017a7, 0x264d873264498a6, 0x4a646a5323126a0, 0x162312b118f4c8d, 0xb12694d0192c463, 0x80192c49b1624d2, 0x4bb1026129d2e95, 0x712b402959017a7, 0x2c58017a64e2532, 0x92c00bd32818b40, 0x125a01]) 21 (i - 122)))) i; (w &&& 255, w >>> 8)
def m63265308730links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 82 then (if Nat.blt i 41 then (unpack (packDigits [0xb0422500c0001, 0x610d803410b8c2e, 0x4400f103820e003, 0x84c312844621104, 0x847201b8866414a, 0xf047821d087401c, 0x20807e21f807e01, 0x1218c8602104821, 0x2424048e123808c, 0x9c326849]) 14 i) else (unpack (packDigits [0x22b00aa1290ca21, 0xc02e08b042c00ac, 0xc053000bc22f00b, 0xcda5350cd02328c, 0x8ee33b04ea1390, 0x4850c33ea4f813d, 0x478118345091404, 0x14a0d261480d1e1, 0x404d013024c012e, 0x13644d053]) 14 (i - 41))) else (if Nat.blt i 123 then (unpack (packDigits [0x508942050813e2, 0xc255114a5518946, 0x622588160158015, 0xd6c05b016a15989, 0x97635d057215b0, 0x68196260a98015f, 0x67919e067059a16, 0x16a8da816a01a61, 0xc36e85b816c8db0, 0x1c607089b]) 14 (i - 82)) else (unpack (packDigits [0x7409c847185c60, 0x42778dd457501d4, 0xf257b89ee07a0de, 0x60438085fe27f05, 0x9a28189861c582a, 0x49a4098f0a3638a, 0x9c92685988e5e29, 0x3a79688ba0127a3, 0x83af1ab44ab8ea8, 0x2d66b392c]) 14 (i - 123)))) (fun i : Nat => if Nat.blt i 184 then (if Nat.blt i 92 then (if Nat.blt i 46 then (unpack (packDigits [0x8010004068000ff, 0xc6987e3403819a0, 0x935863263419015, 0xaccb25624929b16, 0x6a798b13695a9a4, 0x54525aa192c4fb1, 0xa1a00200d00805, 0x181003cc9a1a641, 0x46820e3350501a0, 0x34081a00300d42, 0x14018078206680c, 0xa03068216036050, 0x1c64c0701a0300, 0xc1a00480d02005, 0xd80d8440501c640, 0x4c984a641203148, 0xa]) 21 i) else (unpack (packDigits [0x92538bcc9c5c64d, 0x866a6ef4e347a61, 0xc42176200b0d044, 0x980a31004c68034, 0xd45188026334154, 0x832328184988a0c, 0x1e49e0ebd307069, 0x1993084c803e328, 0x988044c40247a61, 0x628120141119008, 0xe13bd3098c9842, 0xf088c5028028130, 0x43802a150141430, 0x2b49a163108a8c8, 0xb00a0b527856634, 0xde984c640233140, 0x9]) 21 (i - 46))) else (if Nat.blt i 138 then (unpack (packDigits [0x81900c588060640, 0x406c2e028336201, 0xc3d273209218a47, 0x1a0f0100600506a, 0xa07c0503201c363, 0x866940313200d00, 0x3c3269c99044406, 0x900d0f9e9c7af4c, 0xc05076f4c3a3260, 0x6401601a0a00d04, 0x208b80d0ede9874, 0x10050340343b3, 0x88e64144314a00d, 0x5132728193524c9, 0x2807159e9ca894e, 0x8680863414118e8, 0x10]) 21 (i - 92)) else (unpack (packDigits [0x8d01086380c01c, 0x86688c64c453202, 0x64c453140380a10, 0x9f2519082003890, 0xa12d2689ec424c4, 0x966344e1942680, 0x46314218d002405, 0x9b10148c8090640, 0xcc80aac40523202, 0x6295819a2aa5014, 0xa733253194c9ac4, 0x174682b231d674, 0xb4340613212f19, 0x5a18e2e18c16cc8, 0xf98c56c66ab6640, 0xcc98b23346018e2, 0x18]) 21 (i - 138)))) else (if Nat.blt i 276 then (if Nat.blt i 230 then (unpack (packDigits [0xd8ca168650c894c, 0x1298c66285d19a2, 0x32864320af0ca19, 0x14ac0d01a466cc2, 0x35dcc98e86416e3, 0xd0094c7d3273e19, 0x6a1a642bd3a0d29, 0x68c71b0c78d664c, 0x4c98de640591a03, 0x33470320392531c, 0x9e3818d16c668b4, 0x31bcc50b8334734, 0xe0640764a63a99, 0x78321350ca9c0c8, 0xd24d1e4c78f6c42, 0x4c50ba3407a31a3, 0x1c]) 21 (i - 184)) else (unpack (packDigits [0xf1901c9298ea640, 0x8668d632a7f6203, 0x93d72320bb18d57, 0x142f8d01b066902, 0xd180668da31c823, 0x108c407e320308c, 0xa014422501fcc8, 0x418a61c68480334, 0x46681601c8a326c, 0x28421944499310, 0x204498a10c66818, 0x18869888340200, 0x11894c883263719, 0x9192c4831623d2b, 0x798d11466842034, 0xc511cf4c8d4a63, 0x1c]) 21 (i - 230))) else (if Nat.blt i 322 then (unpack (packDigits [0x30cd08c06844034, 0x4c80e2634631a02, 0x634641a0473d322, 0xa612010235280e4, 0xd0940801a0348e4, 0x8e8640471a01c8c, 0x9462c49a5623126, 0x300d0380512b258, 0x4c68903343a1941, 0x94c7631a46a531d, 0x9a1d8cd09c0811a, 0xd124668520348e4, 0x132f4e974a73b98, 0x78314250ca0a805, 0x58ca0ac05130c40, 0xc668580347a3142, 0x13]) 21 (i - 276)) else (unpack (packDigits [0x780d261280f6634, 0x680783342e0200, 0x64c7c320328d314, 0x2c49a5323d26914, 0xd0bc0692b258906, 0x93894c7d31a288c, 0x521941800a275e9, 0x98cd0c4068fc628, 0xc68cc3407f31a2, 0x34904a6ca25060, 0x1a338d015066864, 0xd281e993894c833, 0x1086345519a1980, 0x9149a9e8cd0d008, 0xf0cd0dc0812a94d, 0x52990a640561a01, 0x5031327]) 21 (i - 322))))) 5 13 6
def m63265308730root := rootAt 63265308730 17348165666 m63265308730stock 8 163 m63265308730bounds m63265308730forest #[] none m63265308730links
def m63265308730node := nodeAt 63265308730 17348165666 m63265308730stock 8 163 m63265308730bounds m63265308730forest #[] none m63265308730links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730roots_0 : treeBlock 0 256 m63265308730root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730roots : treeBlock 0 256 m63265308730root = true := m63265308730roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_0 : treeBlock 0 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_10 : treeBlock 10 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_20 : treeBlock 20 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_30 : treeBlock 30 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_40 : treeBlock 40 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_50 : treeBlock 50 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_60 : treeBlock 60 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_70 : treeBlock 70 11 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_81 : treeBlock 81 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_91 : treeBlock 91 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_101 : treeBlock 101 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_111 : treeBlock 111 11 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_122 : treeBlock 122 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_132 : treeBlock 132 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_142 : treeBlock 142 10 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes_152 : treeBlock 152 11 m63265308730node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730nodes : treeBlock 0 163 m63265308730node = true := (@treeBlock_merge 0 81 82 m63265308730node (@treeBlock_merge 0 40 41 m63265308730node (@treeBlock_merge 0 20 20 m63265308730node (@treeBlock_merge 0 10 10 m63265308730node m63265308730nodes_0 m63265308730nodes_10) (@treeBlock_merge 20 10 10 m63265308730node m63265308730nodes_20 m63265308730nodes_30)) (@treeBlock_merge 40 20 21 m63265308730node (@treeBlock_merge 40 10 10 m63265308730node m63265308730nodes_40 m63265308730nodes_50) (@treeBlock_merge 60 10 11 m63265308730node m63265308730nodes_60 m63265308730nodes_70))) (@treeBlock_merge 81 41 41 m63265308730node (@treeBlock_merge 81 20 21 m63265308730node (@treeBlock_merge 81 10 10 m63265308730node m63265308730nodes_81 m63265308730nodes_91) (@treeBlock_merge 101 10 11 m63265308730node m63265308730nodes_101 m63265308730nodes_111)) (@treeBlock_merge 122 20 21 m63265308730node (@treeBlock_merge 122 10 10 m63265308730node m63265308730nodes_122 m63265308730nodes_132) (@treeBlock_merge 142 10 11 m63265308730node m63265308730nodes_142 m63265308730nodes_152))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265308730lower : Lower 63265308730 m63265308730stock 17348165666 9 :=
  checkedBound (bounds := m63265308730bounds) (count := 163) (fuel := 8) (forest := m63265308730forest) (moves := #[]) (chart := none) (links := m63265308730links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m45801799722lower) m53700198450lower) m28360310784lower) m62292230202lower) m63265308672lower) m28360310810lower) m45812809770lower) m54539059250lower) m63250104378lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m63265308730roots m63265308730nodes
def m37590138915stock : List Nat := [35, 9175040, 1074003969, 2148007938, 34368127008, 37580963840]
def m37590138915fact : Nat × List Nat × Nat × Nat := (37590138915, m37590138915stock, 7, 1074528290)
def m37590138915bounds : BoundsList := []
def m37590138915forest : ForestFn := fun i => decodeNode 7 19 (packDigits [0x605008070081f80, 0xc0a0200e040250, 0x48148262906652, 0x50293412c68240d, 0x250406a098d0681, 0x50418a08808103, 0xa4d0801a1062826, 0xb994170102e6620, 0x1b63436c5208cd0, 0x504c54798d0149a, 0x68098a10b1b0263, 0xca1200824325472, 0x80e819360526a08, 0x1c4053280a4cd14, 0x5b280b40d1680f0, 0x8c8071881881c40, 0x18c9a340346326, 0x98b833403880c41, 0x63570668e4ca1c9, 0xe66a04cc1ec9ab8, 0x7101fca03f3407, 0x229a0819408666c, 0xa4731c8ec7a058f, 0x309726a059023b1, 0x8812e5025c9a4c0, 0x65040c9b5094003, 0xe2001934a72840, 0x188407104]) i
def m37590138915links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 44 then (unpack (packDigits [0x221e188b4060001, 0x646023011808c04, 0x9824c026013008c, 0xb425242711380, 0x1808bc25e02e097, 0x911c04dc26c1322, 0x33e01d8cec07603, 0x8a2421a1010427c, 0x48901470a3811c0, 0x4d0a6812]) 13 i) else (unpack (packDigits [0x6053029053889c0, 0x2b625a0ac094caa, 0xa46c66601af0974, 0x81bc4dc16d0b605, 0x3c05dc2ea271238, 0x12c005f08f61791, 0x18c2450a2050c28, 0x286930c88a44120, 0xcb441a014e12685, 0xaa1540a8]) 13 (i - 44))) (fun i : Nat => if Nat.blt i 86 then (if Nat.blt i 43 then (unpack (packDigits [0xca0074080e0003f, 0xd5b99a300315803, 0x1ec43418466cf8c, 0x9419f2812a4d633, 0xb8835310294a151, 0x200a4101456c42a, 0x479928e03518054, 0xa9d63434c5258cc, 0x3545268818d8fb1, 0x6520c0953c9b269, 0x40a0200e076290c, 0x5c9a0a634120681, 0xb93412050358d0, 0x480a08008]) 19 i) else (unpack (packDigits [0x458a0ac9a14034, 0xa088081362826c5, 0x94030342e0204c0, 0x280a65064cd0c1, 0x92686d8d0281404, 0x798a8a98c8a01d3, 0xe49a1b6280c050, 0x4a332516052858a, 0x284a65090040e31, 0x6683c0c10b140d0, 0x40915e202a94052, 0x74a01633c5a0685, 0x3101c06060bf101, 0xd4101981a]) 19 (i - 43))) else (if Nat.blt i 129 then (unpack (packDigits [0x840071b6200f328, 0xd0900e1101c6526, 0x9a1401c26038d24, 0x32868068c8071a4, 0xa024a4044100815, 0xf24d5db1ab83315, 0x1d19a3932806038, 0x8060100a0201004, 0x4010038f4cc0380, 0x210710204a03f3, 0xc070500e3d33012, 0x680843940180202, 0x4563c7e66838070, 0xf4cd20e20]) 19 (i - 86)) else (unpack (packDigits [0x8e0d02398e16028, 0xd0b8084964090c6, 0xe3933430038e98, 0x3034038e8cd0c8, 0x92693b1026ca04b, 0x7007260121b01c9, 0x5700f2a01d3a038, 0xe5093680652d809, 0x343e039300c0f00, 0x393b1026c9a3b3, 0x8071080e5393440, 0x99aaf01e5603a8, 0x433344c0393a4d6, 0x14e4d1380e]) 19 (i - 129)))) 5 12 6
def m37590138915root := rootAt 37590138915 1074528290 m37590138915stock 6 87 m37590138915bounds m37590138915forest #[] none m37590138915links
def m37590138915node := nodeAt 37590138915 1074528290 m37590138915stock 6 87 m37590138915bounds m37590138915forest #[] none m37590138915links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915roots_0 : treeBlock 0 64 m37590138915root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915roots : treeBlock 0 64 m37590138915root = true := m37590138915roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes_0 : treeBlock 0 10 m37590138915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes_10 : treeBlock 10 11 m37590138915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes_21 : treeBlock 21 11 m37590138915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes_32 : treeBlock 32 11 m37590138915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes_43 : treeBlock 43 11 m37590138915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes_54 : treeBlock 54 11 m37590138915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes_65 : treeBlock 65 11 m37590138915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes_76 : treeBlock 76 11 m37590138915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915nodes : treeBlock 0 87 m37590138915node = true := (@treeBlock_merge 0 43 44 m37590138915node (@treeBlock_merge 0 21 22 m37590138915node (@treeBlock_merge 0 10 11 m37590138915node m37590138915nodes_0 m37590138915nodes_10) (@treeBlock_merge 21 11 11 m37590138915node m37590138915nodes_21 m37590138915nodes_32)) (@treeBlock_merge 43 22 22 m37590138915node (@treeBlock_merge 43 11 11 m37590138915node m37590138915nodes_43 m37590138915nodes_54) (@treeBlock_merge 65 11 11 m37590138915node m37590138915nodes_65 m37590138915nodes_76)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590138915lower : Lower 37590138915 m37590138915stock 1074528290 7 :=
  checkedBound (bounds := m37590138915bounds) (count := 87) (fuel := 6) (forest := m37590138915forest) (moves := #[]) (chart := none) (links := m37590138915links)
    (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m37590138915roots m37590138915nodes
def m54774202419stock : List Nat := [51, 13369344, 1074003969, 2148007938, 17184063504, 34368127008, 54760833024]
def m54774202419fact : Nat × List Nat × Nat × Nat := (54774202419, m54774202419stock, 8, 18254397474)
def m54774202419bounds : BoundsList := [m37590138915fact]
def m54774202419forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m54774202419links : LinksFn := fun _ _ => none
def m54774202419root := rootAt 54774202419 18254397474 m54774202419stock 7 0 m54774202419bounds m54774202419forest #[] none m54774202419links
def m54774202419node := nodeAt 54774202419 18254397474 m54774202419stock 7 0 m54774202419bounds m54774202419forest #[] none m54774202419links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774202419roots_0 : treeBlock 0 128 m54774202419root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774202419roots : treeBlock 0 128 m54774202419root = true := m54774202419roots_0
theorem m54774202419nodes : treeBlock 0 0 m54774202419node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774202419lower : Lower 54774202419 m54774202419stock 18254397474 8 :=
  checkedBound (bounds := m54774202419bounds) (count := 0) (fuel := 7) (forest := m54774202419forest) (moves := #[]) (chart := none) (links := m54774202419links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m37590138915lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m54774202419roots m54774202419nodes
def m55629840435stock : List Nat := [51, 13369344, 855638016, 1090781185, 2181562370, 17452498960, 34904997920, 54760833024]
def m55629840435fact : Nat × List Nat × Nat × Nat := (55629840435, m55629840435stock, 9, 18287951906)
def m55629840435bounds : BoundsList := [m54774202419fact]
def m55629840435forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m55629840435links : LinksFn := fun _ _ => none
def m55629840435root := rootAt 55629840435 18287951906 m55629840435stock 8 0 m55629840435bounds m55629840435forest #[] none m55629840435links
def m55629840435node := nodeAt 55629840435 18287951906 m55629840435stock 8 0 m55629840435bounds m55629840435forest #[] none m55629840435links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55629840435roots_0 : treeBlock 0 256 m55629840435root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55629840435roots : treeBlock 0 256 m55629840435root = true := m55629840435roots_0
theorem m55629840435nodes : treeBlock 0 0 m55629840435node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55629840435lower : Lower 55629840435 m55629840435stock 18287951906 9 :=
  checkedBound (bounds := m55629840435bounds) (count := 0) (fuel := 8) (forest := m55629840435forest) (moves := #[]) (chart := none) (links := m55629840435links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m54774202419lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m55629840435roots m55629840435nodes
def m38177341475stock : List Nat := [35, 9175040, 587202560, 1090781185, 2181562370, 34904997920, 37580963840]
def m38177341475fact : Nat × List Nat × Nat × Nat := (38177341475, m38177341475stock, 8, 1108082722)
def m38177341475bounds : BoundsList := [m37590138915fact]
def m38177341475forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m38177341475links : LinksFn := fun _ _ => none
def m38177341475root := rootAt 38177341475 1108082722 m38177341475stock 7 0 m38177341475bounds m38177341475forest #[] none m38177341475links
def m38177341475node := nodeAt 38177341475 1108082722 m38177341475stock 7 0 m38177341475bounds m38177341475forest #[] none m38177341475links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m38177341475roots_0 : treeBlock 0 128 m38177341475root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m38177341475roots : treeBlock 0 128 m38177341475root = true := m38177341475roots_0
theorem m38177341475nodes : treeBlock 0 0 m38177341475node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m38177341475lower : Lower 38177341475 m38177341475stock 1108082722 8 :=
  checkedBound (bounds := m38177341475bounds) (count := 0) (fuel := 7) (forest := m38177341475forest) (moves := #[]) (chart := none) (links := m38177341475links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m37590138915lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m38177341475roots m38177341475nodes
def m46903590955stock : List Nat := [43, 11272192, 721420288, 1090781185, 2181562370, 8726249480, 34904997920, 46170898432]
def m46903590955fact : Nat × List Nat × Nat × Nat := (46903590955, m46903590955stock, 9, 1242300450)
def m46903590955bounds : BoundsList := [m38177341475fact]
def m46903590955forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m46903590955links : LinksFn := fun _ _ => none
def m46903590955root := rootAt 46903590955 1242300450 m46903590955stock 8 0 m46903590955bounds m46903590955forest #[] none m46903590955links
def m46903590955node := nodeAt 46903590955 1242300450 m46903590955stock 8 0 m46903590955bounds m46903590955forest #[] none m46903590955links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903590955roots_0 : treeBlock 0 256 m46903590955root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903590955roots : treeBlock 0 256 m46903590955root = true := m46903590955roots_0
theorem m46903590955nodes : treeBlock 0 0 m46903590955node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903590955lower : Lower 46903590955 m46903590955stock 1242300450 9 :=
  checkedBound (bounds := m46903590955bounds) (count := 0) (fuel := 8) (forest := m46903590955forest) (moves := #[]) (chart := none) (links := m46903590955links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m38177341475lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m46903590955roots m46903590955nodes
def m29451091995stock : List Nat := [27, 7077888, 452984832, 1090781185, 2181562370, 8726249480, 17452498960, 28991029248]
def m29451091995fact : Nat × List Nat × Nat × Nat := (29451091995, m29451091995stock, 9, 18422169602)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29451091995lower : Lower 29451091995 m29451091995stock 18422169602 9 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x820826dc082658, 0x4d2082082082082, 0xc4082040556082, 0x8620827de]) 6 i.val)) m55629840435lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m29451091968stock : List Nat := [7077888, 452984832, 1090781184, 2181562368, 8726249472, 17452498944, 28991029248]
def m29451091968fact : Nat × List Nat × Nat × Nat := (29451091968, m29451091968stock, 8, 18422169600)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29451091968lower : Lower 29451091968 m29451091968stock 18422169600 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x6dc000658, 0x4d2000000000000, 0x556000, 0x8620007de]) 6 i.val)) m54774202419lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m64356089856stock : List Nat := [15466496, 989855744, 1090781184, 2181562368, 8726249472, 17452498944, 34904997888, 63350767616]
def m64356089856fact : Nat × List Nat × Nat × Nat := (64356089856, m64356089856stock, 8, 18422169600)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089856lower : Lower 64356089856 m64356089856stock 18422169600 8 :=
  inheritedLower (cut := 29451091968) (by decide +kernel) (by decide +kernel) (by decide +kernel) m29451091968lower
def m63366234171stock : List Nat := [59, 15466496, 1074003969, 2148007938, 8592031752, 17184063504, 34368127008, 63350767616]
def m63366234171fact : Nat × List Nat × Nat × Nat := (63366234171, m63366234171stock, 8, 18254397474)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63366234171lower : Lower 63366234171 m63366234171stock 18254397474 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x82082082082082, 0x4d2082082082082, 0xc41420405565c2, 0x8628c27de]) 6 i.val)) m64356089856lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11998593024stock : List Nat := [2883584, 184549376, 1090781184, 2181562368, 8726249472, 11811160064]
def m11998593024fact : Nat × List Nat × Nat × Nat := (11998593024, m11998593024stock, 7, 1242300416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11998593024lower : Lower 11998593024 m11998593024stock 1242300416 7 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x6c0000658, 0x4d2000000000000, 0x540000, 0x8400007de]) 6 i.val)) m37590138915lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m64356089915stock : List Nat := [59, 15466496, 989855744, 1090781185, 2181562370, 8726249480, 17452498960, 34904997920, 63350767616]
def m64356089915fact : Nat × List Nat × Nat × Nat := (64356089915, m64356089915stock, 11, 18422169634)
def m64356089915bounds : BoundsList := [m63265308730fact, m55629840435fact, m46903590955fact, m29451091995fact, m64356089856fact, m63366234171fact, m29451091968fact, m54774202419fact, m11998593024fact, m37590138915fact, m45812809770fact]
def m64356089915forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 84 then (if Nat.blt i 42 then (unpack (packDigits [0xd408050021ff00, 0x980664c04020018, 0x8034ac019930180, 0x58130280820525, 0x3409c1a9580a326, 0x203410026013d38, 0x1a0888d004863a2, 0x9345866a2064211, 0x9a2064c18314881, 0x1c02681253840c, 0x1256070c983a34, 0x84c8042629201a0, 0x64c24320901930, 0x49a13990898c984, 0xc9a40c4226]) 21 i) else (unpack (packDigits [0x100acc805664e20, 0x9c40c402e4a7103, 0x8324a698990409e, 0x98bd38d12b06325, 0x9e906f258314ac, 0x2f4c3a4a61ca4d4, 0x4a6814960e52b07, 0x5600a4b07c9583e, 0x808694e41027a0a, 0xa024ac813d39058, 0x13d311d2988e95, 0xa4b004f4c4a62d, 0xe0404e02000c968, 0x320a78d05400809, 0xc9a9e64c52]) 21 (i - 42))) else (if Nat.blt i 126 then (unpack (packDigits [0xd3138698aa0414e, 0xb0b294d4e326ab8, 0x45c02600a565392, 0x2f193178c82ba03, 0x75e98ba64d5d7a6, 0x89586401aae3d39, 0x4a633a4d5724b0c, 0x9619d2b0cef4c68, 0xb0d89586c4a6ae4, 0x704a737a561724, 0x2e256571e9cdec4, 0x71e98e894c744ad, 0x92585c7a63bb169, 0x4a6bd8d00064b4b, 0x24b0f89587c]) 21 (i - 84)) else (unpack (packDigits [0x969ee4b0f69597b, 0xb10634c821a080c, 0x4824ac428d62092, 0xc48d3006ac904c6, 0x252b11494c8a49a, 0x2c408e4a746a562, 0x4a648a56a252b31, 0xd3405e9926c5a89, 0xb52c35a966324a8, 0x89a62080bd32618, 0x4d3192698b136c5, 0x818c8035649a7b2, 0x2f4ca262d500d6e, 0x62c52b198058ca0, 0x962a1ecc02f6401, 0x4]) 21 (i - 126)))) i; (w &&& 255, w >>> 8)
def m64356089915cert : MoveCertificate := [([([(20406075392, 0), (8592031744, 2), (32, 22), (19, 24), (8, 26)], [(536870912, 26), (318767104, 24), (134217728, 22), (34368126976, 2)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2481c66dc742658, 0x4d24503ce34c2ca, 0xc415a0405565d4, 0x8628e07de]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2481c66dc742658, 0x4d24503ce34c2ca, 0xc415a0405565d4, 0x8628e07de]) 6 i.val)))]
def m64356089915links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 85 then (if Nat.blt i 42 then (unpack (packDigits [0x112102ce00d4001, 0x421500521148050, 0x600178458316005, 0xc6851a006801810, 0x7a11e807811c8, 0x847e21f807c11f, 0x25048c422848432, 0x2b8c9c9258c960, 0xa32e80b622d04b4, 0x3084c203004b]) 14 i) else (unpack (packDigits [0x33380ce03288c43, 0x213614d423500ce, 0xe623980e413900e, 0xf823b94ee03a88, 0x850454084fc33f0, 0x989241452110243, 0x500d3464b112a14, 0x454854a45205461, 0x215b0d625570d54, 0x7625d817415d017, 0x1]) 14 (i - 42))) else (if Nat.blt i 127 then (unpack (packDigits [0x260857c35f017a1, 0x65642d8a3620584, 0xb836e01b616c0da, 0x1c81708dc016f85, 0x89d607489ca4728, 0xa89e627715da175, 0x7f09fa17d89ee47, 0x38486101828e005, 0xc689121c4868614, 0x91064028e122]) 14 (i - 85)) else (unpack (packDigits [0x3959e522938a464, 0x859d0a6e39a8a64, 0x9e0a60e869a08a7, 0x2a60a906a02a786, 0x82b22ac82ae2a99, 0x58ad22b11eb67ad, 0xbf8af07b6aeda0b, 0x3c82f1a3c493028, 0x7d5b74a6cf1f36, 0xa45e523886df977, 0x3]) 14 (i - 127)))) (fun i : Nat => if Nat.blt i 235 then (if Nat.blt i 117 then (if Nat.blt i 58 then (if Nat.blt i 29 then (unpack (packDigits [0xa0400080a0001ff, 0xd04f43402d81309, 0x84a0d351034c408, 0x2628c08d66f435, 0xb1069a658ad9932, 0x654fb19332c594c, 0x94cf6452319946c, 0x3d59b4d56453bd9, 0x4c04810404035d, 0x43e3400d81341e, 0x709351819]) 22 i) else (unpack (packDigits [0xa9592025607a94d, 0x96092c5a2325688, 0xc0181009925a25c, 0x1125803a5600a04, 0xd00c64c021930, 0x4c0180d00c04002, 0x1664c062560140, 0x68138160400200a, 0x3350800d01cf4e0, 0x383264d0b98a42a, 0x2231d0d25]) 22 (i - 29))) else (if Nat.blt i 87 then (unpack (packDigits [0x43400a190826341, 0xd02c64d090c702, 0x40900a03064c088, 0x306280b0cd42603, 0x1000a0340a00a0, 0x4c0f25603834005, 0x160340300a03a6, 0xe0104200400e8cd, 0x64c119904406290, 0x385464e1499344a, 0x5ef4e16a5]) 22 (i - 58)) else (unpack (packDigits [0x464c10990022040, 0x930426280900d04, 0x21319083a035121, 0x4e63413a4d050c4, 0x190044628098100, 0x341631005664012, 0x5cc40159900280, 0xa81305c94016190, 0x95919a5606294d0, 0x38652581b49606a, 0x1949602c04c1a3d]) 22 (i - 87)))) else (if Nat.blt i 176 then (if Nat.blt i 146 then (unpack (packDigits [0xe04c1bbd206494d, 0x5607294c100d002, 0xc108cd0792581da, 0x443340c010074f4, 0x8d007494c1d3d30, 0x581ca4d06264111, 0x4483341fc9607c9, 0x380a47493419190, 0x4f0f0104180350, 0x3866635128cd082, 0x88f4e2125]) 22 (i - 117)) else (unpack (packDigits [0x6c40130ca01a034, 0xcd01c035138ca08, 0xc21a50068635140, 0x6a641148d003204, 0xc9607c94c1da4d0, 0x4c23a530543341f, 0x58334158ca090f, 0x3a5305a3340d010, 0x35170cd094f4c2, 0x34789351b190410, 0x2425305e3401fa5]) 22 (i - 146))) else (if Nat.blt i 205 then (unpack (packDigits [0x804127010094c4c, 0x564b094d2b0d30a, 0xd2899049e0402d2, 0xa464c280d04a664, 0x8d30a4640280100, 0x4d2a80d49e0342a, 0xa20402800d0ae6, 0x98100a40342ca56, 0x342ca530ae34c2, 0xd63e31c3180d4b8, 0xd694d3324]) 22 (i - 176)) else (unpack (packDigits [0x695a392564dc958, 0x968f12583b3168e, 0xd2e9906200103cc, 0xc4f4e30bd30c064, 0xbd30bc64c888040, 0x40898042240102f, 0xbe6412fbd30bc6, 0x225623831c8a004, 0x31c8e8c70cb2583, 0x60d295833a53246, 0x343d324231c3549]) 22 (i - 205))))) else (if Nat.blt i 353 then (if Nat.blt i 294 then (if Nat.blt i 264 then (unpack (packDigits [0x94c343d324831c, 0x4d24031c2e80d0d, 0x836c960d895833a, 0xbe034910c70bc02, 0x8c70c80293424d0, 0x1c38bd38de94e92, 0x24e31c383102503, 0xd0e0940930c7, 0x94c34a4d25231c3, 0x325431c36c960d8, 0xeaf4c3a25]) 22 (i - 235)) else (unpack (packDigits [0xe31c958c725831c, 0xc70eef4c3a25325, 0x53280d4c2034970, 0xc403436a534d493, 0xb130ea94c968c70, 0x4d878c70b80403b, 0x8ff2583f2564f69, 0xb8c70ba04040496, 0x343ec960f89588, 0xbe0408c0c70bc, 0x3e25323231c3001]) 22 (i - 264))) else (if Nat.blt i 323 then (unpack (packDigits [0xa94d308100fb258, 0xa23431c310100f, 0x8410d30c604c010, 0xcc648d98a10835, 0xc700601c43d591, 0x1c0200710695885, 0x20a31c028072163, 0x30c700c01c42a56, 0x3403201000e0288, 0xa23c628428d3106, 0xca04c0400]) 22 (i - 294)) else (unpack (packDigits [0x2935a70d309c034, 0x56518958c4a5351, 0xa4931692095a47a, 0x1494ca88d332525, 0xa53aa434045a561, 0x344731031af4e46, 0x116934a98d30a60, 0x8bd312294cc5a53, 0x2849bd312294cc, 0x61043402a010012, 0xaa196212628c10d]) 22 (i - 323)))) else (if Nat.blt i 412 then (if Nat.blt i 382 then (unpack (packDigits [0x63340600a12ac64, 0x8a12c35ac18d310, 0xccbc9692ec5a861, 0x1c628868c701a01, 0x130700284c3d32, 0x28bd8d611234c33, 0x2b0658b599327a6, 0xebd9138c644d316, 0x401c80a13d5644, 0x272628450d00ce, 0x136c58b399]) 22 (i - 353)) else (unpack (packDigits [0x6349d18a337258, 0xd00d20401d80a2d, 0x9f18a2f834c458, 0x37258ac9932d864, 0x99027e628be8d33, 0x4c1e00a136c4cb6, 0x80028cdb160d40, 0x60d010c33537010, 0x35bc30d352a3414, 0x6adc640a018a140, 0x2080a34325a50b1]) 22 (i - 382))) else (if Nat.blt i 441 then (unpack (packDigits [0x4028a098a12c340, 0xcd51a3343780d08, 0xcb898d2886284b8, 0xe00342180a144f4, 0x98a130335470cd0, 0x402280a2e0634a1, 0xfc340390130b40, 0x298a2fc358478d3, 0xc40ad1962e464ca, 0x913af64ce316138, 0x8c028ced5]) 22 (i - 412)) else (unpack (packDigits [0xc628480d00e6040, 0x9614ac58b999028, 0x43a00d08e028d2c, 0xea634a418a12233, 0x98a30e34dbf8d32, 0x59cf3136f0640a5, 0xec0402480a13ac, 0x618a30034c490d0, 0x25852b162f2640a, 0xee0402500a151, 0xbb990294628498d]) 22 (i - 441)))))) 5 13 6 p t).map (fun q => (q.1 &&& 255, q.1 >>> 8))
def m64356089915chart : Option RowChart := some ⟨[1, 5, 18, 19, 25, 27, 30, 34, 1, 1, 1, 1, 0, 3, 4, 21, 22, 23, 24, 28, 29, 31, 33, 35], by decide⟩
def m64356089915root := rootAt 64356089915 18422169634 m64356089915stock 10 169 m64356089915bounds m64356089915forest (dagMoves m64356089915cert) m64356089915chart m64356089915links
def m64356089915node := nodeAt 64356089915 18422169634 m64356089915stock 10 169 m64356089915bounds m64356089915forest (dagMoves m64356089915cert) m64356089915chart m64356089915links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915roots_0 : treeBlock 0 256 m64356089915root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915roots_256 : treeBlock 256 256 m64356089915root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915roots : treeBlock 0 512 m64356089915root = true := (@treeBlock_merge 0 256 256 m64356089915root m64356089915roots_0 m64356089915roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_0 : treeBlock 0 10 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_10 : treeBlock 10 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_21 : treeBlock 21 10 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_31 : treeBlock 31 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_42 : treeBlock 42 10 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_52 : treeBlock 52 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_63 : treeBlock 63 10 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_73 : treeBlock 73 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_84 : treeBlock 84 10 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_94 : treeBlock 94 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_105 : treeBlock 105 10 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_115 : treeBlock 115 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_126 : treeBlock 126 10 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_136 : treeBlock 136 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_147 : treeBlock 147 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes_158 : treeBlock 158 11 m64356089915node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915nodes : treeBlock 0 169 m64356089915node = true := (@treeBlock_merge 0 84 85 m64356089915node (@treeBlock_merge 0 42 42 m64356089915node (@treeBlock_merge 0 21 21 m64356089915node (@treeBlock_merge 0 10 11 m64356089915node m64356089915nodes_0 m64356089915nodes_10) (@treeBlock_merge 21 10 11 m64356089915node m64356089915nodes_21 m64356089915nodes_31)) (@treeBlock_merge 42 21 21 m64356089915node (@treeBlock_merge 42 10 11 m64356089915node m64356089915nodes_42 m64356089915nodes_52) (@treeBlock_merge 63 10 11 m64356089915node m64356089915nodes_63 m64356089915nodes_73))) (@treeBlock_merge 84 42 43 m64356089915node (@treeBlock_merge 84 21 21 m64356089915node (@treeBlock_merge 84 10 11 m64356089915node m64356089915nodes_84 m64356089915nodes_94) (@treeBlock_merge 105 10 11 m64356089915node m64356089915nodes_105 m64356089915nodes_115)) (@treeBlock_merge 126 21 22 m64356089915node (@treeBlock_merge 126 10 11 m64356089915node m64356089915nodes_126 m64356089915nodes_136) (@treeBlock_merge 147 11 11 m64356089915node m64356089915nodes_147 m64356089915nodes_158))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356089915lower : Lower 64356089915 m64356089915stock 18422169634 11 :=
  checkedBound (bounds := m64356089915bounds) (count := 169) (fuel := 10) (forest := m64356089915forest) (moves := (dagMoves m64356089915cert)) (chart := m64356089915chart) (links := m64356089915links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m45812809770lower) m37590138915lower) m11998593024lower) m54774202419lower) m29451091968lower) m63366234171lower) m64356089856lower) m29451091995lower) m46903590955lower) m55629840435lower) m63265308730lower) (dagMovesOfCheck (cert := m64356089915cert) (by decide +kernel)) (by decide +kernel) (by decide +kernel) m64356089915roots m64356089915nodes
def m63250108090stock : List Nat := [58, 3712, 973078528, 2181038210, 8724152840, 17448305680, 34896611360, 62277025792]
def m63250108090fact : Nat × List Nat × Nat × Nat := (63250108090, m63250108090stock, 9, 17347642530)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63250108090lower : Lower 63250108090 m63250108090stock 17347642530 9 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x1400c0044, 0x1ca000000000000, 0x7406c065c2c0240, 0x8c08407e2]) 6 i.val)) m46903590955lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m53687094450stock : List Nat := [50, 3200, 2147483778, 17179870224, 34359740448, 53687091200]
def m53687094450fact : Nat × List Nat × Nat × Nat := (53687094450, m53687094450stock, 7, 17179870370)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m53687094450lower : Lower 53687094450 m53687094450stock 17179870370 7 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x140000044, 0x1ca000000000000, 0x2c0000, 0x8c00007e2]) 6 i.val)) m37590138915lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m54760836339stock : List Nat := [51, 3264, 1073741889, 2147483778, 17179870224, 34359740448, 54760833024]
def m54760836339fact : Nat × List Nat × Nat × Nat := (54760836339, m54760836339stock, 8, 18253612258)
def m54760836339bounds : BoundsList := [m53687094450fact]
def m54760836339forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m54760836339links : LinksFn := fun _ _ => none
def m54760836339root := rootAt 54760836339 18253612258 m54760836339stock 7 0 m54760836339bounds m54760836339forest #[] none m54760836339links
def m54760836339node := nodeAt 54760836339 18253612258 m54760836339stock 7 0 m54760836339bounds m54760836339forest #[] none m54760836339links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54760836339roots_0 : treeBlock 0 128 m54760836339root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54760836339roots : treeBlock 0 128 m54760836339root = true := m54760836339roots_0
theorem m54760836339nodes : treeBlock 0 0 m54760836339node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54760836339lower : Lower 54760836339 m54760836339stock 18253612258 8 :=
  checkedBound (bounds := m54760836339bounds) (count := 0) (fuel := 7) (forest := m54760836339forest) (moves := #[]) (chart := none) (links := m54760836339links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m53687094450lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m54760836339roots m54760836339nodes
def m55616474355stock : List Nat := [51, 3264, 855638016, 1090519105, 2181038210, 17448305680, 34896611360, 54760833024]
def m55616474355fact : Nat × List Nat × Nat × Nat := (55616474355, m55616474355stock, 9, 18287166690)
def m55616474355bounds : BoundsList := [m54760836339fact]
def m55616474355forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m55616474355links : LinksFn := fun _ _ => none
def m55616474355root := rootAt 55616474355 18287166690 m55616474355stock 8 0 m55616474355bounds m55616474355forest #[] none m55616474355links
def m55616474355node := nodeAt 55616474355 18287166690 m55616474355stock 8 0 m55616474355bounds m55616474355forest #[] none m55616474355links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55616474355roots_0 : treeBlock 0 256 m55616474355root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55616474355roots : treeBlock 0 256 m55616474355root = true := m55616474355roots_0
theorem m55616474355nodes : treeBlock 0 0 m55616474355node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55616474355lower : Lower 55616474355 m55616474355stock 18287166690 9 :=
  checkedBound (bounds := m55616474355bounds) (count := 0) (fuel := 8) (forest := m55616474355forest) (moves := #[]) (chart := none) (links := m55616474355links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m54760836339lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m55616474355roots m55616474355nodes
def m46892321515stock : List Nat := [43, 2752, 721420288, 1090519105, 2181038210, 8724152840, 34896611360, 46170898432]
def m46892321515fact : Nat × List Nat × Nat × Nat := (46892321515, m46892321515stock, 9, 1241514210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46892321515lower : Lower 46892321515 m46892321515stock 1241514210 9 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x820821420c2040, 0x1c6082082082082, 0x7426c26582c2242, 0x8c28427de]) 6 i.val)) m46903590955lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m29444015835stock : List Nat := [27, 1728, 452984832, 1090519105, 2181038210, 8724152840, 17448305680, 28991029248]
def m29444015835fact : Nat × List Nat × Nat × Nat := (29444015835, m29444015835stock, 9, 18421384386)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29444015835lower : Lower 29444015835 m29444015835stock 18421384386 9 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x821c66dc082658, 0x8208208208224a, 0xc4082040082082, 0x8620827de]) 6 i.val)) m55616474355lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m29444015808stock : List Nat := [1728, 452984832, 1090519104, 2181038208, 8724152832, 17448305664, 28991029248]
def m29444015808fact : Nat × List Nat × Nat × Nat := (29444015808, m29444015808stock, 8, 18421384384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29444015808lower : Lower 29444015808 m29444015808stock 18421384384 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x1c66dc000658, 0x24a, 0x0, 0x8620007de]) 6 i.val)) m54760836339lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m64340627136stock : List Nat := [3776, 989855744, 1090519104, 2181038208, 8724152832, 17448305664, 34896611328, 63350767616]
def m64340627136fact : Nat × List Nat × Nat × Nat := (64340627136, m64340627136stock, 8, 18421384384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627136lower : Lower 64340627136 m64340627136stock 18421384384 8 :=
  inheritedLower (cut := 29444015808) (by decide +kernel) (by decide +kernel) (by decide +kernel) m29444015808lower
def m63350771451stock : List Nat := [59, 3776, 1073741889, 2147483778, 8589935112, 17179870224, 34359740448, 63350767616]
def m63350771451fact : Nat × List Nat × Nat × Nat := (63350771451, m63350771451stock, 8, 18253612258)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63350771451lower : Lower 63350771451 m63350771451stock 18253612258 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c21c6082082082, 0x8208208208224a, 0xc4142040082082, 0x8628c27de]) 6 i.val)) m64340627136lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m28353496704stock : List Nat := [1664, 436207616, 2181038208, 8724152832, 17448305664, 27917287424]
def m28353496704fact : Nat × List Nat × Nat × Nat := (28353496704, m28353496704stock, 7, 17347642496)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28353496704lower : Lower 28353496704 m28353496704stock 17347642496 7 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x6c000065c, 0x1ca000000000000, 0x240000, 0x8400007e2]) 6 i.val)) m37590138915lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m45801802410stock : List Nat := [42, 2688, 704643072, 2181038210, 8724152840, 34896611360, 45097156608]
def m45801802410fact : Nat × List Nat × Nat × Nat := (45801802410, m45801802410stock, 7, 167772322)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45801802410lower : Lower 45801802410 m45801802410stock 167772322 7 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x1400c0040, 0x1c0000000000000, 0x7406c06402c0240, 0x8c08407c0]) 6 i.val)) m45812809770lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m64340627195stock : List Nat := [59, 3776, 989855744, 1090519105, 2181038210, 8724152840, 17448305680, 34896611360, 63350767616]
def m64340627195fact : Nat × List Nat × Nat × Nat := (64340627195, m64340627195stock, 11, 18421384418)
def m64340627195bounds : BoundsList := [m63250108090fact, m55616474355fact, m46892321515fact, m29444015835fact, m64340627136fact, m63350771451fact, m29444015808fact, m54760836339fact, m28353496704fact, m45801802410fact]
def m64340627195forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 124 then (if Nat.blt i 62 then (if Nat.blt i 31 then (unpack (packDigits [0xac08050021ff00, 0xb00895804326018, 0x502ab201b1900e4, 0x580d0280981203, 0x346801a3340a1a0, 0x464c0a620068d04, 0x2c04bd3028c9a1, 0xd00246682803414, 0x9832640093260b8, 0x8097a60c993464c, 0x4960252b21295]) 21 i) else (unpack (packDigits [0xc74846684004c02, 0x8442341211a0110, 0xc2731490310484c, 0x90253880c9a4064, 0xb40b05804d027a6, 0xe64c2f320160cd0, 0x4ac163d30bcc9a5, 0x1640a4b0589592c, 0x8270640361a01b0, 0x93b1a0012534d8c, 0x1930f0c807862]) 21 (i - 31))) else (if Nat.blt i 93 then (unpack (packDigits [0x908fc0867e64c3b, 0x9c7664d3b49a209, 0x464a71d990110c, 0x2498a520c8004c4, 0x24c9892c404a320, 0xc64c4e320a43d31, 0x21a8993121e989, 0x10945268a664251, 0x80ae64e48326a43, 0x5a4a72431015cc, 0x30f571e9890c4]) 21 (i - 62)) else (unpack (packDigits [0xd3920c68ba0345d, 0x98c494c6149a813, 0xd0292c30a56185e, 0x14961992b0cc94, 0xad29cd204f694ac, 0x4959027a734b101, 0x7a637a531bd2b40, 0x96009e98e4c5a02, 0xb2ec0400192d014, 0x7719a3c0d31dc0, 0xcd1ec698ec64]) 21 (i - 93)))) else (if Nat.blt i 186 then (if Nat.blt i 155 then (unpack (packDigits [0x901d8c9af63417c, 0x9afe64c80320bf9, 0x9764ac41a535d8c, 0x43a5621866e0295, 0x19ee10cf6487632, 0xa6408c1a000c9c2, 0x6204780a23806d1, 0xd324866d1af4c8e, 0x992864c94320c6b, 0xc8d4a6c6993635e, 0x253631e9d1af4]) 21 (i - 124)) else (unpack (packDigits [0x566324b1369589b, 0xb5192588c62cc62, 0xa31ac510d04064, 0x52193690c994864, 0x8d2b346958a34a6, 0x4640ab1b2513162, 0x4acd6a562b52994, 0x1928a4b15ac58ad, 0xc944f64a2632d13, 0x5b74a65b0d9406a, 0x3106d92997093]) 21 (i - 155))) else (if Nat.blt i 217 then (unpack (packDigits [0x10af129802c58ba, 0x997e31dbe19a5e8, 0x2c21a65f3d32fcc, 0xde9932f869b7c34, 0xf64b18c958c6314, 0xb258c932c6498d6, 0x92c66256330c9b7, 0x53b3cc9d9e658bd, 0xb17a659bd7a767a, 0xcd649ade4962f52, 0x256359299ae94]) 21 (i - 186)) else (unpack (packDigits [0x50ef24b1acc58d6, 0xb178c64dc4b26e2, 0xe14a76f8d3f7d2, 0x5e2566f189fbec4, 0xf18b17894ce54ad, 0x4c41017a674316a, 0x632753163ad8b1d, 0x19006ac9d4f64ea, 0x99e4c5af01adf83, 0x8f563300b19405e, 0x7c3d9805ec802c5, 0x92c]) 21 (i - 217))))) i; (w &&& 255, w >>> 8)
def m64340627195cert : MoveCertificate := [([([(45801802410, 0), (1090519105, 4)], [(17448305680, 4)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2481ca1400c2044, 0x4d24503ce34c2c6, 0x7586da65c5d6554, 0x8de8607e2]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2481ca1400c2044, 0x4d24503ce34c2c6, 0x7586da65c5d6554, 0x8de8607e2]) 6 i.val))), ([([(20401095872, 0), (8589935104, 2), (32, 22), (19, 24), (8, 26)], [(536870912, 26), (318767104, 24), (134217728, 22), (34359740416, 2)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81c66dc742658, 0x4d24503ce34c24a, 0xc415a0405d6554, 0x8628e07de]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81c66dc742658, 0x4d24503ce34c24a, 0xc415a0405d6554, 0x8628e07de]) 6 i.val))), ([([(2147483776, 0), (8589935104, 2), (1073741888, 4), (16, 20), (32, 22), (2, 24), (8, 26), (1, 28)], [(268435456, 28), (536870912, 26), (33554432, 24), (134217728, 22), (16777216, 20), (17179870208, 4), (34359740416, 2)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81ca6d874265c, 0x4d24503ce34c246, 0xc015a0445d6554, 0x85e8e07e2]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81ca6d874265c, 0x4d24503ce34c246, 0xc015a0445d6554, 0x85e8e07e2]) 6 i.val)))]
def m64340627195links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 125 then (if Nat.blt i 62 then (if Nat.blt i 31 then (unpack (packDigits [0x9860bbc01b0001, 0xac215802b00522, 0xe421a142d38581, 0xf401e803a18740, 0x10021f843d107a0, 0x114622044400823, 0x13c227044928901, 0x2a085118a01]) 15 i) else (unpack (packDigits [0x18422e905828ac2, 0x18c031806208c40, 0x1a0233086508c62, 0x1cc038886a38d21, 0x1e823c847808e65, 0x208e40087e10f63, 0x240248008b29122, 0x4e809b1122a]) 15 (i - 31))) else (if Nat.blt i 93 then (unpack (packDigits [0x288251009d293a0, 0x29c05288a311460, 0x2d8854b4a9014e2, 0x2f425d88bb01741, 0x30ca6104c2017c4, 0x32426480c809900, 0x34c06980d111947, 0x6b18d601a63]) 15 (i - 62)) else (unpack (packDigits [0x37846f00de01b82, 0x3a887484e619c06, 0x3e047b08f031dc2, 0x4184818d0111f47, 0x46048a110b4a103, 0x48cc90891c2a342, 0x4d0299092d2a524, 0x4e449b0d350a6a0]) 15 (i - 93)))) else (if Nat.blt i 187 then (if Nat.blt i 156 then (unpack (packDigits [0x50029e113b0a760, 0x5142a1894112820, 0x5584a89549428c3, 0x5850af0d592ab01, 0x5d00b9857112d28, 0x5e06bb857512e81, 0x5fc2be0d7c02f61, 0xc215830b003]) 15 (i - 125)) else (unpack (packDigits [0x6486c6958c0b123, 0x6952cd2d971b2a2, 0x6e02db09b4135c6, 0x718ce18dbe2b725, 0x7686eb8dcf43983, 0x79ccf099df13ba2, 0x80d6fab9f123da4, 0x1081210041c2]) 15 (i - 156))) else (if Nat.blt i 218 then (unpack (packDigits [0x8d5115aa15b4281, 0x8fc51f823f047a2, 0x9187218e4114820, 0x9341258a4a0c921, 0x944328064d1c9a0, 0x95c32b82560ca44, 0x995730165c24b04, 0x13b16750ce05]) 15 (i - 187)) else (unpack (packDigits [0xa24542168024f65, 0xa60b4b0a8c55161, 0xac4950c29f153a2, 0xb1856096b7556a2, 0xb7d16e0ed44590c, 0xbe8b782aec25ce5, 0xc68f8543052dfe6, 0xcdcb97a3264e425]) 15 (i - 218))))) (fun i : Nat => if Nat.blt i 414 then (if Nat.blt i 207 then (if Nat.blt i 103 then (if Nat.blt i 51 then (if Nat.blt i 25 then (unpack (packDigits [0x8100010140001ff, 0x10a3374040983a, 0x2c6b0508d048b1a, 0x8a0b51b2d42359a, 0x4ea658c04c99009, 0x58b274b104bb4a6, 0x98f36329dec64ba, 0xeef663d9ec87a31, 0x577bd59af6ab21, 0x10035008]) 23 i) else (unpack (packDigits [0x81642b02683e04c, 0xa88e6400e86801a, 0xa12b032a5346049, 0x1686e4ad0da9591, 0xe925a1ce4b038b, 0xeac803319003326, 0x592c00895801, 0x1204c014c980219, 0xc800b0d001302c0, 0x1d4ac838958060]) 23 (i - 25))) else (if Nat.blt i 77 then (unpack (packDigits [0xcd00a01a03d258, 0x602264d040c9806, 0x34680058d00127a, 0xa00f62001c3410, 0x1c334034650058, 0x46680a00d00f19a, 0xf620024f4c05, 0x2e64c0500980501, 0x980601000b01a0, 0x1a32683264c054]) 23 (i - 51)) else (unpack (packDigits [0x1000d01a036f4c, 0xa02004003c08007, 0x440980c98d01719, 0x900120260346400, 0x84c6290806680d9, 0x9e9a14a53828326, 0x8231a084231d0a, 0x443400958821219, 0xc98108cd02218e0, 0x2319a04432809c]) 23 (i - 77)))) else (if Nat.blt i 155 then (if Nat.blt i 129 then (unpack (packDigits [0x8cd02419404e628, 0x5805802406812, 0xc92b0171903161a, 0xd03492c0669590, 0x180280b46698a0, 0xc9a1799302d026, 0xa00d00e062f4c0c, 0x2002803c0500700, 0x681798d31719a0, 0x1201a060640044]) 23 (i - 103)) else (unpack (packDigits [0x1301301a062640, 0x686e6400d868016, 0xd24b0032564394a, 0xa3140200280280, 0x8706410b40800a8, 0xc8018bd3004326, 0x371602082c0290e, 0x766410ecc521b01, 0xc9c2119343e3266, 0x3457a708a94e10c]) 23 (i - 129))) else (if Nat.blt i 181 then (unpack (packDigits [0x80743d326078640, 0x107e043c5c06a0b, 0x5269a031084032, 0x9033d32007a6281, 0x88640d11880221, 0x5201807c46620, 0x342e02084004006, 0x9a641120c521b81, 0xc9c2a9934503260, 0x5b7a60b294e158]) 23 (i - 155)) else (unpack (packDigits [0x9900210200bef4e, 0x98f4c12cc9824, 0x298801100d04a62, 0x8a0380268946401, 0x9ef4c138c98249, 0xc06a0c80744a314, 0x8523210a20430b, 0xa663414d2682a31, 0x821181001a0148, 0x4b31400804d0c0]) 23 (i - 181))))) else (if Nat.blt i 310 then (if Nat.blt i 258 then (if Nat.blt i 232 then (unpack (packDigits [0x99004f7a609c640, 0x480341618802b, 0x1403e2d31005732, 0x8a4310208360290, 0xb8c3d13cc82261, 0xc802f18d05d01a, 0x260260b494016, 0xc294c120c801d8d, 0x668324960634ac0, 0x926340f0]) 23 (i - 207)) else (unpack (packDigits [0x81004a31a0c4f4c, 0x60966340f466813, 0x89298261900627a, 0x9033b1a00720591, 0xcc958185268269, 0x8c699e8cd06792c, 0xa46249a09e64013, 0xd204f0c80820e00, 0x29c2818d03e19a0, 0x3f19a0d8f4e1a9]) 23 (i - 232))) else (if Nat.blt i 284 then (unpack (packDigits [0x18a0401940a2634, 0x40823281ad88029, 0x50c69a00cd05331, 0x1301d01a8d69401, 0xc0590cc09a140, 0xd2682a9900421a0, 0xd06792c0cc94c18, 0xde94c158c68218c, 0xc50220ca0707a60, 0x5831a68833415c]) 23 (i - 258)) else (unpack (packDigits [0x98d04519a052040, 0xa0e4f4c1bd2982c, 0x1c0562d18d04619, 0x9003402683c0350, 0xce94d19126a2d9, 0x12982f9903451a0, 0x307602c8e4c4c1c, 0x494d1f8c803d0d, 0xc803b8d30844ac9, 0x781a00f03341e4]) 23 (i - 284)))) else (if Nat.blt i 362 then (if Nat.blt i 336 then (unpack (packDigits [0x99347b19a0ee04d, 0xa0f83411e00823e, 0xec6803c81347c19, 0x930813268fe6411, 0x1006401f0680401, 0xc6841a5607f320, 0x30813200fa34c20, 0x405800805041a5, 0x2b1811962023142, 0x8a938112f70219]) 23 (i - 310)) else (unpack (packDigits [0x993003026515870, 0x2110f6421d8c901, 0x10c8002010288ab, 0x1300601440a6408, 0x60c64c818c50830, 0xcc990398a0874a6, 0x21f18e11094cc1, 0x3494d230c818f8d, 0x4b04f31649d4ac9, 0x8d01b14125a27e]) 23 (i - 336))) else (if Nat.blt i 388 then (unpack (packDigits [0x99049119b440334, 0x612e94d258c9a49, 0x380504cbd38987a, 0xa08f620120f4c2, 0x124f4c238050478, 0xc99108cd08f014, 0xd22219412af4c25, 0x2af4c250c81118c, 0x66c4800da2519a1, 0x22419a12a641248]) 23 (i - 362)) else (unpack (packDigits [0x9903261a044c31c, 0xe13925826d2b049, 0x50c69938cd22718, 0xd022818e12a6402, 0x13694c258c81940, 0x8681150c709c92c, 0x349832012e640ca, 0x523408a46384e25, 0x980400a0993206, 0xaa1b2144358420]) 23 (i - 388)))))) else (if Nat.blt i 621 then (if Nat.blt i 517 then (if Nat.blt i 465 then (if Nat.blt i 439 then (unpack (packDigits [0x25332b326456628, 0x2164c652c58c856, 0x240385a5590b37b, 0xd020918e2120400, 0x94e95828cc81848, 0x64b054b160a84ac, 0x320c19a018034aa, 0x4c94c294c9a5219, 0x6500680a2a67a61, 0x1c034834]) 23 (i - 414)) else (unpack (packDigits [0x720f19441c334, 0xa42031c44006808, 0x440385218d31019, 0xd021118e2220400, 0x42431c294c81888, 0xc0385318d31219a, 0x22c18e22604004, 0x532582acc81960d, 0xe99168cd01501a5, 0xa31a6030040a99]) 23 (i - 439))) else (if Nat.blt i 491 then (unpack (packDigits [0xa5622e320156358, 0xc15ec582b92b256, 0x906800c80d0b092, 0xd301a02045e6342, 0x14c3408c0c80528, 0x86980d81023131a, 0x311c020038028a9, 0x646408c8c50538d, 0x980e80a0ad4a06, 0x233314150358474]) 23 (i - 465)) else (unpack (packDigits [0x8d30ae4a666664c, 0x6686408d0c5054, 0x780980f00a0af4a, 0xa0b04a65523584, 0x26a04c1d80801a8, 0x4c51550d60aa1a0, 0x327632c66a64c8d, 0x72c592e58825b25, 0xac859bd9089632d, 0x370200f2034ace]) 23 (i - 491)))) else (if Nat.blt i 569 then (if Nat.blt i 543 then (unpack (packDigits [0x9902ab1a6156334, 0x696e9359e4c991b, 0xbd8b043a566b74a, 0x5323832055f2582, 0x67264c8e4c505c2, 0x12805d3160b74a6, 0x8470200fc0342e, 0x183342186565e01, 0x69b460d30ac19a9, 0x24732016c359ab0]) 23 (i - 517)) else (unpack (packDigits [0xa4d67e326578642, 0xc5aa94d36d2866a, 0x912b471a564de4a, 0x960e762d1ccc583, 0x11a028b9e4b5734, 0x4c525e8cd291026, 0x60cb32699063531, 0xa6958348cb26719, 0x80470070d492c1, 0x2be1a097c31da38]) 23 (i - 543))) else (if Nat.blt i 595 then (unpack (packDigits [0x1930c31a698234c, 0x617e64cb11e9862, 0x9884610d08c07a, 0xd2bf7a617e64cb, 0x17e341b0066b478, 0xe4b0632560be19a, 0x60c019a17e32831, 0x7c33432a4b06499, 0x65066c960cc4ac5, 0xc119457e334b00]) 23 (i - 569)) else (unpack (packDigits [0xbd38d04a719e64e, 0xa58432830863868, 0x192b06498d0c319, 0xca29202019b2583, 0x18c64d330c82620, 0xcc53620cd090014, 0xcd32699463531, 0x2634c3140842401, 0xc85269900b71acd, 0xd64a64fe64cb2c]) 23 (i - 595))))) else (if Nat.blt i 724 then (if Nat.blt i 672 then (if Nat.blt i 646 then (unpack (packDigits [0x4960d962c1b0958, 0xa17034d1240686d, 0x5de986ba5324931, 0xd004b01a494628b, 0x500640938c694a0, 0x46806300dad77a6, 0x2cd31b49e634a5, 0x8e0421300806ba5, 0x816ba532cc3211, 0x590640320]) 23 (i - 621)) else (unpack (packDigits [0xd590dd6321b8964, 0xa5926343240696e, 0x3806c2800d2ca31, 0xd3ead1a095a3293, 0x59c636940c686f8, 0x1e9c71313ce04a7, 0xa25131a0a2034b8, 0xa862833c0542900, 0x5070b102d13154, 0xd001a4a662814c]) 23 (i - 646))) else (if Nat.blt i 698 then (unpack (packDigits [0x81008101a5a0634, 0xa92c3343480842a, 0xb869b4b0d30ae19, 0x90a5532010e359a, 0x1b0934a04c99691, 0x58b16c2530dc4a1, 0xd05601a5b325836, 0xcaf4c3952992b18, 0x6d2c18a0570145, 0x2981a011032b34c]) 23 (i - 672)) else (unpack (packDigits [0x98d0af1a6d60341, 0x9ba937b50c6d2d, 0x640686ca536da4a, 0x5325f31a5323401, 0xb40343a1e9872a, 0x983000a25a31a, 0xa0b91b2d3435858, 0x4658d94c993298, 0x8c8753160d54a65, 0xeeab21daf643b1]) 23 (i - 698)))) else (if Nat.blt i 776 then (if Nat.blt i 750 then (unpack (packDigits [0xd65610200c2028, 0x6c2640984c505d, 0xae4b075b160d64a, 0x4d36231a4c4628b, 0x2c604018c0506ba, 0x8c813318a29b1a6, 0x60d84a050664cd9, 0xce628a7069975c9, 0x8986ca503673204, 0x1640260c80283ad]) 23 (i - 724)) else (unpack (packDigits [0xa2eb62c1b494c, 0x69623355a008034, 0xa0c50780d6eb11a, 0x168de4a06d06409, 0xd2028bc64b478b, 0x4c813498a169020, 0xd06a0141be940da, 0xd86349b0c50b500, 0x50793d30e049a6, 0x26b3142d60341ac]) 23 (i - 750))) else (if Nat.blt i 802 then (unpack (packDigits [0x80a0e149a6d6634, 0x2da04c21008036, 0x746b0590d049d1a, 0x8a0891b2d64359a, 0x508658db4c99369, 0x18b0763100e34a6, 0xa2edab21daf64bb, 0xdc6285b80803700, 0x8b07225036e3204, 0x6f0145eb2583d5]) 23 (i - 776)) else (unpack (packDigits [0x18d2703142de034, 0x6114337395269b8, 0xcc6b35a0d369f1a, 0x503733204e66282, 0x1dac59bb989a732, 0x698b8810071014, 0x3743204e8628a8, 0xf12583d58b073a5, 0xc50b90100720141, 0xe84a06e46409c8]) 23 (i - 802))))))) 5 13 6 p t).map (fun q => (q.1 &&& 255, q.1 >>> 8))
def m64340627195chart : Option RowChart := some ⟨[1, 5, 6, 7, 10, 25, 27, 30, 34, 1, 1, 1, 0, 3, 4, 9, 11, 24, 28, 29, 31, 33, 35, 0], by decide⟩
def m64340627195root := rootAt 64340627195 18421384418 m64340627195stock 10 249 m64340627195bounds m64340627195forest (dagMoves m64340627195cert) m64340627195chart m64340627195links
def m64340627195node := nodeAt 64340627195 18421384418 m64340627195stock 10 249 m64340627195bounds m64340627195forest (dagMoves m64340627195cert) m64340627195chart m64340627195links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195roots_0 : treeBlock 0 256 m64340627195root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195roots_256 : treeBlock 256 256 m64340627195root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195roots : treeBlock 0 512 m64340627195root = true := (@treeBlock_merge 0 256 256 m64340627195root m64340627195roots_0 m64340627195roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_0 : treeBlock 0 7 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_7 : treeBlock 7 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_15 : treeBlock 15 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_23 : treeBlock 23 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_31 : treeBlock 31 7 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_38 : treeBlock 38 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_46 : treeBlock 46 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_54 : treeBlock 54 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_62 : treeBlock 62 7 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_69 : treeBlock 69 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_77 : treeBlock 77 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_85 : treeBlock 85 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_93 : treeBlock 93 7 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_100 : treeBlock 100 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_108 : treeBlock 108 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_116 : treeBlock 116 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_124 : treeBlock 124 7 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_131 : treeBlock 131 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_139 : treeBlock 139 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_147 : treeBlock 147 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_155 : treeBlock 155 7 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_162 : treeBlock 162 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_170 : treeBlock 170 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_178 : treeBlock 178 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_186 : treeBlock 186 7 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_193 : treeBlock 193 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_201 : treeBlock 201 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_209 : treeBlock 209 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_217 : treeBlock 217 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_225 : treeBlock 225 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_233 : treeBlock 233 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes_241 : treeBlock 241 8 m64340627195node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195nodes : treeBlock 0 249 m64340627195node = true := (@treeBlock_merge 0 124 125 m64340627195node (@treeBlock_merge 0 62 62 m64340627195node (@treeBlock_merge 0 31 31 m64340627195node (@treeBlock_merge 0 15 16 m64340627195node (@treeBlock_merge 0 7 8 m64340627195node m64340627195nodes_0 m64340627195nodes_7) (@treeBlock_merge 15 8 8 m64340627195node m64340627195nodes_15 m64340627195nodes_23)) (@treeBlock_merge 31 15 16 m64340627195node (@treeBlock_merge 31 7 8 m64340627195node m64340627195nodes_31 m64340627195nodes_38) (@treeBlock_merge 46 8 8 m64340627195node m64340627195nodes_46 m64340627195nodes_54))) (@treeBlock_merge 62 31 31 m64340627195node (@treeBlock_merge 62 15 16 m64340627195node (@treeBlock_merge 62 7 8 m64340627195node m64340627195nodes_62 m64340627195nodes_69) (@treeBlock_merge 77 8 8 m64340627195node m64340627195nodes_77 m64340627195nodes_85)) (@treeBlock_merge 93 15 16 m64340627195node (@treeBlock_merge 93 7 8 m64340627195node m64340627195nodes_93 m64340627195nodes_100) (@treeBlock_merge 108 8 8 m64340627195node m64340627195nodes_108 m64340627195nodes_116)))) (@treeBlock_merge 124 62 63 m64340627195node (@treeBlock_merge 124 31 31 m64340627195node (@treeBlock_merge 124 15 16 m64340627195node (@treeBlock_merge 124 7 8 m64340627195node m64340627195nodes_124 m64340627195nodes_131) (@treeBlock_merge 139 8 8 m64340627195node m64340627195nodes_139 m64340627195nodes_147)) (@treeBlock_merge 155 15 16 m64340627195node (@treeBlock_merge 155 7 8 m64340627195node m64340627195nodes_155 m64340627195nodes_162) (@treeBlock_merge 170 8 8 m64340627195node m64340627195nodes_170 m64340627195nodes_178))) (@treeBlock_merge 186 31 32 m64340627195node (@treeBlock_merge 186 15 16 m64340627195node (@treeBlock_merge 186 7 8 m64340627195node m64340627195nodes_186 m64340627195nodes_193) (@treeBlock_merge 201 8 8 m64340627195node m64340627195nodes_201 m64340627195nodes_209)) (@treeBlock_merge 217 16 16 m64340627195node (@treeBlock_merge 217 8 8 m64340627195node m64340627195nodes_217 m64340627195nodes_225) (@treeBlock_merge 233 8 8 m64340627195node m64340627195nodes_233 m64340627195nodes_241)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64340627195lower : Lower 64340627195 m64340627195stock 18421384418 11 :=
  checkedBound (bounds := m64340627195bounds) (count := 249) (fuel := 10) (forest := m64340627195forest) (moves := (dagMoves m64340627195cert)) (chart := m64340627195chart) (links := m64340627195links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m45801802410lower) m28353496704lower) m54760836339lower) m29444015808lower) m63350771451lower) m64340627136lower) m29444015835lower) m46892321515lower) m55616474355lower) m63250108090lower) (dagMovesOfCheck (cert := m64340627195cert) (by decide +kernel)) (by decide +kernel) (by decide +kernel) m64340627195roots m64340627195nodes
def m54525955250stock : List Nat := [50, 3200, 838860800, 2181038210, 17448305680, 34896611360, 53687091200]
def m54525955250fact : Nat × List Nat × Nat × Nat := (54525955250, m54525955250stock, 8, 17213424802)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54525955250lower : Lower 54525955250 m54525955250stock 17213424802 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x140000044, 0x1ca000000000000, 0x74000065c2c0000, 0x8c00007e2]) 6 i.val)) m38177341475lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m54539062450stock : List Nat := [50, 3200, 13107200, 838860800, 2181562498, 17452499984, 34904999968, 53687091200]
def m54539062450fact : Nat × List Nat × Nat × Nat := (54539062450, m54539062450stock, 9, 17213949090)
def m54539062450bounds : BoundsList := [m54525955250fact]
def m54539062450forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m54539062450links : LinksFn := fun _ _ => none
def m54539062450root := rootAt 54539062450 17213949090 m54539062450stock 8 0 m54539062450bounds m54539062450forest #[] none m54539062450links
def m54539062450node := nodeAt 54539062450 17213949090 m54539062450stock 8 0 m54539062450bounds m54539062450forest #[] none m54539062450links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54539062450roots_0 : treeBlock 0 256 m54539062450root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54539062450roots : treeBlock 0 256 m54539062450root = true := m54539062450roots_0
theorem m54539062450nodes : treeBlock 0 0 m54539062450node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54539062450lower : Lower 54539062450 m54539062450stock 17213949090 9 :=
  checkedBound (bounds := m54539062450bounds) (count := 0) (fuel := 8) (forest := m54539062450forest) (moves := #[]) (chart := none) (links := m54539062450links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m54525955250lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m54539062450roots m54539062450nodes
def m28360312474stock : List Nat := [26, 1664, 6815744, 436207616, 2181562498, 8726249992, 17452499984, 27917287424]
def m28360312474fact : Nat × List Nat × Nat × Nat := (28360312474, m28360312474stock, 9, 17348166786)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28360312474lower : Lower 28360312474 m28360312474stock 17348166786 9 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x1c06dc000640, 0x4000000000024a, 0x5560004c00c4000, 0x8620007c0]) 6 i.val)) m54539062450lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m28360312448stock : List Nat := [1664, 6815744, 436207616, 2181562496, 8726249984, 17452499968, 27917287424]
def m28360312448fact : Nat × List Nat × Nat × Nat := (28360312448, m28360312448stock, 8, 17348166784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m28360312448lower : Lower 28360312448 m28360312448stock 17348166784 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x6c000065c, 0x1ca000000000000, 0x5400004d6240000, 0x8400007e2]) 6 i.val)) m38177341475lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m63265312384stock : List Nat := [3712, 15204352, 973078528, 2181562496, 8726249984, 17452499968, 34904999936, 62277025792]
def m63265312384fact : Nat × List Nat × Nat × Nat := (63265312384, m63265312384stock, 8, 17348166784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312384lower : Lower 63265312384 m63265312384stock 17348166784 8 :=
  inheritedLower (cut := 28360312448) (by decide +kernel) (by decide +kernel) (by decide +kernel) m28360312448lower
def m62292233914stock : List Nat := [58, 3712, 15204352, 2148008066, 8592032264, 17184064528, 34368129056, 62277025792]
def m62292233914fact : Nat × List Nat × Nat × Nat := (62292233914, m62292233914stock, 8, 17180394658)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m62292233914lower : Lower 62292233914 m62292233914stock 17180394658 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c01c0000000000, 0x4c000000000024a, 0xc41400405565c0, 0x8628c07c0]) 6 i.val)) m63265312384lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m45812812458stock : List Nat := [42, 2688, 11010048, 704643072, 2181562498, 8726249992, 34904999968, 45097156608]
def m45812812458fact : Nat × List Nat × Nat × Nat := (45812812458, m45812812458stock, 8, 168296610)
def m45812812458bounds : BoundsList := [m45812809770fact]
def m45812812458forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m45812812458links : LinksFn := fun _ _ => none
def m45812812458root := rootAt 45812812458 168296610 m45812812458stock 7 0 m45812812458bounds m45812812458forest #[] none m45812812458links
def m45812812458node := nodeAt 45812812458 168296610 m45812812458stock 7 0 m45812812458bounds m45812812458forest #[] none m45812812458links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812812458roots_0 : treeBlock 0 256 m45812812458root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812812458roots : treeBlock 0 256 m45812812458root = true := m45812812458roots_0
theorem m45812812458nodes : treeBlock 0 0 m45812812458node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m45812812458lower : Lower 45812812458 m45812812458stock 168296610 8 :=
  checkedBound (bounds := m45812812458bounds) (count := 0) (fuel := 7) (forest := m45812812458forest) (moves := #[]) (chart := none) (links := m45812812458links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m45812809770lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m45812812458roots m45812812458nodes
def m53700201650stock : List Nat := [50, 3200, 13107200, 2148008066, 17184064528, 34368129056, 53687091200]
def m53700201650fact : Nat × List Nat × Nat × Nat := (53700201650, m53700201650stock, 8, 17180394658)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m53700201650lower : Lower 53700201650 m53700201650stock 17180394658 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x140000044, 0x1ca000000000000, 0x5c00004d62c0000, 0x8c00007e2]) 6 i.val)) m38177341475lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m63265312442stock : List Nat := [58, 3712, 15204352, 973078528, 2181562498, 8726249992, 17452499984, 34904999968, 62277025792]
def m63265312442fact : Nat × List Nat × Nat × Nat := (63265312442, m63265312442stock, 11, 17348166818)
def m63265312442bounds : BoundsList := [m63265308730fact, m63250108090fact, m54539062450fact, m28360312474fact, m63265312384fact, m62292233914fact, m45812812458fact, m28360312448fact, m53700201650fact]
def m63265312442forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 95 then (if Nat.blt i 47 then (unpack (packDigits [0xcd808080021ff00, 0x800a340021a6018, 0xc08320828d04186, 0x58d0808c9a0a64, 0x8c9a1a64c021a6, 0x2959024ac07a534, 0x14098130480980, 0xd84d8822834114, 0x9a32042131a68b8, 0xc1c31489b130646, 0x89a5384cc9a2664, 0x88c8242334127a6, 0x264d217a6111930, 0x1a13b0f499e984, 0xd0849e9c4263427, 0xb0572582c326958, 0x3d38b8c]) 21 i) else (unpack (packDigits [0x120c64b0566592b, 0x6a246343201a193, 0x8357a61b2530d52, 0x1d25344a4b06a95, 0xf52b0252583a4ac, 0x4f4e3d6201f2538, 0x4a6212568492b22, 0xd31158b424f4c42, 0x8090f494792c093, 0xe0192d092501200, 0x2700d1340689804, 0x35e98a03344d7a6, 0x60285302c264961, 0x4ac29993154068a, 0xd01324b0b03344c, 0x9ab52585b314ad0, 0x32c2d496174c]) 21 (i - 47))) else (if Nat.blt i 143 then (unpack (packDigits [0x96569e9cbe64e5f, 0x80992585a4ac2d1, 0x8664ac3318a594c, 0xb29939a4cb0cb25, 0xb526a989586532c, 0x9414cab236b191, 0x4aca65591c12c8e, 0x59132ac8e6c6473, 0xb4ecc5a764ad3b2, 0x44c632262595324, 0xbf0cd9f46800356, 0xf64b0fc9587e32c, 0x834c7d92c410d09, 0x4a6bea53610c9b0, 0x565f64b10e95887, 0xb4fb2587d62cbea, 0x4a6c71900064]) 21 (i - 95)) else (unpack (packDigits [0x5663a4b11e9588f, 0x980325a8e92c472, 0x8964a64b24d654c, 0x4d253a652b12a95, 0x752b52a95995620, 0x2f4c9f62d4aa532, 0x6325124d684c9c0, 0x5929528343564a2, 0xb550964a163252a, 0x4a14b2d0b16aa12, 0x573162b588202c6, 0xb5ec95ac64ad62c, 0x6c70b362780d592, 0x62d5b319005ee16, 0x19405eb76cf4cb7, 0xc802c58bb63300b, 0x92c5f3d9805e]) 21 (i - 143)))) i; (w &&& 255, w >>> 8)
def m63265312442cert : MoveCertificate := [([([(19332072576, 0), (8592032256, 2), (32, 22), (18, 24), (8, 26)], [(536870912, 26), (301989888, 24), (134217728, 22), (34368129024, 2)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81c66dc742640, 0x4d24503ce34c24a, 0xc415a0585565d4, 0x8628e07de]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81c66dc742640, 0x4d24503ce34c24a, 0xc415a0585565d4, 0x8628e07de]) 6 i.val)))]
def m63265312442links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 96 then (if Nat.blt i 48 then (unpack (packDigits [0xe842e600d8001, 0x4111004210f0c3c, 0x4c0128446211804, 0xc5c116085611314, 0x8821e9c64b178, 0x3888e023048c023, 0x250092124809202, 0x228149c22700944, 0x422b8cae02b80aa, 0xbc02f00bc02e08b, 0xc813200c612f14, 0x328]) 14 i) else (unpack (packDigits [0x3580d223388ca2, 0x23800de13590d6, 0xf233c04e653904e, 0x90024000fe13e0c, 0xd1404501102411, 0xb0924446951a045, 0x548d3ac4d0d3024, 0x257015a15681581, 0xa05a0568058115c, 0x7285c816e25a896, 0x986061058406085, 0x618]) 14 (i - 48))) else (if Nat.blt i 144 then (unpack (packDigits [0x363058a162818a0, 0x806a01a4265218e, 0xb036b09ac06a09a, 0x1c427009be16d91, 0x89d017211c80720, 0x909e407809d6574, 0x82adfc77c95e857, 0x38b022a18a06204, 0x18f863648c8a2c, 0x4a59282481908e4, 0xe66799065a5950e, 0x9d0]) 14 (i - 96)) else (unpack (packDigits [0x1a18e7e49f067a1, 0x61a982a03a3a68c, 0xae4ab82ac1aa0aa, 0x6be0ae8aba0ad8a, 0xee21b806d84afb, 0xd0aea5ba82ea0b9, 0xc3b7026be16f80b, 0x5d09f347cc87285, 0x9db0b663d69b50, 0x9d1e58f903e09f7, 0xfe07f3a7c83ef97, 0xfb8]) 14 (i - 144)))) (fun i : Nat => if Nat.blt i 253 then (if Nat.blt i 126 then (if Nat.blt i 63 then (if Nat.blt i 31 then (unpack (packDigits [0x204c008100001ff, 0xd60f83402581382, 0xe4a19311a640be0, 0x2294cc699614064, 0x310602958a5a53a, 0x64d6316564c4f56, 0x174c665cb1956ac, 0xe55917af665e3d9, 0x340010cdb7b566d, 0x341864c050d0808, 0x18d30209590725, 0xa340]) 22 i) else (unpack (packDigits [0xc3410499340e641, 0x9000c3400419300, 0x4018ca81634c041, 0x6342058cd80a33, 0x8d000c334069936, 0x40040cd01e95803, 0x1e94c069930123, 0x50d084033409013, 0x9581ca534689351, 0x688295a20256478, 0x2549688d2582231, 0xb00d826028]) 22 (i - 31))) else (if Nat.blt i 94 then (unpack (packDigits [0xa64d0d98a430042, 0xd043ef4d0f25383, 0xd0b8d342ac410a0, 0x3864c0d31303234, 0x81082e0360a00a0, 0x400a80a0386280c, 0x442641098100340, 0x4bd384af4c12193, 0x4011bd304464c1, 0x446f4c11190028, 0x1380d04cc3d1199, 0x50634]) 22 (i - 63)) else (unpack (packDigits [0xa6581599342c04c, 0x960612581799645, 0x80b81305cf4e164, 0x62c481619345925, 0x8130666341900d0, 0x581ba5606a94c0d, 0x380401b3d30712, 0x8cd06c94c1b3d3, 0x9581aa4d0563421, 0xd0443281dc96074, 0x1b24d058342118c, 0x1ea5385a336]) 22 (i - 94)))) else (if Nat.blt i 189 then (if Nat.blt i 157 then (unpack (packDigits [0xc3361f31007ef4e, 0xcd03a04c1f25005, 0xc1ba4d05e342120, 0x8494c1dc9607494, 0x25303c04021bd30, 0x42128cd08af4c21, 0x47694d1c24d4603, 0x30cd09004023bd2, 0x2824a5006234c1, 0xd0503281901004e, 0x21a53052334198c, 0x8ac4c]) 22 (i - 126)) else (unpack (packDigits [0xe33429016098034, 0x4d4c86402c8d00a, 0x4392564de941362, 0xf4c643ca594ea96, 0x8cd09a0343dd590, 0x4c273d30a325827, 0xa03342700d0a0f, 0x78cd0a80342980a, 0x282a9930ac958a, 0x60a604ca80ca0aa, 0x2a01309a0282c49, 0x2e1934b4629]) 22 (i - 157))) else (if Nat.blt i 221 then (unpack (packDigits [0x4958309964bc658, 0x960b725831c960c, 0x8303d38be64e2ec, 0x9c0282a8100bb25, 0x80a0ba64d2d98a4, 0x4d3298a69e04c27, 0xd4659341962ca6, 0x32562d725835a56, 0xf4e349938cf2583, 0x2cd258332562d2, 0x331936ce641a801, 0x329900b4340]) 22 (i - 189)) else (unpack (packDigits [0xc634375590dac64, 0x590ce6402d8d00c, 0x2e0d00e3564382, 0xe956439b192ca64, 0x1900ba340b398d0, 0x5a3418d0bc334b3, 0xf125a3bb168ec9, 0xcd0d26282f8ca, 0x640308d02d26343, 0x90dac64382500d4, 0x310cd0ac04c3a55, 0x39a534d6634]) 22 (i - 221))))) else (if Nat.blt i 379 then (if Nat.blt i 316 then (if Nat.blt i 284 then (unpack (packDigits [0x3342880d0da959, 0x4d6d6640318d00b, 0x23a2564e2941372, 0x23423e8cd89804, 0x190a24640418d31, 0x5944a5650c94da9, 0x11925a45c96114c, 0xfa560fc6598c0d0, 0x3348c8d01012583, 0x62a83342680d234, 0xaa8cd09c0344149, 0x226334]) 22 (i - 253)) else (unpack (packDigits [0xa94d421936a6336, 0x9022a3348a0cd10, 0x44449610e9588d9, 0x834c3f0cda3863, 0x49610e94c8e9901, 0x40428d30fe33444, 0x90033628810a3e6, 0x42536ac642410d0, 0x421001023c6404, 0x651c94dc18d30ae, 0x49c9692525848a5, 0x47a56042040]) 22 (i - 284))) else (if Nat.blt i 347 then (unpack (packDigits [0x60401100d121258, 0x5330834c1201004, 0x21281012125847a, 0x52040482534b004, 0xa4d60864c0200d0, 0x594c25632a94d4a, 0x93cc5a4e2569369, 0xb25320e64ccf496, 0x94e8419012e9584, 0xd134c40ccbd3932, 0x4ba4d21264c0480, 0x32e94c]) 22 (i - 316)) else (unpack (packDigits [0xa94ccebd313a94c, 0x100140344fbd313, 0xc08d61023342c8, 0x42935851962b264, 0xa59342959522505, 0x6455b1915496553, 0x2b86402d0103575, 0xe98d14756451319, 0xc6452a590b6040a, 0xd0bc034d355914c, 0x54b1695095aaf18, 0x2f80a35125a]) 22 (i - 347)))) else (if Nat.blt i 442 then (if Nat.blt i 410 then (unpack (packDigits [0x2640308102c0628, 0x59144c6452a502c, 0x4c10d30c4034d15, 0x4694d5324d6c663, 0x1386804c512567, 0x4e4a99330c35836, 0xa7294cc71961426, 0x6b1621c958b9253, 0x564583d915ec645, 0x12c6401a810163, 0xd749615cc589aa5, 0x26c934]) 22 (i - 379)) else (unpack (packDigits [0xe640c38d306e040, 0x53274940c799312, 0xc36810b5d25887a, 0x2064c51190b1034, 0x3132e89429da503, 0x4e3701387004c57, 0x35cc58b9a539466, 0x7a5314864c37813, 0x8705a3dc166c70b, 0x14a64038010369, 0xb8a5014c640b825, 0x3a810878040]) 22 (i - 410))) else (if Nat.blt i 474 then (unpack (packDigits [0x894053990930640, 0xd6d6cc5abaa50a7, 0x61e80d36d25a5c3, 0x506364c98d0ec03, 0xbd32f09369fa4d1, 0x344d18d07c0345b, 0x1526403b81027c9, 0x13020040bba50, 0x358448d00f204e2, 0x393664c48990312, 0xa02533226585519, 0x882562f294e]) 22 (i - 442)) else (unpack (packDigits [0xec5859b1395ec40, 0x10361564583d935, 0x8a0a50138640208, 0x84034ddc96176c5, 0x10a869344e98d0, 0x4c55990b1634c3d, 0xef6942a32503246, 0x8316762c4d5a310, 0x640c60d30880405, 0x6294940c999313c, 0x2281017d2585db1, 0xa2a5013e640]) 22 (i - 474)))))) 5 13 6 p t).map (fun q => (q.1 &&& 255, q.1 >>> 8))
def m63265312442chart : Option RowChart := some ⟨[1, 5, 7, 10, 19, 25, 27, 34, 1, 1, 1, 1, 3, 4, 9, 11, 21, 22, 23, 28, 29, 31, 33, 35], by decide⟩
def m63265312442root := rootAt 63265312442 17348166818 m63265312442stock 10 191 m63265312442bounds m63265312442forest (dagMoves m63265312442cert) m63265312442chart m63265312442links
def m63265312442node := nodeAt 63265312442 17348166818 m63265312442stock 10 191 m63265312442bounds m63265312442forest (dagMoves m63265312442cert) m63265312442chart m63265312442links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442roots_0 : treeBlock 0 256 m63265312442root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442roots_256 : treeBlock 256 256 m63265312442root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442roots : treeBlock 0 512 m63265312442root = true := (@treeBlock_merge 0 256 256 m63265312442root m63265312442roots_0 m63265312442roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_0 : treeBlock 0 11 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_11 : treeBlock 11 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_23 : treeBlock 23 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_35 : treeBlock 35 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_47 : treeBlock 47 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_59 : treeBlock 59 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_71 : treeBlock 71 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_83 : treeBlock 83 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_95 : treeBlock 95 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_107 : treeBlock 107 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_119 : treeBlock 119 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_131 : treeBlock 131 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_143 : treeBlock 143 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_155 : treeBlock 155 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_167 : treeBlock 167 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes_179 : treeBlock 179 12 m63265312442node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442nodes : treeBlock 0 191 m63265312442node = true := (@treeBlock_merge 0 95 96 m63265312442node (@treeBlock_merge 0 47 48 m63265312442node (@treeBlock_merge 0 23 24 m63265312442node (@treeBlock_merge 0 11 12 m63265312442node m63265312442nodes_0 m63265312442nodes_11) (@treeBlock_merge 23 12 12 m63265312442node m63265312442nodes_23 m63265312442nodes_35)) (@treeBlock_merge 47 24 24 m63265312442node (@treeBlock_merge 47 12 12 m63265312442node m63265312442nodes_47 m63265312442nodes_59) (@treeBlock_merge 71 12 12 m63265312442node m63265312442nodes_71 m63265312442nodes_83))) (@treeBlock_merge 95 48 48 m63265312442node (@treeBlock_merge 95 24 24 m63265312442node (@treeBlock_merge 95 12 12 m63265312442node m63265312442nodes_95 m63265312442nodes_107) (@treeBlock_merge 119 12 12 m63265312442node m63265312442nodes_119 m63265312442nodes_131)) (@treeBlock_merge 143 24 24 m63265312442node (@treeBlock_merge 143 12 12 m63265312442node m63265312442nodes_143 m63265312442nodes_155) (@treeBlock_merge 167 12 12 m63265312442node m63265312442nodes_167 m63265312442nodes_179))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63265312442lower : Lower 63265312442 m63265312442stock 17348166818 11 :=
  checkedBound (bounds := m63265312442bounds) (count := 191) (fuel := 10) (forest := m63265312442forest) (moves := (dagMoves m63265312442cert)) (chart := m63265312442chart) (links := m63265312442links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m53700201650lower) m28360312448lower) m45812812458lower) m62292233914lower) m63265312384lower) m28360312474lower) m54539062450lower) m63250108090lower) m63265308730lower) (dagMovesOfCheck (cert := m63265312442cert) (by decide +kernel)) (by decide +kernel) (by decide +kernel) m63265312442roots m63265312442nodes
def m37590141155stock : List Nat := [35, 2240, 9175040, 1074004033, 2148008066, 34368129056, 37580963840]
def m37590141155fact : Nat × List Nat × Nat × Nat := (37590141155, m37590141155stock, 8, 1074528482)
def m37590141155bounds : BoundsList := [m37590138915fact]
def m37590141155forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m37590141155links : LinksFn := fun _ _ => none
def m37590141155root := rootAt 37590141155 1074528482 m37590141155stock 7 0 m37590141155bounds m37590141155forest #[] none m37590141155links
def m37590141155node := nodeAt 37590141155 1074528482 m37590141155stock 7 0 m37590141155bounds m37590141155forest #[] none m37590141155links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590141155roots_0 : treeBlock 0 128 m37590141155root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590141155roots : treeBlock 0 128 m37590141155root = true := m37590141155roots_0
theorem m37590141155nodes : treeBlock 0 0 m37590141155node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37590141155lower : Lower 37590141155 m37590141155stock 1074528482 8 :=
  checkedBound (bounds := m37590141155bounds) (count := 0) (fuel := 7) (forest := m37590141155forest) (moves := #[]) (chart := none) (links := m37590141155links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m37590138915lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m37590141155roots m37590141155nodes
def m20406075411stock : List Nat := [19, 4980736, 1074003969, 2148007938, 17184063504, 20401094656]
def m20406075411fact : Nat × List Nat × Nat × Nat := (20406075411, m20406075411stock, 7, 18254397442)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20406075411lower : Lower 20406075411 m20406075411stock 18254397442 7 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x8208288208279f, 0x493082082082082, 0x82082082582082, 0x102082001]) 6 i.val)) m37590138915lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m20406076627stock : List Nat := [19, 1216, 4980736, 1074004033, 2148008066, 17184064528, 20401094656]
def m20406076627fact : Nat × List Nat × Nat × Nat := (20406076627, m20406076627stock, 8, 18254398658)
def m20406076627bounds : BoundsList := [m20406075411fact]
def m20406076627forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m20406076627links : LinksFn := fun _ _ => none
def m20406076627root := rootAt 20406076627 18254398658 m20406076627stock 7 0 m20406076627bounds m20406076627forest #[] none m20406076627links
def m20406076627node := nodeAt 20406076627 18254398658 m20406076627stock 7 0 m20406076627bounds m20406076627forest #[] none m20406076627links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20406076627roots_0 : treeBlock 0 128 m20406076627root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20406076627roots : treeBlock 0 128 m20406076627root = true := m20406076627roots_0
theorem m20406076627nodes : treeBlock 0 0 m20406076627node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20406076627lower : Lower 20406076627 m20406076627stock 18254398658 8 :=
  checkedBound (bounds := m20406076627bounds) (count := 0) (fuel := 7) (forest := m20406076627forest) (moves := #[]) (chart := none) (links := m20406076627links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20406075411lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m20406076627roots m20406076627nodes
def m12848241stock : List Nat := [49, 3136, 262209, 4195344, 8390688, 12845056]
def m12848241fact : Nat × List Nat × Nat × Nat := (12848241, m12848241stock, 6, 263264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m12848241lower : Lower 12848241 m12848241stock 263264 6 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x4104128b041181, 0x41041041041041, 0x597041481041041, 0x105041001]) 6 i.val)) m54525952050lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m13372659stock : List Nat := [51, 3264, 262209, 524418, 4195344, 8390688, 13369344]
def m13372659fact : Nat × List Nat × Nat × Nat := (13372659, m13372659stock, 7, 787682)
def m13372659bounds : BoundsList := [m12848241fact]
def m13372659forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m13372659links : LinksFn := fun _ _ => none
def m13372659root := rootAt 13372659 787682 m13372659stock 6 0 m13372659bounds m13372659forest #[] none m13372659links
def m13372659node := nodeAt 13372659 787682 m13372659stock 6 0 m13372659bounds m13372659forest #[] none m13372659links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13372659roots_0 : treeBlock 0 128 m13372659root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13372659roots : treeBlock 0 128 m13372659root = true := m13372659roots_0
theorem m13372659nodes : treeBlock 0 0 m13372659node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m13372659lower : Lower 13372659 m13372659stock 787682 7 :=
  checkedBound (bounds := m13372659bounds) (count := 0) (fuel := 6) (forest := m13372659forest) (moves := #[]) (chart := none) (links := m13372659links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12848241lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m13372659roots m13372659nodes
def m52626194481stock : List Nat := [49, 12845056, 1074003969, 17184063504, 34368127008, 52613349376]
def m52626194481fact : Nat × List Nat × Nat × Nat := (52626194481, m52626194481stock, 6, 18253873184)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m52626194481lower : Lower 52626194481 m52626194481stock 18253873184 6 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x410418a3041781, 0x41041041041041, 0x597041481041041, 0x105041001]) 6 i.val)) m54525952050lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m52626197617stock : List Nat := [49, 3136, 12845056, 1074004033, 17184064528, 34368129056, 52613349376]
def m52626197617fact : Nat × List Nat × Nat × Nat := (52626197617, m52626197617stock, 7, 18253874272)
def m52626197617bounds : BoundsList := [m52626194481fact]
def m52626197617forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m52626197617links : LinksFn := fun _ _ => none
def m52626197617root := rootAt 52626197617 18253874272 m52626197617stock 6 0 m52626197617bounds m52626197617forest #[] none m52626197617links
def m52626197617node := nodeAt 52626197617 18253874272 m52626197617stock 6 0 m52626197617bounds m52626197617forest #[] none m52626197617links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m52626197617roots_0 : treeBlock 0 128 m52626197617root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m52626197617roots : treeBlock 0 128 m52626197617root = true := m52626197617roots_0
theorem m52626197617nodes : treeBlock 0 0 m52626197617node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m52626197617lower : Lower 52626197617 m52626197617stock 18253874272 7 :=
  checkedBound (bounds := m52626197617bounds) (count := 0) (fuel := 6) (forest := m52626197617forest) (moves := #[]) (chart := none) (links := m52626197617links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m52626194481lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m52626197617roots m52626197617nodes
def m53700201600stock : List Nat := [3200, 13107200, 2148008064, 17184064512, 34368129024, 53687091200]
def m53700201600fact : Nat × List Nat × Nat × Nat := (53700201600, m53700201600stock, 5, 17180394624)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m53700201600lower : Lower 53700201600 m53700201600stock 17180394624 5 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x880580280, 0x0, 0x7c04c01c0000000, 0x8c05c02c0]) 6 i.val)) m45801799722lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m54774205632stock : List Nat := [3264, 13369344, 1074004032, 2148008064, 17184064512, 34368129024, 54760833024]
def m54774205632fact : Nat × List Nat × Nat × Nat := (54774205632, m54774205632stock, 6, 18254398656)
def m54774205632bounds : BoundsList := [m53700201600fact]
def m54774205632forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m54774205632links : LinksFn := fun _ _ => none
def m54774205632root := rootAt 54774205632 18254398656 m54774205632stock 5 0 m54774205632bounds m54774205632forest #[] none m54774205632links
def m54774205632node := nodeAt 54774205632 18254398656 m54774205632stock 5 0 m54774205632bounds m54774205632forest #[] none m54774205632links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205632roots_0 : treeBlock 0 128 m54774205632root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205632roots : treeBlock 0 128 m54774205632root = true := m54774205632roots_0
theorem m54774205632nodes : treeBlock 0 0 m54774205632node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205632lower : Lower 54774205632 m54774205632stock 18254398656 6 :=
  checkedBound (bounds := m54774205632bounds) (count := 0) (fuel := 5) (forest := m54774205632forest) (moves := #[]) (chart := none) (links := m54774205632links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m53700201600lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m54774205632roots m54774205632nodes
def m37580966115stock : List Nat := [35, 2240, 1073741889, 2147483778, 34359740448, 37580963840]
def m37580966115fact : Nat × List Nat × Nat × Nat := (37580966115, m37580966115stock, 7, 1073742050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m37580966115lower : Lower 37580966115 m37580966115stock 1073742050 7 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x82082142082040, 0x1c6082082082082, 0x820820822c2082, 0x8c20827de]) 6 i.val)) m37590138915lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m54774205683stock : List Nat := [51, 3264, 13369344, 1074004033, 2148008066, 17184064528, 34368129056, 54760833024]
def m54774205683fact : Nat × List Nat × Nat × Nat := (54774205683, m54774205683stock, 10, 18254398690)
def m54774205683bounds : BoundsList := [m54774202419fact, m54760836339fact, m53700201650fact, m37590141155fact, m20406076627fact, m13372659fact, m52626197617fact, m54774205632fact, m20406075411fact, m37580966115fact, m12848241fact]
def m54774205683forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 164 then (if Nat.blt i 82 then (if Nat.blt i 41 then (unpack (packDigits [0x80020140041fe00, 0x146680418f80c0, 0x819480cc98041a0, 0x27a083208206840, 0x180d2800b31402d, 0x101a0008c82031a, 0xc6801219a04463e, 0x180480201419204, 0x18326044020163, 0x6d27811008064c6, 0x199074652100080, 0x801e18e0780201e, 0x874c821d1a10746, 0x3140900502449e, 0x6502700809c6661]) 22 i) else (unpack (packDigits [0x6e101a609c66827, 0x840c6e101a18406, 0x131580988610320, 0x880333200c8c803, 0x60c5e98323260c9, 0x314ac0c5e98374a, 0xc9c3b31a80a4b0, 0xa08ed8803c3200f, 0x83b7a60fd2983f4, 0x92684332110929, 0x4a70ed29a3b6211, 0x68496248ed88047, 0xed8984949a1240, 0xf61e934c844d7a6, 0xe9c3b49a13c0684, 0x1]) 22 (i - 41))) else (if Nat.blt i 123 then (unpack (packDigits [0x98534a614cc9e02, 0x159298564a0809e, 0xa4a6009e9a567a6, 0x8845a62016cc865, 0xe1780385e31e975, 0x624a700929a0218, 0x386431e98d880, 0x1f99de980218e19, 0x86818e1a0038683, 0x9cc86673201a0c6, 0x3249bde9c024a19, 0x687018e1c003870, 0x1d4052014a01ccc, 0x63261dc0987601b, 0x298763261e46987, 0x1]) 22 (i - 82)) else (unpack (packDigits [0xb0764ac1d9e987b, 0xa000807f0201d64, 0xf320a086807f320, 0xe98844a62112827, 0x69fd884874a61fd, 0x7f62022929c7f4a, 0x8082757a71fde98, 0x2c238c988e1a623, 0x9302d1d64b08e6, 0x4d298931a024c08, 0x31aa60698757a62, 0x849b3261d529a98, 0x9d529a9b31aa6c0, 0x592c27d8b09f4a0, 0x4b0a262c28989a7, 0x2]) 22 (i - 123)))) else (if Nat.blt i 246 then (if Nat.blt i 205 then (unpack (packDigits [0x80a60272958b075, 0x1d58b2757a72958, 0xc92c1d5e98aa62d, 0x6e0192d1d409ca, 0x62c4098b00262bc, 0xb03262cc698b032, 0x12b0b07a62d5298, 0xac2e46b0af92c2c, 0xbb4a62ecc98af4, 0xbd2b0be32c2bd2b, 0x6322be4b0c062c2, 0x80c4020006ac8af, 0xb14c98c6315b140, 0xa49bb11286c5320, 0x2b0ca7a632d298c, 0x1]) 22 (i - 164)) else (unpack (packDigits [0x98cf4a0b124b0ca, 0x311e9acf7a633d2, 0x3620351286d34a6, 0x50d749eb59884d, 0xb6929cc44a6b10, 0xdd49eb71880da4a, 0x1e98df627b10050, 0x1fb85286e17a631, 0x8e319a38c068e36, 0x11886e149a38cc6, 0x1a3a9892e97a73, 0x82016203b1268ea, 0x3bc080ef02d3b80, 0xe7a63bd298ef1a0, 0xc98ee4a6bd0698e]) 22 (i - 205))) else (if Nat.blt i 287 then (unpack (packDigits [0xb0f8626bb929af6, 0x3ed8b0ee92c3e18, 0xe7a73ed880fc027, 0xe990062d3b98b2e, 0xd3b809d0292c3b9, 0x51a64140b60192, 0x5e99074a641cc81, 0x2c4158b10532641, 0x14a6c34698019, 0x44079104a0c3cc8, 0xe44c07d104a04, 0x99104a644cc8114, 0x464087184a643d2, 0xc01f46d88518620, 0x29d0f4a6c3c0391, 0x1]) 22 (i - 246)) else (unpack (packDigits [0x98017a743d8811f, 0x49128722021c88c, 0x24a6c8803925024, 0x9129626805e9f2, 0x44b0095296264a8, 0x2c7a64b52992d01, 0x1e99304a64c0081, 0x2c4a64b12c62c4b, 0x192cca64b1296, 0xe1e9939027ce18b, 0x144f00953b7a74, 0xb40162c8040693c, 0xd0a4b0017a65018, 0x502a51189f42027, 0x4b4010205140514, 0x2]) 22 (i - 287))))) i; (w &&& 511, w >>> 9)
def m54774205683links : LinksFn := lookupIndexed (fun i : Nat => if Nat.blt i 164 then (if Nat.blt i 82 then (if Nat.blt i 41 then (unpack (packDigits [0x206d010b007c001, 0x34088422008441f, 0x2a00a0827109c02, 0xc2d80ac82a10a80, 0x3b10e843820d4, 0x483f20f843c20f, 0x1254472110c4311, 0x144051014404e3, 0x401500522144451, 0x59115145]) 14 i) else (unpack (packDigits [0x117005b116c05a1, 0xf617c05d217405c, 0x6b31ac06a119545, 0x87241c446f21b84, 0xc087020d078b1d8, 0x2c88a1228087321, 0x23d48e123808d12, 0x226c89652580942, 0x422900a0427c49d, 0xa602980a]) 14 (i - 41))) else (if Nat.blt i 123 then (unpack (packDigits [0x52b84ad12a14a62, 0x732dc0b522d04af, 0xc022f4cbc12e88b, 0x8c833098c203080, 0xd8cf033c0cd232c, 0x640d903640d5433, 0x3690da03644d903, 0x3904e313884de4, 0x803dc4f253974e5, 0xf903e04f]) 14 (i - 82)) else (unpack (packDigits [0x83f44fa33e80f91, 0x8041c50704184fe, 0xa142810a042090, 0x510043c50b442c1, 0x811604491111440, 0x681164458116045, 0x46991a046811a04, 0x4a412274809200, 0xf04bc12b44a4929, 0x13314bd12]) 14 (i - 123)))) else (if Nat.blt i 246 then (if Nat.blt i 205 then (unpack (packDigits [0x24f013b14d95342, 0x8651c54434f993c, 0x59554614e353814, 0x560057c55f05785, 0x4d641584d610580, 0xb016c05a8968259, 0x5d497145bc96c35, 0x1624d8095f4d776, 0xe463818d163418c, 0x193064858]) 14 (i - 164)) else (unpack (packDigits [0x166819646545932, 0xe067459b266c19a, 0xa146841a0167899, 0x1a8169c5a706949, 0x41ac56b01a936a4, 0xd41b506d41b146c, 0x6e0db536d41b506, 0x46f71bd06f05bb1, 0xd07341cd07341c9, 0x1d227355c]) 14 (i - 205))) else (if Nat.blt i 287 then (unpack (packDigits [0x277c5db47649d45, 0x7279c1e617891e0, 0xf357c85ef37a59e, 0xa0227eddf837e01, 0xe0628182060810, 0x69e155839e0b382, 0x898a26089462148, 0x28a8a2918a42281, 0x218bce2f08b862c, 0x23328cc23]) 14 (i - 246)) else (unpack (packDigits [0x18e663728dc2352, 0x64918245190ca42, 0x581958a4bb92864, 0xa62098465e39656, 0xca6439902640988, 0xe5e7639c1a69799, 0xa3ce878a10e8049, 0x5a75e93aa4c2921, 0x62acceb12aa62a4, 0xae1eb80ae02b]) 14 (i - 287))))) (fun i : Nat => if Nat.blt i 351 then (if Nat.blt i 175 then (if Nat.blt i 87 then (if Nat.blt i 43 then (unpack (packDigits [0x80290080a0000ff, 0x105860405700dce, 0x860d320805b768, 0x50c4d9099321c64, 0xb16a7cc599bb162, 0x40a3c96a832589f, 0x46062b078d00040, 0xaa504a464f1d18d, 0x94e302534b294c2, 0x7cdcf4e333d30c2, 0x68d0c0e329018c, 0xc64c020cd01c641, 0xc780a328028d000, 0xd04990410342020, 0x16628028c701493, 0x10328062500]) 22 i) else (unpack (packDigits [0x31f048ca40c31d, 0xcdc4c3330e0ca42, 0x11698dc58343158, 0x2233417b10c5c64, 0xd003493c0b9930, 0x10098c902a63009, 0x266340b0040280, 0xc18c0243280a0ca, 0x31c0998a0320100, 0x2a6340d804028, 0xc98d02c3280c25, 0x23420e8cc82231e, 0x404693d1119044, 0xc100d003e31c0f0, 0x4a6281200a02431, 0x8cd050328138040, 0x14]) 22 (i - 43))) else (if Nat.blt i 131 then (unpack (packDigits [0xc3280e98d05434c, 0xca0403280f8ca03, 0xc110ca42e31d108, 0x62640080d300604, 0xc960709581b2530, 0x40088d00080401c, 0x6af4c1a1930646, 0x90cd00a03419b10, 0x63419990066c400, 0x666341bbd3064, 0x1a18d02e3400301, 0xe94c1a99006ef4c, 0x8a8383400381006, 0xc1f25047664e189, 0x8c94e22a5348294, 0xbd3898f4c243124, 0x28]) 22 (i - 87)) else (unpack (packDigits [0x8640108cd010034, 0x530646281eb1007, 0x21998a080f4c1fa, 0x869342231088464, 0xd00120402198d0, 0x4c1fa5006862811, 0x8ec401e190080f, 0x18d301404c2480d, 0x4025b130949341, 0x1604006250048, 0x1a98a818040128d, 0xcc3d2025049a642, 0x900a09342780d09, 0x681008e9401e9, 0xa694c1d98d05834, 0x98d0786282a3d30, 0x1e]) 22 (i - 131)))) else (if Nat.blt i 263 then (if Nat.blt i 219 then (unpack (packDigits [0xc94c1f18d46c629, 0x8a4b0f4d2bbd30a, 0x92018d46e6291f9, 0xb8c422d190c8262, 0x98a0b6c402118a0, 0x3d2d98d48862921, 0xbe31c2f0070ba6, 0xc18a45c34007010, 0xf4c2b25008a6351, 0xa66412318a4ae, 0x3198f48e6293131, 0x262b328c70c801c, 0x90cce63f2618d47, 0xc36a50cae941361, 0xd4634348c70d001, 0x98d49a634359900, 0x28]) 22 (i - 175)) else (unpack (packDigits [0x4940379924a8641, 0x8d0e231c380070c, 0x322500c6c4c391, 0xea03639a500ca94, 0x1691a0413f0100, 0x414d19312e34c49, 0x548c5850b1353c9, 0x5c96152c5a54316, 0x34c3b01315b25a5, 0x60f89583d2530f0, 0x3c9930ee64c3ec9, 0x23403b8100f6f4c, 0x100f694c3dbd30f, 0xc41a505023403f8, 0x1294e4425350c94, 0x190518f4e45bd31, 0x40]) 22 (i - 219))) else (if Nat.blt i 307 then (unpack (packDigits [0xaf4c42253104641, 0xd010004043b1090, 0x42bd3108940410, 0x1494042a50514c4, 0x31611e64c470d31, 0x404981012325848, 0x92cf4c4aa531283, 0x700d4fe0343b00a, 0x94d4c18d52604e4, 0xa9000343b80a132, 0x4780d5020343c00, 0x86354a013936042, 0xd0f20284ea5353, 0x84e19313034c410, 0xf40345049613ec5, 0xc96144c58418100, 0x51]) 22 (i - 263)) else (unpack (packDigits [0xa0403d80d108034, 0x139200354300d10, 0x53bd393e935528, 0x4c0404380d14cc4, 0x8d31100403e00d1, 0x585131313a64c4c, 0x12a04c4480d1472, 0xe80d914034553d3, 0x4e488105160403, 0x146c4d50250558, 0x5531312c04c4601, 0x358578130ea028, 0x1617a6585d19317, 0xc61559182c645fb, 0x6894c590d316004, 0x99316f2585b2561, 0x58]) 22 (i - 307))))) else (if Nat.blt i 527 then (if Nat.blt i 439 then (if Nat.blt i 395 then (unpack (packDigits [0x20405abd316664c, 0x5316af4c598d016, 0x8580100ec01c5aa, 0x620343b80717295, 0x71789585da531, 0x1c5f2561640403c, 0xf40285980d0f20, 0x4961766405a010, 0x285a8100f60286, 0x17234c5b0100f8, 0x6049617c64c5e19, 0xc585b8130fa028, 0x505929376201018, 0xe6c2535a494c672, 0xc0f4c6f313db294, 0x99058a62b743d39, 0x63]) 22 (i - 351)) else (unpack (packDigits [0xc62a63193190943, 0x5619494c6281318, 0x65bd319b258662, 0x9694c65bd318c04, 0x3d319e94c6524d9, 0x4365a4d9a2f4d68, 0x5a8c406ab109a69, 0xb80a1ac93d6a24d, 0x9406624d98e0406, 0x1b4941683d319e, 0x6e80a1b893d6db1, 0xef4c6d253190040, 0x50da094166a4ddb, 0x473b10dc4c3f70a, 0xca634720cd1c603, 0xb105b69407324d1, 0x6f]) 22 (i - 395))) else (if Nat.blt i 483 then (unpack (packDigits [0x69347500d1d2c49, 0x101ba6406e2531d, 0x64680a4fc028763, 0xe634c7701695e03, 0x3161eec4d7a9931, 0x587fb169fcc597d, 0x1de04081c96a032, 0x93d31e294c780d0, 0x2a470074fe01c7, 0x71e894d77813960, 0x408071620284000, 0x4e5900a91e01d, 0xa10401c7b2535e, 0x85a00d106028598, 0x80287cc961f0c5, 0xa16a0344280a1, 0x43]) 22 (i - 439)) else (unpack (packDigits [0xaf4e7d813920029, 0x1010e0287e3101f, 0xc5b00d1100287e0, 0xf0c4c7b1931e834, 0x8131120287cc961, 0x284500a200f4c78, 0x96e0364880a5160, 0x600a1f2c4d81013, 0x28803131e404c4, 0x20a34c77010124, 0x8531621264c8319, 0xe03449807217258, 0x7210f4c83a531d, 0x44a80a1e00344a0, 0x2c0288398d1e203, 0x7210640790101, 0x1]) 22 (i - 483)))) else (if Nat.blt i 615 then (if Nat.blt i 571 then (unpack (packDigits [0x80345c00ad2e01d, 0x5360a04f7980d58, 0x94c80741c01c86a, 0xe80356380d17202, 0xa5060c04f5d00ad, 0x4e8ea5362e94c87, 0x176029903d3a3c9, 0xb25322403e8800f, 0x94c898072229408, 0xc22801c8a19022a, 0x8c010e2a0328880, 0x20358cb10234c42, 0x723603e8880f23, 0x18b2501780298e0, 0x100418fb1020e04, 0x741e01c8fa502, 0x4d]) 22 (i - 527)) else (unpack (packDigits [0x40437a80d57a02b, 0x5364694384813e4, 0xc4d80724ef4f932, 0x4a01c9201205a01, 0xa53a01d170072, 0x28178071ec0355f, 0x17e0355080a4aa0, 0x48121ee04167010, 0xc588799025604a9, 0x26d2599ac96268, 0x8898d254c4c8819, 0x464097810258028, 0xcd2672589931622, 0x8973d325a94c898, 0x62f4c9825322832, 0x98d2600349680a2, 0x8a]) 22 (i - 571))) else (if Nat.blt i 659 then (unpack (packDigits [0xc0289881025c028, 0xd59e0345100a4a, 0x49900fa5403c7c0, 0x460292b80a22c63, 0x8105a00406000d5, 0x402c00a26604a7c, 0x4b2028998121a20, 0xd00d5a40345200a, 0xf4e8b98d27004f7, 0xd1f60345280a274, 0x5300a272f4c8c18, 0x80288c98d1f8034, 0xd5aa0345380a4b, 0xa950122720417e8, 0x780288d18d27604, 0xca2366349e80d2, 0x8e]) 22 (i - 615)) else (unpack (packDigits [0x20355400a4c0028, 0xd31fc0416c01018, 0xc9319323a640868, 0xc20289ac96268c4, 0x80d5b20345480a4, 0x4c8f18d21404d7f, 0x1540293100a280f, 0xf98d2000356d80d, 0x375580a4cc0288, 0x3e0204170010184, 0xa1b13e6ac4da101, 0xa02881010158028, 0xa288054708100d, 0x93700a28c040a28, 0x60417401015a02, 0x313240640858136, 0xa0]) 22 (i - 659)))))) 4 13 5
def m54774205683root := rootAt 54774205683 18254398690 m54774205683stock 9 328 m54774205683bounds m54774205683forest #[] none m54774205683links
def m54774205683node := nodeAt 54774205683 18254398690 m54774205683stock 9 328 m54774205683bounds m54774205683forest #[] none m54774205683links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683roots_0 : treeBlock 0 256 m54774205683root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683roots : treeBlock 0 256 m54774205683root = true := m54774205683roots_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_0 : treeBlock 0 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_10 : treeBlock 10 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_20 : treeBlock 20 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_30 : treeBlock 30 11 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_41 : treeBlock 41 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_51 : treeBlock 51 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_61 : treeBlock 61 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_71 : treeBlock 71 11 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_82 : treeBlock 82 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_92 : treeBlock 92 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_102 : treeBlock 102 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_112 : treeBlock 112 11 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_123 : treeBlock 123 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_133 : treeBlock 133 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_143 : treeBlock 143 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_153 : treeBlock 153 11 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_164 : treeBlock 164 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_174 : treeBlock 174 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_184 : treeBlock 184 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_194 : treeBlock 194 11 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_205 : treeBlock 205 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_215 : treeBlock 215 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_225 : treeBlock 225 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_235 : treeBlock 235 11 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_246 : treeBlock 246 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_256 : treeBlock 256 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_266 : treeBlock 266 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_276 : treeBlock 276 11 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_287 : treeBlock 287 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_297 : treeBlock 297 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_307 : treeBlock 307 10 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes_317 : treeBlock 317 11 m54774205683node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683nodes : treeBlock 0 328 m54774205683node = true := (@treeBlock_merge 0 164 164 m54774205683node (@treeBlock_merge 0 82 82 m54774205683node (@treeBlock_merge 0 41 41 m54774205683node (@treeBlock_merge 0 20 21 m54774205683node (@treeBlock_merge 0 10 10 m54774205683node m54774205683nodes_0 m54774205683nodes_10) (@treeBlock_merge 20 10 11 m54774205683node m54774205683nodes_20 m54774205683nodes_30)) (@treeBlock_merge 41 20 21 m54774205683node (@treeBlock_merge 41 10 10 m54774205683node m54774205683nodes_41 m54774205683nodes_51) (@treeBlock_merge 61 10 11 m54774205683node m54774205683nodes_61 m54774205683nodes_71))) (@treeBlock_merge 82 41 41 m54774205683node (@treeBlock_merge 82 20 21 m54774205683node (@treeBlock_merge 82 10 10 m54774205683node m54774205683nodes_82 m54774205683nodes_92) (@treeBlock_merge 102 10 11 m54774205683node m54774205683nodes_102 m54774205683nodes_112)) (@treeBlock_merge 123 20 21 m54774205683node (@treeBlock_merge 123 10 10 m54774205683node m54774205683nodes_123 m54774205683nodes_133) (@treeBlock_merge 143 10 11 m54774205683node m54774205683nodes_143 m54774205683nodes_153)))) (@treeBlock_merge 164 82 82 m54774205683node (@treeBlock_merge 164 41 41 m54774205683node (@treeBlock_merge 164 20 21 m54774205683node (@treeBlock_merge 164 10 10 m54774205683node m54774205683nodes_164 m54774205683nodes_174) (@treeBlock_merge 184 10 11 m54774205683node m54774205683nodes_184 m54774205683nodes_194)) (@treeBlock_merge 205 20 21 m54774205683node (@treeBlock_merge 205 10 10 m54774205683node m54774205683nodes_205 m54774205683nodes_215) (@treeBlock_merge 225 10 11 m54774205683node m54774205683nodes_225 m54774205683nodes_235))) (@treeBlock_merge 246 41 41 m54774205683node (@treeBlock_merge 246 20 21 m54774205683node (@treeBlock_merge 246 10 10 m54774205683node m54774205683nodes_246 m54774205683nodes_256) (@treeBlock_merge 266 10 11 m54774205683node m54774205683nodes_266 m54774205683nodes_276)) (@treeBlock_merge 287 20 21 m54774205683node (@treeBlock_merge 287 10 10 m54774205683node m54774205683nodes_287 m54774205683nodes_297) (@treeBlock_merge 307 10 11 m54774205683node m54774205683nodes_307 m54774205683nodes_317)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m54774205683lower : Lower 54774205683 m54774205683stock 18254398690 10 :=
  checkedBound (bounds := m54774205683bounds) (count := 328) (fuel := 9) (forest := m54774205683forest) (moves := #[]) (chart := none) (links := m54774205683links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m12848241lower) m37580966115lower) m20406075411lower) m54774205632lower) m52626197617lower) m13372659lower) m20406076627lower) m37590141155lower) m53700201650lower) m54760836339lower) m54774202419lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m54774205683roots m54774205683nodes
def m55629843699stock : List Nat := [51, 3264, 13369344, 855638016, 1090781249, 2181562498, 17452499984, 34904999968, 54760833024]
def m55629843699fact : Nat × List Nat × Nat × Nat := (55629843699, m55629843699stock, 11, 18287953122)
def m55629843699bounds : BoundsList := [m54774205683fact]
def m55629843699forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m55629843699links : LinksFn := fun _ _ => none
def m55629843699chart : Option RowChart := some ⟨[1, 5, 6, 7, 10, 18, 19, 25, 30, 34, 1, 1, 0, 4, 11, 22, 23, 24, 28, 29, 31, 35, 0, 0], by decide⟩
def m55629843699root := rootAt 55629843699 18287953122 m55629843699stock 10 0 m55629843699bounds m55629843699forest #[] m55629843699chart m55629843699links
def m55629843699node := nodeAt 55629843699 18287953122 m55629843699stock 10 0 m55629843699bounds m55629843699forest #[] m55629843699chart m55629843699links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55629843699roots_0 : treeBlock 0 256 m55629843699root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55629843699roots_256 : treeBlock 256 256 m55629843699root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55629843699roots : treeBlock 0 512 m55629843699root = true := (@treeBlock_merge 0 256 256 m55629843699root m55629843699roots_0 m55629843699roots_256)
theorem m55629843699nodes : treeBlock 0 0 m55629843699node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m55629843699lower : Lower 55629843699 m55629843699stock 18287953122 11 :=
  checkedBound (bounds := m55629843699bounds) (count := 0) (fuel := 10) (forest := m55629843699forest) (moves := #[]) (chart := m55629843699chart) (links := m55629843699links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m54774205683lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m55629843699roots m55629843699nodes
def m38177343715stock : List Nat := [35, 2240, 9175040, 587202560, 1090781249, 2181562498, 34904999968, 37580963840]
def m38177343715fact : Nat × List Nat × Nat × Nat := (38177343715, m38177343715stock, 9, 1108082914)
def m38177343715bounds : BoundsList := [m38177341475fact]
def m38177343715forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m38177343715links : LinksFn := fun _ _ => none
def m38177343715root := rootAt 38177343715 1108082914 m38177343715stock 8 0 m38177343715bounds m38177343715forest #[] none m38177343715links
def m38177343715node := nodeAt 38177343715 1108082914 m38177343715stock 8 0 m38177343715bounds m38177343715forest #[] none m38177343715links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m38177343715roots_0 : treeBlock 0 256 m38177343715root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m38177343715roots : treeBlock 0 256 m38177343715root = true := m38177343715roots_0
theorem m38177343715nodes : treeBlock 0 0 m38177343715node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m38177343715lower : Lower 38177343715 m38177343715stock 1108082914 9 :=
  checkedBound (bounds := m38177343715bounds) (count := 0) (fuel := 8) (forest := m38177343715forest) (moves := #[]) (chart := none) (links := m38177343715links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m38177341475lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m38177343715roots m38177343715nodes
def m11998593739stock : List Nat := [11, 704, 2883584, 184549376, 1090781249, 2181562498, 8726249992, 11811160064]
def m11998593739fact : Nat × List Nat × Nat × Nat := (11998593739, m11998593739stock, 9, 1242300610)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11998593739lower : Lower 11998593739 m11998593739stock 1242300610 9 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x821c66c2082658, 0x4d2082082082242, 0xc2082040542082, 0x8420827de]) 6 i.val)) m38177343715lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11998593728stock : List Nat := [704, 2883584, 184549376, 1090781248, 2181562496, 8726249984, 11811160064]
def m11998593728fact : Nat × List Nat × Nat × Nat := (11998593728, m11998593728stock, 8, 1242300608)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11998593728lower : Lower 11998593728 m11998593728stock 1242300608 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x1c66c0000658, 0x4d2000000000240, 0x540000, 0x8400007de]) 6 i.val)) m37590141155lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m46903593664stock : List Nat := [2752, 11272192, 721420288, 1090781248, 2181562496, 8726249984, 34904999936, 46170898432]
def m46903593664fact : Nat × List Nat × Nat × Nat := (46903593664, m46903593664stock, 8, 1242300608)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593664lower : Lower 46903593664 m46903593664stock 1242300608 8 :=
  inheritedLower (cut := 11998593728) (by decide +kernel) (by decide +kernel) (by decide +kernel) m11998593728lower
def m46182173419stock : List Nat := [43, 2752, 11272192, 1074004033, 2148008066, 8592032264, 34368129056, 46170898432]
def m46182173419fact : Nat × List Nat × Nat × Nat := (46182173419, m46182173419stock, 8, 1074528482)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46182173419lower : Lower 46182173419 m46182173419stock 1074528482 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c21c6082082082, 0x4d2082082082242, 0xc21420405425c2, 0x8428c27de]) 6 i.val)) m46903593664lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11995710155stock : List Nat := [11, 704, 184549376, 1090519105, 2181038210, 8724152840, 11811160064]
def m11995710155fact : Nat × List Nat × Nat × Nat := (11995710155, m11995710155stock, 8, 1241514178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11995710155lower : Lower 11995710155 m11995710155stock 1241514178 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x820826c2082658, 0x1c6082082082082, 0xc2082040242082, 0x8420827de]) 6 i.val)) m38177341475lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m11998593035stock : List Nat := [11, 2883584, 184549376, 1090781185, 2181562370, 8726249480, 11811160064]
def m11998593035fact : Nat × List Nat × Nat × Nat := (11998593035, m11998593035stock, 8, 1242300418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m11998593035lower : Lower 11998593035 m11998593035stock 1242300418 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x820826c2082658, 0x4d2082082082082, 0xc2082040542082, 0x8420827de]) 6 i.val)) m38177341475lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m46903593707stock : List Nat := [43, 2752, 11272192, 721420288, 1090781249, 2181562498, 8726249992, 34904999968, 46170898432]
def m46903593707fact : Nat × List Nat × Nat × Nat := (46903593707, m46903593707stock, 11, 1242300642)
def m46903593707bounds : BoundsList := [m46903590955fact, m46892321515fact, m38177343715fact, m11998593739fact, m46903593664fact, m46182173419fact, m45812812458fact, m11995710155fact, m11998593035fact, m11998593728fact, m37590141155fact, m38177341475fact]
def m46903593707forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 115 then (if Nat.blt i 57 then (if Nat.blt i 28 then (unpack (packDigits [0x4008068021ff00, 0xb008c5804015818, 0x80200380d40e4, 0x3b10020c821064, 0x1d29a0e94c07026, 0x26291002001bd30, 0x4a108190440c802, 0x1305808206c4110, 0x982c94d164a60b0, 0x4a08d81340de]) 21 i) else (unpack (packDigits [0x100792803a93503, 0x8206f4c1d4a60eb, 0xc037a6112530892, 0x13a508940864a94, 0xd29a06c422549a, 0x6c402b4a015a538, 0x7a601b100b989c0, 0x8d0c40386263d30, 0x6a6a04c027a7019, 0xe354a69aa530d92, 0xc4]) 21 (i - 28))) else (if Nat.blt i 86 then (unpack (packDigits [0xd30ed89874c4102, 0x9a052583a62c1d3, 0x80292c1fb160fd8, 0x2131010d89c84c5, 0x1d8b404c59027a7, 0x4f5a027a623b131, 0x4a4a6496009e989, 0x968092809a0284d, 0x80a40105101b00c, 0xc536202a00414c0, 0xf4]) 21 (i - 57)) else (unpack (packDigits [0xc7149898ae04c52, 0x98b4c4c5a49aac8, 0xd594a12ea53165e, 0x3098d949898b294, 0x91882a5258614ac, 0xec4d5292c323d61, 0x62c2949619deb0c, 0xd39a989cd464e6a, 0xb0a4f585262ca93, 0x72026388131464, 0x1]) 21 (i - 86)))) else (if Nat.blt i 173 then (if Nat.blt i 144 then (unpack (packDigits [0x961c5e98e831c71, 0x50a2f587702c28c, 0x87a7ac3d3105e4c, 0xbcb139f58b0f325, 0x5284a2f587962c, 0x8f4d51ab240b192, 0x7aca8d592124c90, 0xd9146ac90f26487, 0xb514f5a8a4ad453, 0x45193228bd95464, 0x156]) 21 (i - 115)) else (unpack (packDigits [0x136480212204c01, 0x832a340921a0498, 0xd924a64ba50648c, 0xc8a53668c992294, 0x58b322c589c626, 0xf64a019bcf8c70, 0x4a0d18d027e4c94, 0x5368de994894ca4, 0x9d46f4ca3626d1a, 0xcac1a6558d067de, 0x94]) 21 (i - 144))) else (if Nat.blt i 202 then (unpack (packDigits [0xd62ad8995894dac, 0xb156c59ab62c558, 0x1b51accfc962ade, 0x5c24de7d8996cc4, 0xed8833f264b8632, 0x6c58bb6265e3132, 0x62c4fc962edeb17, 0x13b0529f8234fc1, 0xb53ec599f620623, 0xa9f7ac4fb1331d8, 0xf5]) 21 (i - 173)) else (unpack (packDigits [0xd333069802f4cca, 0xb19ec4dcc4a6e68, 0x8cc62ce649633d8, 0x6ab10c064b59925, 0x61e9a03570d57b8, 0xf64d87ac6cbd63, 0x7b200d593624c9b, 0xd3381eb5bcc5bde, 0xb1c6f66017b280b, 0x8e693300c99005e, 0x125]) 21 (i - 202))))) i; (w &&& 255, w >>> 8)
def m46903593707cert : MoveCertificate := [([([(46892318763, 0), (2752, 12)], [(11272192, 12)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x5484d21440c2040, 0x1c64503ce34c5ca, 0x75c6da6582d6254, 0x8e28607de]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x5484d21440c2040, 0x1c64503ce34c5ca, 0x75c6da6582d6254, 0x8e28607de]) 6 i.val))), ([([(3222012096, 0), (8592032256, 2), (32, 22), (3, 24), (8, 26)], [(536870912, 26), (50331648, 24), (134217728, 22), (34368129024, 2)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81c66c4742658, 0x4d24503ce34c24a, 0xdc15a0405565d4, 0x8628e07de]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81c66c4742658, 0x4d24503ce34c24a, 0xdc15a0405565d4, 0x8628e07de]) 6 i.val))), ([([(3221225472, 0), (8589934592, 2), (2048, 10), (192, 12), (512, 14), (32, 22), (3, 24), (8, 26)], [(536870912, 26), (50331648, 24), (134217728, 22), (8388608, 14), (786432, 12), (2097152, 10), (34359738368, 2)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x5c84d26c4742658, 0x1c64503ce34c54a, 0xdc15a0402562d4, 0x8628e07de]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x5c84d26c4742658, 0x1c64503ce34c54a, 0xdc15a0402562d4, 0x8628e07de]) 6 i.val)))]
def m46903593707links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 116 then (if Nat.blt i 58 then (if Nat.blt i 29 then (unpack (packDigits [0x85a0b2c01a8001, 0xc0a180030005c2, 0xe001c0038006a3, 0xec21d043908701, 0x104220804008784, 0x11c021144200840, 0x128a248448088e1, 0x9e0]) 15 i) else (unpack (packDigits [0x15042a0053089e4, 0x16c22d805720ac1, 0x188030846100b85, 0x1b0035086338c41, 0x1bcc37806c18d80, 0x1dc43b807700ea2, 0x20043f847d10f24, 0x1041]) 15 (i - 29))) else (if Nat.blt i 87 then (unpack (packDigits [0x230845848911066, 0x25c44b049221202, 0x27c44f049c11323, 0x2ac25504a719426, 0x2d885910b109585, 0x2fda5e0cbb09741, 0x36406c04d61198a, 0x1b21]) 15 (i - 58)) else (unpack (packDigits [0x39446ea0dc09b42, 0x3a407388e701ce0, 0x3c007708eb19d22, 0x3d027984f019e00, 0x3e887c84f809ea3, 0x40087f84fe09fc0, 0x44428691082a084, 0x2240]) 15 (i - 87)))) else (if Nat.blt i 174 then (if Nat.blt i 145 then (unpack (packDigits [0x46088b09150a243, 0x4b02948d1e5a382, 0x4c8698852e1a5a1, 0x4f829e853a1a6a5, 0x51c8a28943127e4, 0x5502a7954d12962, 0x578cac955712aa2, 0x2c87]) 15 (i - 116)) else (unpack (packDigits [0x5d00b9856f22d64, 0x5dc0bb057602e82, 0x5f04bd857912ee2, 0x660ac1597f1afc1, 0x6a06d0219f0b3a2, 0x6bc2d60dac03561, 0x6f0cda21b30b603, 0x3842]) 15 (i - 145))) else (if Nat.blt i 203 then (unpack (packDigits [0x7286e38dc60b882, 0x7516e909d0139a3, 0x7984f095e103be2, 0x7e42fa15e95bd01, 0x82150211ff2bf45, 0x86c50b161414242, 0x8cd5188a2d243b0, 0x47a5]) 15 (i - 174)) else (unpack (packDigits [0x9401268e444c842, 0x95cb2b065414a04, 0x9a07311a6014b84, 0x9f853c966d64d62, 0xa4d14716873d007, 0xa9e1520e9e35363, 0xb20f5fa6bc1d6e5, 0x59e3]) 15 (i - 203))))) (fun i : Nat => if Nat.blt i 361 then (if Nat.blt i 180 then (if Nat.blt i 90 then (if Nat.blt i 45 then (unpack (packDigits [0xd80101a0001ff, 0x613c31c24009828, 0x2cc99658d60cb1a, 0x4da0149a7966587, 0x9a8c43a412b1282, 0x5ec96bbd64d77a6, 0x90e27b31c2f6537, 0xc95643964cc7249, 0x98010042e5ab35, 0x439620a6834c0d0, 0xac591058b01f313, 0xb024bd684662d08, 0x301589f25a12e4, 0x4103c0800300d4, 0x20e24d41a02682a, 0x94a684894c08528, 0x4c0b589c1525382, 0x5ef]) 23 i) else (unpack (packDigits [0xc9600462c066f4e, 0x601604c01c08002, 0x39e9806a5340c4a, 0x100093208106400, 0x10034029880053, 0xc5205010009020, 0x4134a102464104, 0x22628044c800a31, 0x2980b01300701a0, 0x197a603094d05d, 0x40340240680400a, 0x820b01000b01a01, 0x197a600894d06d2, 0x94c075280080100, 0x80f3100207a603e, 0xe4a003cc4004406, 0x4c0752680d81341, 0x449]) 23 (i - 45))) else (if Nat.blt i 135 then (unpack (packDigits [0xa41e49a046f4c, 0x104a04305c06a06, 0x9d268143108264a, 0x1000d01a84e9340, 0x804d060082090, 0xde981125001f49a, 0xd02c62005694008, 0x5cc400ad2800980, 0x820700d4050158, 0x42049a86063d064, 0x46340c403811a50, 0x801731002c4a006, 0x374a686a93503c0, 0x94c0400801c3138, 0x80901001101a06c, 0xc0080260340d926, 0x4c4d46981a81301, 0x74c]) 23 (i - 90)) else (unpack (packDigits [0x80403d92c078c58, 0x803c0100ede980e, 0xd86801b01001f00, 0x13020008076f4c4, 0x74c400840201db, 0x80202049603f62c, 0x403b62004601008, 0x88f4e10989c1200, 0x2021b100260080, 0x4362005001009c, 0xe34c0dc09814804, 0xb01fb1303c62026, 0x476260540101024, 0x100ac020243d30, 0x1c01002d008058, 0xa7a608ec4c4e068, 0x490bc0201700404, 0x989]) 23 (i - 135)))) else (if Nat.blt i 270 then (if Nat.blt i 225 then (unpack (packDigits [0x404062687ac41, 0x29a32813405018, 0xc80201880704e4a, 0xd30486260660100, 0xe004c144020253, 0x86b0b80d307602c, 0x34804a10f06285d, 0x12f64219eb241bd, 0xac84749908d7b29, 0x560260a404023e, 0x6c41180c6c2c0c7, 0xb234b160666268c, 0x6f92c0dcf581b58, 0xc40155e98298040, 0x9298040540080a8, 0x301a4a801015d89, 0x4116526b2981005, 0x4b29]) 23 (i - 180)) else (unpack (packDigits [0xb1305e4a68b894c, 0x60b4c4c97de982f, 0x758842ea5085b7a, 0xd25a7a60b4c4c9, 0xb494196d26b2a0, 0x4638314960614ac, 0x706592c0c8f5816, 0xb231c16c6382d0c, 0x638344960677ac4, 0x85c18e4b431c96c, 0x8f4e1ad89c35193, 0x392e8c705d18e0d, 0x647ac0c26341786, 0x31c15c080344960, 0x323134676208be, 0x231b4be31c15408, 0x401a189a32b1046, 0xa40]) 23 (i - 225))) else (if Nat.blt i 315 then (unpack (packDigits [0xc9607318e0e204c, 0xa60341c80203a, 0x500683a3d307202, 0x1007418e0aa0401, 0x4e631c158098b88, 0x6382b8100777ac, 0x30730200b00109d, 0xe634c5cc6813981, 0x8b13cb13479620e, 0x7f7ac0fcc591f1, 0x4f581640213fc96, 0x202d00407b92c0f, 0x7d6270b801016c0, 0x101740213ebd38, 0x13d49607a7ac0bc, 0x41a04e804017c02, 0x101e989b3db1077, 0xc00]) 23 (i - 270)) else (unpack (packDigits [0x804082ab2102c64, 0x40c601018802030, 0x16ac84249907931, 0x407a3140c80102, 0xcc0101ecc50328, 0x2ac843c99279314, 0x427b3140ce01022, 0xd20109e8c503400, 0xeb44525687c3140, 0x6a00811925a22d, 0x80101f4c5035804, 0x503680427d3140d, 0x849321029401f8c, 0x4c1b8020445590, 0xa3f98a1771a60ee, 0xf008108f5921de9, 0x285d46983a81306, 0x824a14fe6]) 23 (i - 315))))) else (if Nat.blt i 541 then (if Nat.blt i 451 then (if Nat.blt i 406 then (unpack (packDigits [0x8040887ac90af4d, 0xc936c4d264c9848, 0x506804901349d62, 0xd00984a692c9412, 0x12a64124c082498, 0xd2804a8d00974a6, 0x409a4a692801025, 0x38c582580204a80, 0xc984c0040970081, 0x802014138c4c268, 0xe3372440802880a, 0x98550d04a21a013, 0xb41acd5434da886, 0x64c944c550118a0, 0xa5d3104b749bd22, 0x562c980c58ae989, 0x5a321eb0633168c, 0x192f]) 23 (i - 361)) else (unpack (packDigits [0x80a2c992d591258, 0x2140f6480cc5001, 0x1005150d590a193, 0x7a053144086280, 0xcac31e83c638290, 0xd89a532534a34a0, 0x70a97a7150f4c29, 0x4af4c291299080c, 0x281090c721118e1, 0xa1418e14af4c291, 0xa94195c63c2a807, 0x980300a21318e14, 0x1531415e3582ac6, 0xf582c58b2583162, 0x8038070b392c164, 0xd4a695894c81c63, 0x1cab9e98573130a, 0x100]) 23 (i - 406))) else (if Nat.blt i 496 then (unpack (packDigits [0x8c700900e41031c, 0xe01601c82863904, 0x30051573d321618, 0xa2173141583400, 0x4306282b4698068, 0x80510c98a0ae1a0, 0x1a01455c34c03, 0x5e34c2bc6804901, 0x8834919321a3145, 0xa062cd6ac4d2d5, 0x6628aca4b0593d6, 0x503000a0b662643, 0xb9932170c64980c, 0x6281840515cd590, 0x40e00a2623144c2, 0x51acd4634c18c05, 0x4c998c551098a0b, 0x52c6]) 23 (i - 451)) else (unpack (packDigits [0x3d60bd62c176c4c, 0x683a0282fe4b05f, 0xf18990e98a0b61a, 0xa21e314578f4c2, 0x444628a906800f8, 0x555e3d3297320, 0xaa2331454a34019, 0x400282f18813418, 0x8993398a8650150, 0x469015048028af1, 0x234fac0682580cd, 0x9f3498aa2431418, 0xc37a7186c4e3092, 0x28894c501280a2, 0x41300a26a3140d4, 0xc3154506281ac05, 0x2809c0506231026, 0x44e6]) 23 (i - 496)))) else (if Nat.blt i 631 then (if Nat.blt i 586 then (unpack (packDigits [0x1006d015052028, 0x61623412986804c, 0x806b3588d36a61a, 0x9326d3154526282, 0x17ac402e126b4c1, 0xa4b05f3d62bd626, 0x322a314054028af, 0x56028b1de9863b1, 0x66e3700aa2c3140, 0x6b31a0d50340284, 0xe62a8bcc50590d3, 0x9b5fb104b949bcd, 0xa91a005a0282f98, 0xf4c31d8991998a2, 0x51718a02e014194, 0xc1a61443401c005, 0x4d9d8c551a18a0c, 0x19cc]) 23 (i - 541)) else (unpack (packDigits [0xc968d292c1a2c59, 0x6ee231e1c403c69, 0xd4c50518d00cd4a, 0xcd0d092c19ec588, 0x14a3408d8c50520, 0xcc50668d30a61a0, 0xa8d092c19ec4c8d, 0xee62a2a06803a80, 0xc50548d00d0626c, 0xb718e1000348e0, 0xd570355ee14024d, 0x384080d2d6c381a, 0xb918e5029342e06, 0x360e40694124d0, 0x1670d60ba18e106, 0x649b47c934f38cb, 0x64361eb14da5628, 0x1b4f]) 23 (i - 586))) else (if Nat.blt i 676 then (unpack (packDigits [0xd0dcab21b7264, 0xc4749342ec6381d, 0xf06396cc960d97a, 0xc703c01a4769342, 0x79e64cb3c6985e8, 0x64b14e25323f49a, 0x30be18e108036b6, 0x80934f40c99680d, 0x686cbd328849b4, 0x8bf18e10a0360f4, 0x2034b65eb143a4d, 0x68600c708901b08, 0xde62dd129369052, 0x34b7e4b46fbd68, 0x94524d0c218e114, 0x318e11603610806, 0x4ca3126d2224d0c, 0x1c0f]) 23 (i - 631)) else (unpack (packDigits [0xa4d0c418e086034, 0x611a03611406921, 0x44698628c709d02, 0x961d13265a23583, 0x51a936915269e89, 0x9e986ab1069d4ac, 0x90db9325b4f5836, 0x8c31c1180696dd5, 0x4b071bd624649a1, 0xc718e08e034b8e, 0x31c23806d2424d, 0x69e91932d21a619, 0xd6621d1e93692d2, 0x3436deb36e3d34, 0x9698d30c918e092, 0x37ac49e934f4cc9, 0x1c128068734960e, 0x24a49a1943]) 23 (i - 676)))))) 5 13 6 p t).map (fun q => (q.1 &&& 255, q.1 >>> 8))
def m46903593707chart : Option RowChart := some ⟨[1, 5, 6, 7, 18, 19, 25, 27, 30, 1, 1, 1, 0, 3, 9, 11, 21, 23, 24, 29, 31, 33, 35, 0], by decide⟩
def m46903593707root := rootAt 46903593707 1242300642 m46903593707stock 10 231 m46903593707bounds m46903593707forest (dagMoves m46903593707cert) m46903593707chart m46903593707links
def m46903593707node := nodeAt 46903593707 1242300642 m46903593707stock 10 231 m46903593707bounds m46903593707forest (dagMoves m46903593707cert) m46903593707chart m46903593707links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707roots_0 : treeBlock 0 256 m46903593707root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707roots_256 : treeBlock 256 256 m46903593707root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707roots : treeBlock 0 512 m46903593707root = true := (@treeBlock_merge 0 256 256 m46903593707root m46903593707roots_0 m46903593707roots_256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_0 : treeBlock 0 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_7 : treeBlock 7 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_14 : treeBlock 14 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_21 : treeBlock 21 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_28 : treeBlock 28 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_35 : treeBlock 35 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_42 : treeBlock 42 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_49 : treeBlock 49 8 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_57 : treeBlock 57 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_64 : treeBlock 64 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_71 : treeBlock 71 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_78 : treeBlock 78 8 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_86 : treeBlock 86 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_93 : treeBlock 93 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_100 : treeBlock 100 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_107 : treeBlock 107 8 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_115 : treeBlock 115 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_122 : treeBlock 122 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_129 : treeBlock 129 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_136 : treeBlock 136 8 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_144 : treeBlock 144 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_151 : treeBlock 151 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_158 : treeBlock 158 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_165 : treeBlock 165 8 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_173 : treeBlock 173 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_180 : treeBlock 180 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_187 : treeBlock 187 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_194 : treeBlock 194 8 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_202 : treeBlock 202 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_209 : treeBlock 209 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_216 : treeBlock 216 7 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes_223 : treeBlock 223 8 m46903593707node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707nodes : treeBlock 0 231 m46903593707node = true := (@treeBlock_merge 0 115 116 m46903593707node (@treeBlock_merge 0 57 58 m46903593707node (@treeBlock_merge 0 28 29 m46903593707node (@treeBlock_merge 0 14 14 m46903593707node (@treeBlock_merge 0 7 7 m46903593707node m46903593707nodes_0 m46903593707nodes_7) (@treeBlock_merge 14 7 7 m46903593707node m46903593707nodes_14 m46903593707nodes_21)) (@treeBlock_merge 28 14 15 m46903593707node (@treeBlock_merge 28 7 7 m46903593707node m46903593707nodes_28 m46903593707nodes_35) (@treeBlock_merge 42 7 8 m46903593707node m46903593707nodes_42 m46903593707nodes_49))) (@treeBlock_merge 57 29 29 m46903593707node (@treeBlock_merge 57 14 15 m46903593707node (@treeBlock_merge 57 7 7 m46903593707node m46903593707nodes_57 m46903593707nodes_64) (@treeBlock_merge 71 7 8 m46903593707node m46903593707nodes_71 m46903593707nodes_78)) (@treeBlock_merge 86 14 15 m46903593707node (@treeBlock_merge 86 7 7 m46903593707node m46903593707nodes_86 m46903593707nodes_93) (@treeBlock_merge 100 7 8 m46903593707node m46903593707nodes_100 m46903593707nodes_107)))) (@treeBlock_merge 115 58 58 m46903593707node (@treeBlock_merge 115 29 29 m46903593707node (@treeBlock_merge 115 14 15 m46903593707node (@treeBlock_merge 115 7 7 m46903593707node m46903593707nodes_115 m46903593707nodes_122) (@treeBlock_merge 129 7 8 m46903593707node m46903593707nodes_129 m46903593707nodes_136)) (@treeBlock_merge 144 14 15 m46903593707node (@treeBlock_merge 144 7 7 m46903593707node m46903593707nodes_144 m46903593707nodes_151) (@treeBlock_merge 158 7 8 m46903593707node m46903593707nodes_158 m46903593707nodes_165))) (@treeBlock_merge 173 29 29 m46903593707node (@treeBlock_merge 173 14 15 m46903593707node (@treeBlock_merge 173 7 7 m46903593707node m46903593707nodes_173 m46903593707nodes_180) (@treeBlock_merge 187 7 8 m46903593707node m46903593707nodes_187 m46903593707nodes_194)) (@treeBlock_merge 202 14 15 m46903593707node (@treeBlock_merge 202 7 7 m46903593707node m46903593707nodes_202 m46903593707nodes_209) (@treeBlock_merge 216 7 8 m46903593707node m46903593707nodes_216 m46903593707nodes_223)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m46903593707lower : Lower 46903593707 m46903593707stock 1242300642 11 :=
  checkedBound (bounds := m46903593707bounds) (count := 231) (fuel := 10) (forest := m46903593707forest) (moves := (dagMoves m46903593707cert)) (chart := m46903593707chart) (links := m46903593707links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m38177341475lower) m37590141155lower) m11998593728lower) m11998593035lower) m11995710155lower) m45812812458lower) m46182173419lower) m46903593664lower) m11998593739lower) m38177343715lower) m46892321515lower) m46903590955lower) (dagMovesOfCheck (cert := m46903593707cert) (by decide +kernel)) (by decide +kernel) (by decide +kernel) m46903593707roots m46903593707nodes
def m29451093723stock : List Nat := [27, 1728, 7077888, 452984832, 1090781249, 2181562498, 8726249992, 17452499984, 28991029248]
def m29451093723fact : Nat × List Nat × Nat × Nat := (29451093723, m29451093723stock, 11, 18422170818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29451093723lower : Lower 29451093723 m29451093723stock 18422170818 11 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x821c66dc082658, 0x4d208208208224a, 0xc4082040556082, 0x8620827de]) 6 i.val)) m55629843699lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m29451093696stock : List Nat := [1728, 7077888, 452984832, 1090781248, 2181562496, 8726249984, 17452499968, 28991029248]
def m29451093696fact : Nat × List Nat × Nat × Nat := (29451093696, m29451093696stock, 10, 18422170816)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m29451093696lower : Lower 29451093696 m29451093696stock 18422170816 10 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x1c66dc000658, 0x4d200000000024a, 0x556000, 0x8620007de]) 6 i.val)) m54774205683lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m64356093632stock : List Nat := [3776, 15466496, 989855744, 1090781248, 2181562496, 8726249984, 17452499968, 34904999936, 63350767616]
def m64356093632fact : Nat × List Nat × Nat × Nat := (64356093632, m64356093632stock, 10, 18422170816)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093632lower : Lower 64356093632 m64356093632stock 18422170816 10 :=
  inheritedLower (cut := 29451093696) (by decide +kernel) (by decide +kernel) (by decide +kernel) m29451093696lower
def m63366237947stock : List Nat := [59, 3776, 15466496, 1074004033, 2148008066, 8592032264, 17184064528, 34368129056, 63350767616]
def m63366237947fact : Nat × List Nat × Nat × Nat := (63366237947, m63366237947stock, 10, 18254398690)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m63366237947lower : Lower 63366237947 m63366237947stock 18254398690 10 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c21c6082082082, 0x4d208208208224a, 0xc41420405565c2, 0x8628c27de]) 6 i.val)) m64356093632lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m20724843712stock : List Nat := [1216, 4980736, 318767104, 1090781248, 2181562496, 17452499968, 20401094656]
def m20724843712fact : Nat × List Nat × Nat × Nat := (20724843712, m20724843712stock, 8, 18287953088)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20724843712lower : Lower 20724843712 m20724843712stock 18287953088 8 := by
  apply lowerRelabelMasked (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x1c601c000658, 0x4d200000000000a, 0x16000, 0x220007de]) 6 i.val)) m20406076627lower
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def m20724843731stock : List Nat := [19, 1216, 4980736, 318767104, 1090781249, 2181562498, 17452499984, 20401094656]
def m20724843731fact : Nat × List Nat × Nat × Nat := (20724843731, m20724843731stock, 9, 18287953090)
def m20724843731bounds : BoundsList := [m20724843712fact]
def m20724843731forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m20724843731links : LinksFn := fun _ _ => none
def m20724843731root := rootAt 20724843731 18287953090 m20724843731stock 8 0 m20724843731bounds m20724843731forest #[] none m20724843731links
def m20724843731node := nodeAt 20724843731 18287953090 m20724843731stock 8 0 m20724843731bounds m20724843731forest #[] none m20724843731links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20724843731roots_0 : treeBlock 0 256 m20724843731root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20724843731roots : treeBlock 0 256 m20724843731root = true := m20724843731roots_0
theorem m20724843731nodes : treeBlock 0 0 m20724843731node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m20724843731lower : Lower 20724843731 m20724843731stock 18287953090 9 :=
  checkedBound (bounds := m20724843731bounds) (count := 0) (fuel := 8) (forest := m20724843731forest) (moves := #[]) (chart := none) (links := m20724843731links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m20724843712lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m20724843731roots m20724843731nodes
def m64356093691stock : List Nat := [59, 3776, 15466496, 989855744, 1090781249, 2181562498, 8726249992, 17452499984, 34904999968, 63350767616]
def m64356093691fact : Nat × List Nat × Nat × Nat := (64356093691, m64356093691stock, 13, 18422170850)
def m64356093691bounds : BoundsList := [m64356089915fact, m64340627195fact, m63265312442fact, m55629843699fact, m46903593707fact, m29451093723fact, m64356093632fact, m63366237947fact, m29451093696fact, m54774205683fact, m11998593739fact, m20724843731fact, m28360312474fact, m38177343715fact, m29444015835fact, m29451091995fact, m46892321515fact, m55629840435fact]
def m64356093691forest : ForestFn := fun i => let w := (fun i : Nat => if Nat.blt i 373 then (if Nat.blt i 186 then (if Nat.blt i 93 then (if Nat.blt i 46 then (unpack (packDigits [0x8008068008ffc00, 0x28cd40402700605, 0xac00a6590146800, 0x10682023120087, 0x3d600b32c016629, 0xc809258038c8202, 0x1189808a5680432, 0x8ac037ad008f580, 0x2a658058c980a9, 0x8c9c0c9904034b2, 0xd41932d032f5806, 0x329590652b00ea4, 0x28010bd541962d0, 0x2492c832f58085, 0xc965098c9e01bd5, 0x6a01996c0393204, 0x2a4ac8549580a92, 0x18b4152568]) 23 i) else (unpack (packDigits [0x40c129e01c9642a, 0x1a500324ab80756, 0xad806c5a0d12b20, 0xe18b401b160364, 0x496c0392c806f4d, 0xf87a3400f06b001, 0xf86b01f8d083e18, 0xcdc3d19987a6580, 0x8af5410ccb2218, 0x46861e990045020, 0xd84a31487a34f0f, 0x9464d128c982518, 0xc6e1ea5384a3270, 0xc3d32187a658140, 0xa64d0f4c6829992, 0x982b993c3d4a70a, 0x594a08b294e0f52, 0xc4f0f58861eb104]) 23 (i - 46))) else (if Nat.blt i 139 then (unpack (packDigits [0xc17cc561e3d3c3d, 0xe25905f32c0c064, 0x9a8c665a18cc821, 0x18d2b231a560654, 0x8100697aa8c6c5a, 0xd87864f0f128034, 0xb92b03724d43c32, 0x1686e4ad0dc9591, 0xe89570f129e1e3, 0x18b43b25643c4a0, 0x683c62c0f095b0f, 0x525b0f1e9a3d31, 0xc9c3f18ac7d3260, 0x7e4ac0fc6641fc, 0xac6420cc7e3ea59, 0xb4432590853218f, 0x8993010a965214c, 0x1298448130]) 23 (i - 93)) else (unpack (packDigits [0x82312b046196c7d, 0x7a5088f49a8fb25, 0x2012494e2452984, 0x25529a47bd38916, 0xbd38974ac11e958, 0x613495a23d2b247, 0x3de984e31688f7a, 0x5909f4a18fb25a2, 0x14495828529a3ea, 0x52b450a564a14a7, 0x30a762d14294c29, 0x549571f64b450bd, 0x2b0552560ab4a01, 0x7d6321549582b5, 0x201c2c4c9658256, 0x805898d0b118e16, 0xb732796064c2c4c, 0x9412e529c583d30]) 23 (i - 139)))) else (if Nat.blt i 279 then (if Nat.blt i 232 then (unpack (packDigits [0x2e40505da524b9, 0xfb12cb0621172c4, 0x1a17e3342fc0685, 0x2c18985fa4d0bf3, 0x9924c67a7160c4f, 0xc8fa31c31c03863, 0x29e9865b168ca4a, 0x530ce4ad0fb25a3, 0x1a294e33988467a, 0xd88069a568ce620, 0x30ce62699cc4c34, 0xfaf5a339e9c673d, 0x4b06d3160da4ad8, 0xdd6269bac5a1f6, 0xaf5b1f5e9c6ebd3, 0xb071a4dc0292d0f, 0xe492c1ca9583912, 0x2ac8722590]) 23 (i - 186)) else (unpack (packDigits [0x38eac874b190e3, 0x6a53402c381c6c7, 0x2c1dc9583b92cc7, 0x3c98b078b104ed9, 0xd590f16321e3258, 0x9ecc643d98b276, 0xb6ac87b0130f893, 0xd30fc4ad1f6c643, 0x1f6f4c3f98b47db, 0x98cc76b194ed92d, 0x98ed92c204c5840, 0xf2613b64b082bd, 0x4c883b131070262, 0x50b4ad2175643b6, 0xac4c43409886c95, 0xc888a59c02ab31d, 0x146208055644458, 0xf4c4598b48ab161]) 23 (i - 232))) else (if Nat.blt i 326 then (unpack (packDigits [0xa4564b28ac96115, 0xdb1911b62ca2925, 0x2d23cc64452ac88, 0x4858cc8a3195149, 0x4961237b3229258, 0x3228c5a496ac88a, 0xa58c894316402ab, 0x19928632a50c5a4, 0x25cf664a18b0963, 0x2aca9455912892c, 0x31336318055664a, 0x675644d18c89a31, 0xee099b191376322, 0xd3b6320058704cd, 0x83284f00509e255, 0x989e25013c31427, 0x434ada769584f12, 0xf4c5158b49dc961]) 23 (i - 279)) else (unpack (packDigits [0x55224b49dbd3945, 0x10ca14901429295, 0x2c29af665318ca0, 0x5418cc0155994c9, 0xb169507a72a2c58, 0x62aac66541e98a9, 0x424b0a83d61557a, 0x19c029332a125a5, 0x556456dec8adb, 0xa4b4af49615e7b3, 0x6d614adac356400, 0xca04c006acc0131, 0xc56b38d31661a62, 0x16a31bacec485a0, 0xe64d59cc96b3996, 0x86b3a4dd67327ac, 0x66627ace94f59d2, 0x9435992b0b9a4dd]) 23 (i - 326))))) else (if Nat.blt i 560 then (if Nat.blt i 466 then (if Nat.blt i 419 then (unpack (packDigits [0x85dd29ab3259175, 0x32569774acaee95, 0xacacc9585ed2aeb, 0x599886b3256d664, 0x1961657adaccc5b, 0xbb04f5460d26ec1, 0x92b6c12565824a, 0x10d6562db04c4f6, 0x318c595958c8c53, 0x18ccc631958c632, 0x9191631acb56563, 0xcac675958cab2b1, 0xb0cb0160017b3a, 0xd98315b3003465c, 0x8643660cb0cd18d, 0x9acc192d9892c33, 0x9849bb3064f660c, 0x1eb0d1250d]) 23 (i - 373)) else (unpack (packDigits [0x8695886cc253d98, 0xc3d3598627b30f5, 0x14b5404e65de9ec, 0x6a9eb0d59961ab3, 0x1965aa92c35c641, 0xc354c4c6c52b4d5, 0xd526acbbd69aa7a, 0x569b54acb6a9586, 0xb2f2596d58b4daa, 0x529ecba591bb4a1, 0x1bf4abb2f5646f, 0x2ec5a7052b2cba5, 0x8b4cbb161c34adb, 0x1c77a7b2ef4d715, 0xf25965deb6cbc99, 0x6ee60d019692db2, 0xcf4a1b995647352, 0x96473e4b0e82561]) 23 (i - 419))) else (if Nat.blt i 513 then (unpack (packDigits [0x875129ae65591cf, 0xa2569d44acba895, 0x2d3a92597524b0e, 0x76d2b0eda55dcc9, 0x4969de4acb99564, 0x1b992587812b6e6, 0x918b6e65591e262, 0x961e67adb992587, 0xbd094f7a24b0e64, 0xa4b4e63d3de8627, 0x69ee62c3dac4165, 0xdd2587b9e98f7b1, 0x8b2f6c969ee92cb, 0x1edab23e8c647d1, 0xac657b64b4fbb19, 0xccf6c961fa6333d, 0xfeab23db2587f1e, 0xc4f65aaccf6b169]) 23 (i - 466)) else (unpack (packDigits [0x806ac901319201, 0x3316596c38402c7, 0x32c0cc5a81d8c90, 0x8198b105319a066, 0x55920692c418f66, 0x1b2d56681aacb03, 0x498c90931321163, 0x192156324235648, 0x32d870845ee108b, 0x9e990d316a19632, 0x21d7abc32f4e86, 0x3a6408746810e81, 0xeb10eb1021d4a04, 0xa1992c448f5b865, 0xc04089deab13496, 0xb1153d9a29632b2, 0x2d63332d5668a64, 0xc5a8b5e9d173162]) 23 (i - 513)))) else (if Nat.blt i 653 then (if Nat.blt i 606 then (unpack (packDigits [0xc8c98cd16bd3230, 0x6bd662d7ac464f4, 0x3345b25a8b64b11, 0x8e5ec91cb19d969, 0x49623c7b332d564, 0x247f26765a4b51e, 0x58b720d59196ab, 0xd3001ab332d25b9, 0x48e935918685228, 0x92b3235592477b2, 0x924a63249496492, 0x8cc649192cb2355, 0xac9234962506334, 0x245ab348cc5a94a, 0xaf6495926f2a8d6, 0xb32aa55e554a7ca, 0x5c627caa95b9552, 0x18b32ab192]) 23 (i - 560)) else (unpack (packDigits [0x39164b72ab16e55, 0x2e1c2619384c2c4, 0x32cc8c649918b32, 0x991ecb32319a646, 0xd59a64ab2cc9564, 0x84d8c649b18c722, 0x16acd37b19645c3, 0xd9645ab24e2c679, 0x48b5649d1ecf22b, 0x5eb73b316e76ab2, 0xe7a32600356691, 0xfac599eb0e13db1, 0x8cd3eb1967d6324, 0xa7dab2cfb5649f5, 0x8c64a118c73d559, 0xcd43b1967ac3850, 0x7aab2512c679eaa, 0x5649eaac945bd9e, 0x1]) 23 (i - 606))) else (if Nat.blt i 700 then (unpack (packDigits [0x69e9eb746b16e8d, 0x931069132c00356, 0xa6528c5aa4d8b14, 0xa498c94b3166927, 0x31969292d530c64, 0x3525258a6d8cd49, 0x46acd4949629d7b, 0x18e91638540c4fa, 0x544c64a8d899513, 0xd8b5533192917b8, 0x6ea67a754ef4ca9, 0x58f66aad8cb48bd, 0x8b157319a9192c5, 0x2b162d55cf4eabd, 0xcf58acd8cd573d3, 0xc95b319e917acd5, 0xb892c570f66a45e, 0xf4d0064cf48c96a]) 23 (i - 653)) else (unpack (packDigits [0x5af5ec95ebd92bc, 0xe4962c07b357af6, 0x38584f70b09ecb5, 0xaf2acd62bdc2bc9, 0x5592c87b9578f71, 0x9579271af24e15e, 0x3b0e15e5592cc93, 0xdbc01c39578f66b, 0x5a4f70b49eb168b, 0x6af968c9f2d1c38, 0x62d87b35aef7000, 0xb6f710064b56c49, 0xee400d592dc9395, 0xade92d5bef64b79, 0x6f72b7a4b170bd9, 0xe172bdcc019325c, 0x17b3dcf2700064, 0x566ba6ac974c9c8, 0x1]) 23 (i - 700)))))) i; (w &&& 1023, w >>> 10)
def m64356093691cert : MoveCertificate := [([([(20406076608, 0), (8592032256, 2), (32, 22), (19, 24), (8, 26)], [(536870912, 26), (318767104, 24), (134217728, 22), (34368129024, 2)])], (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81c66dc742658, 0x4d24503ce34c24a, 0xc415a0405565d4, 0x8628e07de]) 6 i.val)), (fun i : Fin 36 => Fin.ofNat 36 (unpack (packDigits [0x2c81c66dc742658, 0x4d24503ce34c24a, 0xc415a0405565d4, 0x8628e07de]) 6 i.val)))]
def m64356093691links : LinksFn := fun p t => (lookupIndexed (fun i : Nat => if Nat.blt i 374 then (if Nat.blt i 187 then (if Nat.blt i 93 then (if Nat.blt i 46 then (unpack (packDigits [0x7680bc0006c0001, 0x1f800f06068802, 0x4100007e103f0, 0x410c00860041102, 0x1c2088304400218, 0x409610481824001, 0x9e104f002704130, 0x5b002c8814120, 0x5c182e0016c20b6, 0x308017c40be00, 0x329019020c23061, 0x9c1a820d2106900, 0x1d000e800721035]) 17 i) else (unpack (packDigits [0x7083a881d020e80, 0x3ca01e400f0107, 0x214210010230810, 0x23c41145089084, 0xb82158209d7848b, 0x616000af0857802, 0x6c00b41059842c0, 0x50b6005b002d801, 0xbb005d802ec016c, 0x5d882ec017600, 0x5f002f4217a00bd, 0x80310618800be30, 0x32c019600c72063, 0x6580]) 17 (i - 46))) else (if Nat.blt i 140 then (unpack (packDigits [0x8668c33021961, 0x699834441a200d, 0xd0836801b210d90, 0x37801b820dc006, 0x84c1be20de086f0, 0x21d410e90873883, 0xde10ed1076043ac, 0x10f7207b043c0c1, 0x21080843f0a1f6, 0x88c08450820901, 0x8e8846c4236011a, 0x80490223e511f00, 0x4a8224e31251092, 0x9584]) 17 (i - 93)) else (unpack (packDigits [0xf4897804bc02583, 0x9d844e44270112, 0xf004f42278113c0, 0xc5004280013e109, 0x20228a314500a10, 0x29e114c18a48c5, 0xb2115900ac04541, 0x115c18ae0056842, 0x6610b11058042be, 0x10b4805a022d001, 0xbc005cca2d68169, 0x5e002f0017800, 0x5e882f4017810bc, 0xbf00]) 17 (i - 140)))) else (if Nat.blt i 280 then (if Nat.blt i 233 then (unpack (packDigits [0xf00bf805fc02fc1, 0xc20061002fe517, 0x204610030801840, 0x62c0312218520c, 0x60032a318b50c58, 0x344119a40cc086, 0x4821a400d18468c, 0x11a600d30069803, 0xaa40d40869c234c, 0x8dba46d4436431, 0xe20c70c238221c0, 0x84758a39e71c740, 0x77c23b831dc00ed]) 17 (i - 187)) else (unpack (packDigits [0x910f21478c23c03, 0xfe007e083d6d1e, 0x10080423f851fc0, 0x818a40a1202190, 0x304418020b09058, 0x2424021109070c8, 0x2a6213110980848, 0x421e010f0086c64, 0x28191118888043c, 0x117148b4245622, 0x1a808d404662233, 0x88f84470623519, 0x950449c62426120, 0x12b04]) 17 (i - 233))) else (if Nat.blt i 327 then (unpack (packDigits [0xa192c0896004ae1, 0x92f1897804ba125, 0x7849a8a4ca52640, 0x9dc84ea2270293, 0x2c64fec27b213d8, 0x2522328f114704a, 0x364299114a90a50, 0x52a339500ca7c25, 0xb0115800abc2554, 0x315b04acc656412, 0x6284b10257a72b7, 0x84b20258e12c609, 0xb3c859a22ca1964, 0x16988]) 17 (i - 280)) else (unpack (packDigits [0xf096e0cb58c5aa1, 0x97694b8585c012d, 0xf8cbd925e632f20, 0xcc1426062302097, 0x2c6614130909830, 0xa626a310198708c, 0x60432559910cc74, 0x133d099b1ccd046, 0x5251a520cfd667c, 0x9b480da026b8c3, 0xb504da806d40369, 0x80dac06d6036b01, 0xdb406d6236b01b5, 0x1b688]) 17 (i - 327))))) else (if Nat.blt i 561 then (if Nat.blt i 467 then (if Nat.blt i 420 then (unpack (packDigits [0x401ba00dc086de1, 0x1bb00dd046e8037, 0xe84df026f423762, 0x4e2046fe937e09b, 0x342718138b09c50, 0x2720338f09c704e, 0x36139a09ca18e4c, 0x139d19ce80e7027, 0xa811d28ce848740, 0x1e334ee5a754f3, 0xea04f5007a613d3, 0x80f5447aa03d501, 0xf6007ae13d701eb]) 17 (i - 374)) else (unpack (packDigits [0x901ec80f6027b00, 0x1ee18f7007b233d, 0x204f9007c803e21, 0xf9c27ca23e501f, 0xacc7d413e811f40, 0x7e403f201f884f, 0xea13f311f904fc8, 0x3fb11fc88fd867, 0x4220200ff4e7fa, 0x120605020881004, 0x895040281e140d, 0x810986832d4161a, 0xc0085c24292a14, 0x2180d]) 17 (i - 420))) else (if Nat.blt i 514 then (unpack (packDigits [0xd0a1e050d108661, 0xa20010fc287c143, 0x301114288244400, 0x5138a89a14463a2, 0x5c68ae04541a298, 0x8bc145b1a2d051, 0xce046702338117d, 0x24772a36a919cc8, 0x7f023f811f828f8, 0x2420520468fe24, 0x4511224290a4485, 0x8924c8924148e22, 0x270893804991a4b, 0x25019]) 17 (i - 467)) else (unpack (packDigits [0xe1255112a4294c3, 0xa5f852f06960c4a, 0x41131c298644c01, 0x1348499c44cc126, 0x8c29be44d83a6a1, 0x69ce14e41a72013, 0xe434ed2a75893a0, 0x14f73a7b053d429, 0x10a80053fc29fc, 0xa820940c2a0415, 0x87054304a0e5506, 0x914782a34450f5a, 0x4b42a562523428f, 0x29709]) 17 (i - 514)))) else (if Nat.blt i 654 then (if Nat.blt i 607 then (unpack (packDigits [0x50a9a054c46a601, 0xa9c894dc4a6c153, 0x6115208a7ca53b1, 0x55704ab235504aa, 0xb04aca756312af1, 0x2af4d56f5ab7055, 0x2c059412c81161d, 0x59d12cd89658ab, 0xa81ad21167cab3e, 0x1ad8016b46b5625, 0xdf856f44b66a5b0, 0x57084b8215c00a, 0x7206b8e15c512e2, 0x1]) 17 (i - 561)) else (unpack (packDigits [0x322e6997302b961, 0x2f10d7614bae15d, 0x6057a46bce25e51, 0x97bcabda25ed02f, 0xfc4bec95f602fa0, 0xac1266071300997, 0x3a0617330a0d83c, 0x46255b0f1d8742c, 0x3d131aa18d02c60, 0xb21859044c7e26, 0x260991cac8a2644, 0x199584c9e764e0b, 0x9904cc0465e132c, 0x33319]) 17 (i - 607))) else (if Nat.blt i 701 then (unpack (packDigits [0x46b37199b42cd81, 0x34585a244d02867, 0x689a340d18168c0, 0x1a446d1e268f034, 0x5c6d2c1694134a0, 0x4d3e569d134d0da, 0x5036a6135301a90, 0x6ad035681aac4d, 0xb8035b09ab52d5a, 0xb6001afc2d7076, 0x6181b044d8206c0, 0x1db304d8696c303, 0xb606dae16d51367, 0x36dc9]) 17 (i - 654)) else (unpack (packDigits [0xc337d09be04ddab, 0x38795c1d0e0456f, 0x2a9c80ae2ca7141, 0x9cf8ce72572f539, 0x64aea6674a4ba21, 0x4ed1076043af09d, 0x12778713c115de1, 0x579c3bca9de40af, 0xc04bd6cdea0af46, 0x2bec99f396f9257, 0xf79dfa8afc867df, 0x220352ff727f62b, 0xc8f046f81e2c0b, 0x41c9a]) 17 (i - 701)))))) (fun i : Nat => if Nat.blt i 1055 then (if Nat.blt i 527 then (if Nat.blt i 263 then (if Nat.blt i 131 then (if Nat.blt i 65 then (if Nat.blt i 32 then (unpack (packDigits [0x4c0020340003ff, 0x48834c32a0582c8, 0x6584f264cc88364, 0x802934cf2664520, 0xf4dac8964b2a958, 0x5a0f6fd76f65576, 0xf725b4f715acf70, 0x5cd2705c8f735ba, 0x872dcd8705d1272, 0x76358004058dd1, 0x94d1c49370f864c, 0x226c412209671d8, 0x264c6324ec59]) 24 i) else (unpack (packDigits [0xc66296c65274c64, 0x2baf662b4c6729e, 0x4e2c75662c1564, 0x3064102862b006, 0x93505065b04a64f, 0x6295705e94f052, 0xc5a06a95b066959, 0x7525b07325906e, 0x629012341008335, 0x1e65901a641014, 0xf5a024f5802095a, 0xc65900a340026, 0x334010c4800ef58, 0xa]) 24 (i - 32))) else (if Nat.blt i 98 then (unpack (packDigits [0x258018f58016658, 0x1662800c33501d, 0x335022c4c01cf58, 0x1c64d01862900e, 0x96402a64c02294c, 0x2c64002c65802e, 0x64e02a62a00804e, 0x3893503665a032, 0xf5503ec5a03c959, 0xa040047259040, 0x4e03a958034f58, 0x3a93402c62800c, 0x4c044f58042940, 0xe]) 24 (i - 65)) else (unpack (packDigits [0x4c048f5403464c, 0x3264001204c010, 0x64004f26404c965, 0x1404e036640034, 0x959054958038641, 0x5ac5a05895a056, 0x63501604205d259, 0x1a04c01804c03a, 0x94001c04c061564, 0x2e62901e04e064, 0x93404c64f03c641, 0x68c5a056935054, 0xc58058934061259, 0x6c]) 24 (i - 98)))) else (if Nat.blt i 197 then (if Nat.blt i 164 then (unpack (packDigits [0x63502004205ac64, 0x5a95906c94d03e, 0x4c022040070f4d, 0x4e64d046641024, 0x4c06095905c935, 0x78340070c58026, 0x64f0c46410bc62b, 0xda9350d865b0d6, 0x9590e69570e494f, 0xf2c5a0ee95b0ea, 0x33307a31f0f725b, 0x8e343084337082, 0x63709262909034f, 0x9e]) 24 (i - 131)) else (unpack (packDigits [0x64d0a464b0a2643, 0xb094e0ac64f0a8, 0xf4f0b8c4f0b6c43, 0x8065807c3420ba, 0x31e07e33607e358, 0x88f5408665907c, 0x64008a04007e31c, 0x9664c09463608c, 0x94e09a64e09864d, 0xa065809462809c, 0x33708031d0a6634, 0x98629096628086, 0x6280aa94e0a0636, 0x9a]) 24 (i - 164))) else (if Nat.blt i 230 then (unpack (packDigits [0x64109c9580ae94c, 0xb294109c64d0ae, 0x94c0b294c0b4c41, 0xbe64c07a34c0b4, 0x3400c06580c2964, 0xbe62a0c0640080, 0x9590c89350c665a, 0xd0f550cec5a0cc, 0x9340c06280ca958, 0xd49400d20400ca, 0x64009034008e340, 0xc86410923400c6, 0x95a0de9590dc958, 0xe0]) 24 (i - 197)) else (unpack (packDigits [0x6350963340e2c5a, 0x9a3340983400ca, 0x34c0a234009c334, 0xa63400e89400a4, 0x6410c26290a8340, 0xde9350dc9340cc, 0x3400aa3340ecc5a, 0xf0c580e09340ac, 0x3340ae3340e2c64, 0xf094d0ce6350b0, 0x3340f4f4d0e2959, 0xf4c580ba3400b4, 0x63f0fa62b07834c, 0x104]) 24 (i - 230))))) else (if Nat.blt i 395 then (if Nat.blt i 329 then (if Nat.blt i 296 then (unpack (packDigits [0x93511665b108643, 0x14094d13c94311c, 0x95915e958152957, 0x1b295b19a95a192, 0x25a1c0f5b1b8c5a, 0xfc64e07a3581c3, 0x358102964100958, 0x7e34c0fe66407c, 0x3580fe64208034c, 0x84358106c64082, 0x96510a9640fc62a, 0x10c65a11126010e, 0x4c0fe628086358, 0x112]) 24 (i - 263)) else (unpack (packDigits [0x4c11494c088358, 0x9034c08c34c08a, 0x34c11b258118958, 0x12094c11e942092, 0x95912c95812894d, 0x136c5a13295a130, 0x94e09434c13b25a, 0x124c40126f4e122, 0x34012a958124940, 0x9834c12ef4e096, 0xf4c09a34012a94c, 0x9c340126f58134, 0x94c138f4c122940, 0x124]) 24 (i - 296))) else (if Nat.blt i 362 then (unpack (packDigits [0xc4c12695813494c, 0x11e93409e358138, 0x6290a034c13e964, 0x128935120934100, 0x95a146959142958, 0x15125a14cc5a148, 0x94c12a93414494e, 0x14a94c12295814a, 0x94014ef4c122958, 0x14ec4c126934124, 0x9581549400a4358, 0xa634c15cc64158, 0x93415a958156958, 0x156]) 24 (i - 329)) else (unpack (packDigits [0x63710663315a94c, 0x16c64f16064b10a, 0xc4f17cc4b17094e, 0x16201c18af4e188, 0x64016663416431c, 0x10c63616a64c168, 0x94917294116ef4c, 0x17ac42178c40174, 0x33417e034176028, 0x184934182634180, 0x64117294c186c4c, 0x17894018c64916e, 0x31c18e01c17a942, 0x190]) 24 (i - 362)))) else (if Nat.blt i 461 then (if Nat.blt i 428 then (unpack (packDigits [0x6431026290a834c, 0x13093512c93410e, 0x94d14294c13e942, 0x19925a194c5a146, 0xf4c1449400aa340, 0x196c4c12e934196, 0x94e19c94c11864d, 0x1aac4d1a495a1a0, 0xf5a1aef4e1acf4c, 0x1a2c4019ec421b0, 0x9421a8c4c1a6c40, 0x19e9401a29401a6, 0x9340ac34c1a894c, 0x132]) 24 (i - 395)) else (unpack (packDigits [0xc5815c95414894c, 0x1b7258136c641b4, 0x9400ae340151264, 0x13493414ef4c14a, 0x9410b0340138c4c, 0x1b494d19c94c14c, 0xc4d1369591a094e, 0x1bef4e1bcf4c1ba, 0x94d1389410b2340, 0xb834c1a294014e, 0x64d1bac581aa958, 0x1ac94c13a93511a, 0x9591ae94e1b694d, 0x150]) 24 (i - 428))) else (if Nat.blt i 494 then (unpack (packDigits [0x641bec4e1bcc4c, 0xfa6580bc364028, 0xc701d0c641c6958, 0x2a0581d78701d4, 0x9641c89580be358, 0x1cb2581cf5641cc, 0x2580c034c02c04c, 0x10064c1ca9581cb, 0x94c1d35641c894c, 0xc235802e0581ca, 0x5641cc94c10264c, 0x1d2c641ce9581d3, 0x9360c4358030058, 0x1c6]) 24 (i - 461)) else (unpack (packDigits [0xc591e0c411da966, 0x200c651f4c641ea, 0x261208f66202c66, 0x21f56621556420d, 0x9580c634c03604c, 0x380581df2581dc, 0xc641e2c580c8358, 0x1e52581e95641e6, 0x2580ca34c03a04c, 0x1c89341e4c581e5, 0x2611ecc641e2c40, 0x1f004c1f35641ef, 0x95a1e4c401ca934, 0x1f6]) 24 (i - 494)))))) else (if Nat.blt i 791 then (if Nat.blt i 659 then (if Nat.blt i 593 then (if Nat.blt i 560 then (unpack (packDigits [0xf4c1ff25a1fac5a, 0x1f894c1fcf4c1f8, 0x35803c0581fcc4c, 0x1e6c401cc9340cc, 0x9581f35641ecc58, 0x207258204c581dc, 0xc580ce34c03e04c, 0x20e04c20b258204, 0xc4c0d0364040064, 0x2132641eec65210, 0xf581f09590d2058, 0xd4358042058044, 0x95a1ce936044058, 0x216]) 24 (i - 527)) else (unpack (packDigits [0x2551f2c591e8c41, 0x21cc4c21a04c219, 0xf58206c581de958, 0xd835805005820a, 0xc641da94c11664c, 0x118640225564222, 0x94c11a64c1dc940, 0xda3580520581de, 0xc581e094d11c64c, 0x23ac64234c59228, 0xf66240c6623ec65, 0x24d566249564244, 0xc5a1e2941120640, 0x22a]) 24 (i - 560))) else (if Nat.blt i 626 then (unpack (packDigits [0x25a23125922f258, 0x22cf4c122634233, 0x6401e4941124634, 0x12864c22cc4c126, 0x640239564236c64, 0xdc34c05404c12a, 0x2581e694112c640, 0x12e64023d25a22f, 0x64c0de358056058, 0x239564236c58130, 0x6400e034c05804c, 0x233264243258132, 0x34c05a04c134640, 0xe2]) 24 (i - 593)) else (unpack (packDigits [0x25822ac4c136640, 0x22cc58138640247, 0xc5922ec581e894d, 0x13a64c24ac5a238, 0xf58232c64242c58, 0x1d093514064c246, 0xc41228c401ea94d, 0x254c65250c64234, 0x56425af66256c66, 0x26356626156525f, 0xc5a1ec941142640, 0x14664c144634252, 0xc58148640236c40, 0x258]) 24 (i - 626)))) else (if Nat.blt i 725 then (if Nat.blt i 692 then (unpack (packDigits [0x64014a63422ac64, 0x22ac64258c5814c, 0xc4c14e64025d258, 0x1f294d1d293522c, 0xc40238c4122ec40, 0x232c4015064c230, 0x36406206425cf58, 0x266c4c1526580e6, 0x870270f7026cc64, 0xe8358064058273, 0x564268c6415464c, 0x15864c15664026b, 0x64c15a64026ec64, 0x15c]) 24 (i - 659)) else (unpack (packDigits [0xc4c26ec58268c40, 0x1f494115e64026a, 0xc5a28495b276957, 0x27802828f25a288, 0x64c27c62827a328, 0x28094c27e940160, 0x340162340282958, 0x166640168940164, 0x64016a640168640, 0x2872581f694016c, 0x6341f894016e640, 0x28af4c1fa935170, 0x93517863428cf4e, 0x1fc]) 24 (i - 692))) else (if Nat.blt i 758 then (unpack (packDigits [0x94118a64017a634, 0x29095528694d1fe, 0x2828cc4e28ac4c, 0x18c64c294328292, 0x5819034018e340, 0x19264c0ea358066, 0xc4020094d1d4935, 0x250c5823ec4123a, 0x564298f66254c59, 0x6804c29d56625f, 0xc4c1946400ec34c, 0x19664029b258252, 0xf5823cc4019864c, 0x29a]) 24 (i - 725)) else (unpack (packDigits [0x95920294119a640, 0x2a4c5a2a0c58222, 0x25a2af2582a8c66, 0x19c6342b32662b1, 0x6342a2f4e204935, 0x2a6f4c1a063419e, 0xf4c1a46341a2634, 0x1a66342acf582aa, 0x9411ac6401a8634, 0x1ae6402aac4e206, 0xc4c1b06402a6c4c, 0x6a0582acc582a2, 0xc401b264c0ee358, 0x240]) 24 (i - 758))))) else (if Nat.blt i 923 then (if Nat.blt i 857 then (if Nat.blt i 824 then (unpack (packDigits [0xf64270c60256c58, 0x2b9564244f702b6, 0x34c06c04c263570, 0x258c4c1b46400f0, 0xc401b664c25d258, 0x6e04c246f58242, 0x9411b86400f234c, 0x2a0c5825ac4d208, 0xc652a4c5a2b6c59, 0x2bf25a2bd258244, 0xc4d20a9411bc640, 0x1be64025cc59246, 0x94d1d69372a6c4c, 0x214]) 24 (i - 791)) else (unpack (packDigits [0xc57248c412c295b, 0x2c4c5b25ec59272, 0x64c24ac4021694c, 0x22495921e94d1c2, 0xc58272c5524cc41, 0x2b0c5a2b8c592ae, 0xf5a2bcf58262c65, 0x3026582ca34c2be, 0xc63316c59312c43, 0x326c67324c65320, 0x9372cc34c328f67, 0x2ec94d2e89432e4, 0x95b2f89592f4957, 0x2fa]) 24 (i - 824))) else (if Nat.blt i 890 then (unpack (packDigits [0xf5b2fec5b2fcc43, 0x2d26372ce62b300, 0x64d2d664bace643, 0x2dc9372da64f2d8, 0xc432e094f2de943, 0xae0f4f2e2c4fadc, 0x6362d46582d0c48, 0x2e69582ce3582d4, 0x34c2ea9642d2358, 0x2ee9582e69362d4, 0x3582f295a2f0959, 0x2d834c2f69582d6, 0x94d2ee94c2ea942, 0x2f0]) 24 (i - 857)) else (unpack (packDigits [0x3582f294c2da34c, 0x2e234c2e034c2dc, 0x94f3049372cc340, 0x30a959308957b04, 0xc5b30ec4f30c95b, 0x2ce34cb1125b310, 0x34c2d034c306f54, 0x2da3402d83402d6, 0x3582e03402de340, 0x314c643046642e4, 0xc422ec34c2e634c, 0x31ac65318c64314, 0x34031f56531cc66, 0x2ee]) 24 (i - 890)))) else (if Nat.blt i 989 then (if Nat.blt i 956 then (unpack (packDigits [0x3582f23402f034c, 0x322c643086642f4, 0x6582f834c2f634c, 0x31ac59318c5830a, 0xc5830c6582fa34c, 0x3106582fe34c31c, 0x62839634032c058, 0x400c4f3d8c418f8, 0xc64420c6340ac59, 0x458c66450c65430, 0x267476f66470c67, 0x48756648156447d, 0x93535204e32e034, 0x368]) 24 (i - 923)) else (unpack (packDigits [0x95737894f374943, 0x38495b38095937c, 0xf5b38cf4f388c5a, 0x39525b393259390, 0x64333263733062b, 0x33c64d33a64b336, 0x94334093733e64f, 0x348c4334694f342, 0xf4f34ef4d34cc4f, 0x339258334658350, 0xf58338f4d334636, 0x33864d34af58344, 0x62934ac41344941, 0x354]) 24 (i - 956))) else (if Nat.blt i 1022 then (unpack (packDigits [0x95a35e65935a641, 0x366f5a364f58360, 0x258358f58356658, 0x35cf5835662835d, 0x64d358629362c4c, 0x35404e36294c35c, 0x95a36c95936a958, 0x373259370c5a36e, 0x3435804c356042, 0x334028376964332, 0x56435a04c336034, 0x35c04c33803437b, 0x3437e94033a040, 0x33c]) 24 (i - 989)) else (unpack (packDigits [0x93536a93435e04e, 0x382c5a37694236c, 0x93433e03437b259, 0x370c64386c5836e, 0x95938694d360042, 0x36204038af4d370, 0x3438f264348034, 0x34e03434c03434a, 0x95937293536404c, 0x35003438ef4d37a, 0x4c38ac5836604c, 0x39893787831c32e, 0x9573a694d39c943, 0x3b4]) 24 (i - 1022))))))) else (if Nat.blt i 1583 then (if Nat.blt i 1319 then (if Nat.blt i 1187 then (if Nat.blt i 1121 then (if Nat.blt i 1088 then (unpack (packDigits [0xc433be95b3ba959, 0x3caf5b3c6c5b3c2, 0x583d725a3cf258, 0x39b5648a231c330, 0x95889e31c332058, 0x3a55643a296439e, 0x4c3a125889431c, 0x3a12588a031c334, 0x94289231c3a0958, 0x3aa9593a895839e, 0x2593af2583ac95a, 0x89631c3b325a3b1, 0x94289a31c89831c, 0x3a0]) 24 (i - 1055)) else (unpack (packDigits [0x31c33a05889c31c, 0x3b95643b69588a4, 0x31c33c04c8a631c, 0x3a894c3a29428a8, 0x25a3af2583aa94d, 0x33e04c8aa31c3bd, 0x2583ac94c8ac31c, 0x8ae31c3b32643c1, 0x5648b631c340058, 0x8ba31c34604c3c5, 0x4c8b431c3c9258, 0x3cd2588b831c34c, 0x94339a9378b231c, 0x3a4]) 24 (i - 1088))) else (if Nat.blt i 1154 then (unpack (packDigits [0x94f3ae94d3b894b, 0x3d2c4f3c4c433d0, 0x9498b031c3d4f4f, 0x3b29593c094d3b8, 0x583ccf4d3c8c4d, 0x3dac58940628368, 0xc653ecc643e6c59, 0x3f6f663f2c663f0, 0x6283ff5663fb564, 0x3e12583dcc5a920, 0x6283e525a3e3259, 0x9246283def4c926, 0x6283dec4c922628, 0x928]) 24 (i - 1121)) else (unpack (packDigits [0x6283eb5643e8c64, 0x94262836a04c92a, 0x6283ef25a3e1258, 0x94662836c058944, 0x4c3eb5643e8c58, 0x3f525894862836e, 0x4c94a6283e5264, 0x3dcc4c950628370, 0xc5894e6283f9258, 0x3eac593e0c583de, 0xc5894c6283fcc5a, 0x3f8f583e4c643f4, 0x62839c340374064, 0x93c]) 24 (i - 1154)))) else (if Nat.blt i 1253 then (if Nat.blt i 1220 then (unpack (packDigits [0x870406c70402c64, 0x91e62839e334409, 0x583a0334405564, 0x93e6283a2334376, 0xc643a4340405564, 0x91c6283a6340404, 0xc4e3e6c413dac40, 0x410c6540cc64402, 0x564416f66412c66, 0x41f56641d56541b, 0xc5a92c6283a8334, 0x3aa34092e62840e, 0x3343e8c40930628, 0x3ac]) 24 (i - 1187)) else (unpack (packDigits [0xc64414c58932628, 0x93a6289346283dc, 0x2583dcc64414c58, 0x3dec4c938628419, 0xc413e0c403ae340, 0x3b0340404c4e3ea, 0x6283b23403e2c40, 0x418f583e4c40936, 0x6283b434c37c064, 0x428c64422c4c952, 0x5842f87042cf70, 0x424c6495862837e, 0x34095a628427564, 0x3b6]) 24 (i - 1220))) else (if Nat.blt i 1286 then (unpack (packDigits [0x62842ac64954628, 0x424c4095c628956, 0xc4c3b834c42ac58, 0x432c5a95e628426, 0x25a446f5b438f57, 0x434f4c98a62844b, 0x628978628436f4e, 0x43c34043a04097a, 0x94043e64097c628, 0x444f58442c40440, 0x64098031c97e31c, 0x986628982640982, 0x258988628984628, 0x449]) 24 (i - 1253)) else (unpack (packDigits [0xc4c970628972628, 0x448f4d436c4e434, 0x62844e04044cf55, 0x38005897631c974, 0xc409926283ba340, 0x406c4e3f0c413ec, 0xf66410c5940cc58, 0x45756641b564452, 0xc4c99862838204c, 0x99662845525840e, 0xc409946283bc340, 0x99a628454f583ee, 0xc6645ec5a45ac58, 0x462]) 24 (i - 1286))))) else (if Nat.blt i 1451 then (if Nat.blt i 1385 then (if Nat.blt i 1352 then (unpack (packDigits [0x25a46b258468f59, 0x9ac62846f26646d, 0x6289a662845cf4e, 0x9a2628460f4c9ae, 0xf58464f4c9b0628, 0x9a862899e628466, 0xc4e99c6289aa628, 0x460c4c9a0628464, 0xc5845cc4c9a4628, 0x3be340384058466, 0xc583f2c409b2628, 0x472f6442cc60412, 0x5704755643f6f70, 0x41f]) 24 (i - 1319)) else (unpack (packDigits [0xc4c9b662838604c, 0x3c0340419258414, 0xf583f4c409b4628, 0x9c262838804c3f8, 0xc5945ac58416c4d, 0x3f6c6545ec5a472, 0x62847b25a479258, 0x418c593f8c4d9bc, 0x58460c4c9be628, 0x9c06283ca340390, 0x34047f564468c64, 0x3ce3409ba6283cc, 0xc57408c4f3fac41, 0x42e]) 24 (i - 1352))) else (if Nat.blt i 1418 then (unpack (packDigits [0x25b482c5b41ac59, 0x3fcc403d0340485, 0x6283d63403d4340, 0x42ec553fec419b8, 0xc5a474c5946ac58, 0x478f5841ec6546c, 0x34247f25947af5a, 0x8046284a835848a, 0xc594c0c43b2c64c, 0x4dcc654d6c634c6, 0xf674e4f654e0c67, 0x4f15664eb5644e6, 0x935b5234c80631c, 0x48c]) 24 (i - 1385)) else (unpack (packDigits [0xc6449a965492959, 0x4a356449ec6649c, 0x34c81a31c4a7566, 0x49156448ef64b5a, 0x31cb5c34081c31c, 0x494964b5434c814, 0x31c499564496c64, 0x81831cb56340816, 0x34c81e31cb58340, 0x48ec64494958b5e, 0x34082431c499564, 0x48e95949694db64, 0x258b6634082631c, 0x4a1]) 24 (i - 1418)))) else (if Nat.blt i 1517 then (if Nat.blt i 1484 then (unpack (packDigits [0x935b6234082231c, 0x4a4c5a498959490, 0xc58b6034c82031c, 0x4aa937b2e3404a0, 0x9594b09574ae94f, 0x4b6c4f4b495b4b2, 0x25b4bcc5b4bac59, 0x4acf64b3634c4bf, 0x34cb30340b38340, 0x4acc59b3c340b3a, 0xc64b42340b3e340, 0xb4e340b443344b8, 0x3404b8c4e4ac959, 0xb50]) 24 (i - 1451)) else (unpack (packDigits [0x36448c340b46340, 0xb7865885e6284aa, 0x3404c58704c3270, 0x8606284ac35848e, 0x342490340b7a64c, 0xb6864c852628492, 0xc664cac654c8c64, 0x4d15644cef654cc, 0x3364d55664d3565, 0xb6a640854628494, 0x628b6c64c856628, 0x496340b6e640858, 0x342b7264c85c628, 0x498]) 24 (i - 1484))) else (if Nat.blt i 1550 then (unpack (packDigits [0x364b7064c85a628, 0xb7c6588626284b0, 0x6284db8704d8c64, 0x49a342b7e64c864, 0x64c8666284b2358, 0x4cac594c8c58b80, 0x5664d15644c2f65, 0xb8264c8686284df, 0x64c86a6284b4358, 0x4e35644ccc58b84, 0x64c86c6284d5570, 0x4ba35849c340b86, 0xc59b9264c872628, 0x4ce]) 24 (i - 1517)) else (unpack (packDigits [0x35849e3404c2c65, 0xb9464c8746284bc, 0x6284a03404e9564, 0x4a2342b8a64c870, 0xc594dac574c4c43, 0x4eef5b4ecc5b4d0, 0x6284a63424a4340, 0x4dac55b8864c86e, 0xf594d4c654e2c59, 0xca835839604c4e8, 0xc594f4c43876628, 0x50cc65506c634f8, 0x564514f67510c67, 0x519]) 24 (i - 1550)))))) else (if Nat.blt i 1847 then (if Nat.blt i 1715 then (if Nat.blt i 1649 then (if Nat.blt i 1616 then (unpack (packDigits [0x36439805851f566, 0x4f78708e4628cae, 0x6283a604c39a058, 0x4fcc654fac648da, 0x5655015644fec66, 0x3a8040505566503, 0x6283aa04c8dc628, 0x8e06283ac0408de, 0x4c3b004c3ae04c, 0x3b40588e26283b2, 0xc648e6628cb0364, 0x3b604c50b870508, 0x4c3b80588e8628, 0x3ba]) 24 (i - 1583)) else (unpack (packDigits [0xc588ea628cb2358, 0x5015644fcc594fa, 0x6283bc04c50f566, 0xcb43583be04c8ec, 0x5644fec588ee628, 0x3c004c505570513, 0x3583c604c8f0628, 0x5175648f6628cbe, 0x4c8f46283c804c, 0x50ac574f6c433ce, 0xf5b51ac5b500c59, 0x3d204c3d004c51c, 0xc558f26283d604c, 0x50a]) 24 (i - 1616))) else (if Nat.blt i 1682 then (unpack (packDigits [0xf59504c65512c59, 0xaca6582ca040516, 0xc5953ec4f522c41, 0x54ac64542c63d22, 0xc6755ac66554c65, 0x57526756ef6656a, 0xc58aec658d6f566, 0x52ec6452ac59524, 0xf66534c66532c65, 0x526c5a53d566538, 0xc64528f4cd2725a, 0x53125aaee64c52c, 0x64c52cc58af0658, 0xaf2]) 24 (i - 1649)) else (unpack (packDigits [0xc4cd27264537258, 0x528c5853b258526, 0xf58d26c64536c58, 0xae86642e804053a, 0x6582ea034540c70, 0xaf46642f404caea, 0xf70d44c64544c4c, 0x546c64af6658548, 0xc5ad46c58546c40, 0xd4d25a552f5b54c, 0x40550f4e54ef4c, 0x52ec40af86582f8, 0xc58540c4e532c41, 0xd2e]) 24 (i - 1682)))) else (if Nat.blt i 1781 then (if Nat.blt i 1748 then (unpack (packDigits [0x566556f66d32c59, 0x559258d30c4cd57, 0xc66560c5a55cc58, 0xd5d258568f59564, 0xf4ed65266d6125a, 0xd5ef4c562f4c55e, 0x6582fa040566f58, 0xd34c58534c40afa, 0xf7056cf64548c60, 0xd39570d6d564538, 0xc4dd3b258d36c4c, 0x56cc5955cc58d3c, 0x258538c65560c5a, 0x571]) 24 (i - 1715)) else (unpack (packDigits [0xc5953ac4d57325a, 0x300040562c4cd3a, 0x34568c64b00658, 0xcc63643d8058226, 0x934cf8664522658, 0xb16964c0a958a4e, 0xf70582f65578f64, 0x58ef7258cf71588, 0x272595271593270, 0x59f87259b870597, 0x64c3da04c228034, 0xbda94ca28934524, 0xf6657cf6557af64, 0x57e]) 24 (i - 1748))) else (if Nat.blt i 1814 then (unpack (packDigits [0x566d7d565d7b564, 0xbe0940a2e934d7f, 0x34be294ca30934, 0x5266403dc04022a, 0x258be4940a32934, 0x3de04022c034581, 0x940a2c934528640, 0x3e6058234034bde, 0x958a3493452a658, 0x587270584f70be6, 0x4c236034d87870, 0xa3693452c64c3e8, 0x94ca38934be894c, 0xbea]) 24 (i - 1781)) else (unpack (packDigits [0x3583ec04c23a034, 0xcfa65852e64ccc8, 0x958c0c94ca50934, 0x58b566d7b564b18, 0x64c3ee04c23c034, 0xc0e94ca52934530, 0x3643f005823e034, 0xcfc664532658cca, 0x964c10958a54934, 0xd87870584f64b1a, 0x3583f204c240034, 0xcfe65853464cccc, 0x958c1294ca56934, 0xb1c]) 24 (i - 1814))))) else (if Nat.blt i 1979 then (if Nat.blt i 1913 then (if Nat.blt i 1880 then (unpack (packDigits [0x34d7f570591564, 0x53664c3f404c242, 0x358c1494ca58934, 0xa5e934d00658cd0, 0xf5957af58c1a94c, 0xd02664cd2364586, 0x964c1c958a60934, 0x24403457cf64b1e, 0x64ccd43583f604c, 0xa62934d04658538, 0x56457ef58c1e94c, 0x3f804c246034599, 0x94ca5c93453a64c, 0xc18]) 24 (i - 1847)) else (unpack (packDigits [0x58248034580f64, 0xd86f65d7af643fa, 0x4c24a03459cf66, 0x3fe05824c0343fc, 0x958a5a93453c658, 0xd7ef70590f64c16, 0x58264034599264, 0x4d6358420064320, 0x664506658cd6370, 0xa64934d06670542, 0xf58b20970c20964, 0x5a927cda2f705a2, 0x34dabb7c5ab57c, 0x266]) 24 (i - 1880))) else (if Nat.blt i 1946 then (unpack (packDigits [0x658cd8364422058, 0xa6c934d08664544, 0xf70b22964c28958, 0x2680345a78705a4, 0x93454664c42404c, 0x26a034c2a94ca6e, 0x58270034426058, 0xa7093454865842c, 0xf645a4f4cc2c958, 0xd0a664cda364da4, 0xf64c2e958a72934, 0x43004c274034da6, 0x94ca7493454a64c, 0xc30]) 24 (i - 1913)) else (unpack (packDigits [0x34daf5665aef66, 0x54c640432040288, 0x258c4a940a8e934, 0x28a0345b325a5b1, 0x93454e640434040, 0x28c034c34940a8a, 0x934550640436040, 0x296034c36940a8c, 0x34c45005832404c, 0x50c64ccdc3644dc, 0x934d0c664554658, 0xb24964c50958a96, 0xf6458cf4d588f4c, 0xd88]) 24 (i - 1946)))) else (if Nat.blt i 2045 then (if Nat.blt i 2012 then (unpack (packDigits [0x272593270d8cf65, 0xdb7872d938705b7, 0x35845204c298034, 0xd0e65855664ccde, 0xf58c5694ca9c934, 0x29a0345b9564d8a, 0x93455864c45404c, 0x29e034c5494ca9a, 0x93455a64c45804c, 0x5bcf64c5894ca9e, 0x5645c4f725c0f66, 0xdc5572dc1566dbd, 0x64045a0402a0034, 0x55c]) 24 (i - 1979)) else (unpack (packDigits [0x25ac6a940aae934, 0x45c0402a20345bf, 0x940aaa93455e640, 0x45e0402a4034c64, 0x940ab0934560640, 0x2a60345c3258c6c, 0x934562640460040, 0x2a8034c60940aa6, 0x934564640462040, 0xdbf258c6e940ab2, 0x402ac0345c7264, 0xaac934566640466, 0x4c2b4034c66940, 0x326]) 24 (i - 2012))) else (if Nat.blt i 2078 then (unpack (packDigits [0x3644e034c470058, 0x56a65851064cce0, 0x958ab4934d10664, 0x58ef4cb26964c70, 0x2705a8f6cd8ef64, 0xdcb87059727c5cb, 0x4c2b6034d9787c, 0x56c64cce2358472, 0x94cab8934d12658, 0xd99564d90f58c74, 0x934d18658cea358, 0xd9af59c8094cac0, 0xf67592f655aaf63, 0x5ce]) 24 (i - 2045)) else (unpack (packDigits [0x934d1a658cec358, 0xd9cf58c8294cac4, 0x35847604c2ba034, 0xd1e65856e64ccf0, 0xf59c8694cac6934, 0x5bcf645aaf61d9e, 0xf715c0f665caf65, 0x5d55665d3564596, 0x64c47804c2bc034, 0xc7894cabc934570, 0x34d98f65598f59, 0x57264c47a04c2be, 0xf58c7a94cabe934, 0x5c2]) 24 (i - 2078)))))))) 5 13 6 p t).map (fun q => (q.1 &&& 1023, q.1 >>> 10))
def m64356093691chart : Option RowChart := some ⟨[1, 5, 6, 7, 10, 18, 19, 25, 27, 30, 34, 1, 0, 3, 4, 9, 11, 21, 22, 23, 24, 28, 29, 31], by decide⟩
def m64356093691root := rootAt 64356093691 18422170850 m64356093691stock 12 747 m64356093691bounds m64356093691forest (dagMoves m64356093691cert) m64356093691chart m64356093691links
def m64356093691node := nodeAt 64356093691 18422170850 m64356093691stock 12 747 m64356093691bounds m64356093691forest (dagMoves m64356093691cert) m64356093691chart m64356093691links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691roots_0 : treeBlock 0 256 m64356093691root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691roots_256 : treeBlock 256 256 m64356093691root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691roots_512 : treeBlock 512 256 m64356093691root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691roots_768 : treeBlock 768 256 m64356093691root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691roots : treeBlock 0 1024 m64356093691root = true := (@treeBlock_merge 0 512 512 m64356093691root (@treeBlock_merge 0 256 256 m64356093691root m64356093691roots_0 m64356093691roots_256) (@treeBlock_merge 512 256 256 m64356093691root m64356093691roots_512 m64356093691roots_768))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_0 : treeBlock 0 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_11 : treeBlock 11 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_23 : treeBlock 23 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_34 : treeBlock 34 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_46 : treeBlock 46 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_57 : treeBlock 57 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_69 : treeBlock 69 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_81 : treeBlock 81 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_93 : treeBlock 93 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_104 : treeBlock 104 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_116 : treeBlock 116 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_127 : treeBlock 127 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_139 : treeBlock 139 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_150 : treeBlock 150 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_162 : treeBlock 162 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_174 : treeBlock 174 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_186 : treeBlock 186 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_197 : treeBlock 197 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_209 : treeBlock 209 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_220 : treeBlock 220 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_232 : treeBlock 232 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_243 : treeBlock 243 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_255 : treeBlock 255 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_267 : treeBlock 267 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_279 : treeBlock 279 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_290 : treeBlock 290 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_302 : treeBlock 302 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_314 : treeBlock 314 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_326 : treeBlock 326 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_337 : treeBlock 337 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_349 : treeBlock 349 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_361 : treeBlock 361 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_373 : treeBlock 373 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_384 : treeBlock 384 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_396 : treeBlock 396 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_407 : treeBlock 407 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_419 : treeBlock 419 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_430 : treeBlock 430 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_442 : treeBlock 442 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_454 : treeBlock 454 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_466 : treeBlock 466 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_477 : treeBlock 477 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_489 : treeBlock 489 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_501 : treeBlock 501 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_513 : treeBlock 513 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_524 : treeBlock 524 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_536 : treeBlock 536 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_548 : treeBlock 548 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_560 : treeBlock 560 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_571 : treeBlock 571 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_583 : treeBlock 583 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_594 : treeBlock 594 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_606 : treeBlock 606 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_617 : treeBlock 617 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_629 : treeBlock 629 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_641 : treeBlock 641 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_653 : treeBlock 653 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_664 : treeBlock 664 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_676 : treeBlock 676 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_688 : treeBlock 688 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_700 : treeBlock 700 11 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_711 : treeBlock 711 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_723 : treeBlock 723 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes_735 : treeBlock 735 12 m64356093691node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691nodes : treeBlock 0 747 m64356093691node = true := (@treeBlock_merge 0 373 374 m64356093691node (@treeBlock_merge 0 186 187 m64356093691node (@treeBlock_merge 0 93 93 m64356093691node (@treeBlock_merge 0 46 47 m64356093691node (@treeBlock_merge 0 23 23 m64356093691node (@treeBlock_merge 0 11 12 m64356093691node m64356093691nodes_0 m64356093691nodes_11) (@treeBlock_merge 23 11 12 m64356093691node m64356093691nodes_23 m64356093691nodes_34)) (@treeBlock_merge 46 23 24 m64356093691node (@treeBlock_merge 46 11 12 m64356093691node m64356093691nodes_46 m64356093691nodes_57) (@treeBlock_merge 69 12 12 m64356093691node m64356093691nodes_69 m64356093691nodes_81))) (@treeBlock_merge 93 46 47 m64356093691node (@treeBlock_merge 93 23 23 m64356093691node (@treeBlock_merge 93 11 12 m64356093691node m64356093691nodes_93 m64356093691nodes_104) (@treeBlock_merge 116 11 12 m64356093691node m64356093691nodes_116 m64356093691nodes_127)) (@treeBlock_merge 139 23 24 m64356093691node (@treeBlock_merge 139 11 12 m64356093691node m64356093691nodes_139 m64356093691nodes_150) (@treeBlock_merge 162 12 12 m64356093691node m64356093691nodes_162 m64356093691nodes_174)))) (@treeBlock_merge 186 93 94 m64356093691node (@treeBlock_merge 186 46 47 m64356093691node (@treeBlock_merge 186 23 23 m64356093691node (@treeBlock_merge 186 11 12 m64356093691node m64356093691nodes_186 m64356093691nodes_197) (@treeBlock_merge 209 11 12 m64356093691node m64356093691nodes_209 m64356093691nodes_220)) (@treeBlock_merge 232 23 24 m64356093691node (@treeBlock_merge 232 11 12 m64356093691node m64356093691nodes_232 m64356093691nodes_243) (@treeBlock_merge 255 12 12 m64356093691node m64356093691nodes_255 m64356093691nodes_267))) (@treeBlock_merge 279 47 47 m64356093691node (@treeBlock_merge 279 23 24 m64356093691node (@treeBlock_merge 279 11 12 m64356093691node m64356093691nodes_279 m64356093691nodes_290) (@treeBlock_merge 302 12 12 m64356093691node m64356093691nodes_302 m64356093691nodes_314)) (@treeBlock_merge 326 23 24 m64356093691node (@treeBlock_merge 326 11 12 m64356093691node m64356093691nodes_326 m64356093691nodes_337) (@treeBlock_merge 349 12 12 m64356093691node m64356093691nodes_349 m64356093691nodes_361))))) (@treeBlock_merge 373 187 187 m64356093691node (@treeBlock_merge 373 93 94 m64356093691node (@treeBlock_merge 373 46 47 m64356093691node (@treeBlock_merge 373 23 23 m64356093691node (@treeBlock_merge 373 11 12 m64356093691node m64356093691nodes_373 m64356093691nodes_384) (@treeBlock_merge 396 11 12 m64356093691node m64356093691nodes_396 m64356093691nodes_407)) (@treeBlock_merge 419 23 24 m64356093691node (@treeBlock_merge 419 11 12 m64356093691node m64356093691nodes_419 m64356093691nodes_430) (@treeBlock_merge 442 12 12 m64356093691node m64356093691nodes_442 m64356093691nodes_454))) (@treeBlock_merge 466 47 47 m64356093691node (@treeBlock_merge 466 23 24 m64356093691node (@treeBlock_merge 466 11 12 m64356093691node m64356093691nodes_466 m64356093691nodes_477) (@treeBlock_merge 489 12 12 m64356093691node m64356093691nodes_489 m64356093691nodes_501)) (@treeBlock_merge 513 23 24 m64356093691node (@treeBlock_merge 513 11 12 m64356093691node m64356093691nodes_513 m64356093691nodes_524) (@treeBlock_merge 536 12 12 m64356093691node m64356093691nodes_536 m64356093691nodes_548)))) (@treeBlock_merge 560 93 94 m64356093691node (@treeBlock_merge 560 46 47 m64356093691node (@treeBlock_merge 560 23 23 m64356093691node (@treeBlock_merge 560 11 12 m64356093691node m64356093691nodes_560 m64356093691nodes_571) (@treeBlock_merge 583 11 12 m64356093691node m64356093691nodes_583 m64356093691nodes_594)) (@treeBlock_merge 606 23 24 m64356093691node (@treeBlock_merge 606 11 12 m64356093691node m64356093691nodes_606 m64356093691nodes_617) (@treeBlock_merge 629 12 12 m64356093691node m64356093691nodes_629 m64356093691nodes_641))) (@treeBlock_merge 653 47 47 m64356093691node (@treeBlock_merge 653 23 24 m64356093691node (@treeBlock_merge 653 11 12 m64356093691node m64356093691nodes_653 m64356093691nodes_664) (@treeBlock_merge 676 12 12 m64356093691node m64356093691nodes_676 m64356093691nodes_688)) (@treeBlock_merge 700 23 24 m64356093691node (@treeBlock_merge 700 11 12 m64356093691node m64356093691nodes_700 m64356093691nodes_711) (@treeBlock_merge 723 12 12 m64356093691node m64356093691nodes_723 m64356093691nodes_735))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m64356093691lower : Lower 64356093691 m64356093691stock 18422170850 13 :=
  checkedBound (bounds := m64356093691bounds) (count := 747) (fuel := 12) (forest := m64356093691forest) (moves := (dagMoves m64356093691cert)) (chart := m64356093691chart) (links := m64356093691links)
    (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m55629840435lower) m46892321515lower) m29451091995lower) m29444015835lower) m38177343715lower) m28360312474lower) m20724843731lower) m11998593739lower) m54774205683lower) m29451093696lower) m63366237947lower) m64356093632lower) m29451093723lower) m46903593707lower) m55629843699lower) m63265312442lower) m64340627195lower) m64356089915lower) (dagMovesOfCheck (cert := m64356093691cert) (by decide +kernel)) (by decide +kernel) (by decide +kernel) m64356093691roots m64356093691nodes
def m68719218687stock : List Nat := [63, 4032, 16515072, 1056964608, 1090781249, 2181562498, 4363124996, 8726249992, 17452499984, 34904999968, 67645734912]
def m68719218687fact : Nat × List Nat × Nat × Nat := (68719218687, m68719218687stock, 14, 18489279970)
def m68719218687bounds : BoundsList := [m64356093691fact]
def m68719218687forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m68719218687links : LinksFn := fun _ _ => none
def m68719218687chart : Option RowChart := some ⟨[1, 5, 6, 7, 8, 10, 18, 19, 25, 26, 27, 30, 0, 2, 3, 4, 9, 11, 20, 21, 22, 23, 24, 28], by decide⟩
def m68719218687root := rootAt 68719218687 18489279970 m68719218687stock 13 0 m68719218687bounds m68719218687forest #[] m68719218687chart m68719218687links
def m68719218687node := nodeAt 68719218687 18489279970 m68719218687stock 13 0 m68719218687bounds m68719218687forest #[] m68719218687chart m68719218687links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots_0 : treeBlock 0 256 m68719218687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots_256 : treeBlock 256 256 m68719218687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots_512 : treeBlock 512 256 m68719218687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots_768 : treeBlock 768 256 m68719218687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots_1024 : treeBlock 1024 256 m68719218687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots_1280 : treeBlock 1280 256 m68719218687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots_1536 : treeBlock 1536 256 m68719218687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots_1792 : treeBlock 1792 256 m68719218687root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687roots : treeBlock 0 2048 m68719218687root = true := (@treeBlock_merge 0 1024 1024 m68719218687root (@treeBlock_merge 0 512 512 m68719218687root (@treeBlock_merge 0 256 256 m68719218687root m68719218687roots_0 m68719218687roots_256) (@treeBlock_merge 512 256 256 m68719218687root m68719218687roots_512 m68719218687roots_768)) (@treeBlock_merge 1024 512 512 m68719218687root (@treeBlock_merge 1024 256 256 m68719218687root m68719218687roots_1024 m68719218687roots_1280) (@treeBlock_merge 1536 256 256 m68719218687root m68719218687roots_1536 m68719218687roots_1792)))
theorem m68719218687nodes : treeBlock 0 0 m68719218687node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719218687lower : Lower 68719218687 m68719218687stock 18489279970 14 :=
  checkedBound (bounds := m68719218687bounds) (count := 0) (fuel := 13) (forest := m68719218687forest) (moves := #[]) (chart := m68719218687chart) (links := m68719218687links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m64356093691lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m68719218687roots m68719218687nodes
def m68719476735stock : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 67645734912]
def m68719476735fact : Nat × List Nat × Nat × Nat := (68719476735, m68719476735stock, 15, 18489419234)
def m68719476735bounds : BoundsList := [m68719218687fact]
def m68719476735forest : ForestFn := fun i => decodeNode 1 2 0x0 i
def m68719476735links : LinksFn := fun _ _ => none
def m68719476735chart : Option RowChart := some ⟨[1, 5, 6, 7, 8, 10, 13, 17, 18, 19, 25, 26, 0, 2, 3, 4, 9, 11, 12, 14, 15, 16, 20, 21], by decide⟩
def m68719476735root := rootAt 68719476735 18489419234 m68719476735stock 14 0 m68719476735bounds m68719476735forest #[] m68719476735chart m68719476735links
def m68719476735node := nodeAt 68719476735 18489419234 m68719476735stock 14 0 m68719476735bounds m68719476735forest #[] m68719476735chart m68719476735links
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_0 : treeBlock 0 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_256 : treeBlock 256 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_512 : treeBlock 512 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_768 : treeBlock 768 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_1024 : treeBlock 1024 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_1280 : treeBlock 1280 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_1536 : treeBlock 1536 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_1792 : treeBlock 1792 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_2048 : treeBlock 2048 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_2304 : treeBlock 2304 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_2560 : treeBlock 2560 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_2816 : treeBlock 2816 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_3072 : treeBlock 3072 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_3328 : treeBlock 3328 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_3584 : treeBlock 3584 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots_3840 : treeBlock 3840 256 m68719476735root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735roots : treeBlock 0 4096 m68719476735root = true := (@treeBlock_merge 0 2048 2048 m68719476735root (@treeBlock_merge 0 1024 1024 m68719476735root (@treeBlock_merge 0 512 512 m68719476735root (@treeBlock_merge 0 256 256 m68719476735root m68719476735roots_0 m68719476735roots_256) (@treeBlock_merge 512 256 256 m68719476735root m68719476735roots_512 m68719476735roots_768)) (@treeBlock_merge 1024 512 512 m68719476735root (@treeBlock_merge 1024 256 256 m68719476735root m68719476735roots_1024 m68719476735roots_1280) (@treeBlock_merge 1536 256 256 m68719476735root m68719476735roots_1536 m68719476735roots_1792))) (@treeBlock_merge 2048 1024 1024 m68719476735root (@treeBlock_merge 2048 512 512 m68719476735root (@treeBlock_merge 2048 256 256 m68719476735root m68719476735roots_2048 m68719476735roots_2304) (@treeBlock_merge 2560 256 256 m68719476735root m68719476735roots_2560 m68719476735roots_2816)) (@treeBlock_merge 3072 512 512 m68719476735root (@treeBlock_merge 3072 256 256 m68719476735root m68719476735roots_3072 m68719476735roots_3328) (@treeBlock_merge 3584 256 256 m68719476735root m68719476735roots_3584 m68719476735roots_3840))))
theorem m68719476735nodes : treeBlock 0 0 m68719476735node = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m68719476735lower : Lower 68719476735 m68719476735stock 18489419234 15 :=
  checkedBound (bounds := m68719476735bounds) (count := 0) (fuel := 14) (forest := m68719476735forest) (moves := #[]) (chart := m68719476735chart) (links := m68719476735links)
    (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) m68719218687lower) (by intro i v hv; simp at hv) (by decide +kernel) (by decide +kernel) m68719476735roots m68719476735nodes

end PEqualNP.Outside.V_meta_124563__k15

open PEqualNP.Outside.V_meta_124563__k15 in
theorem PEqualNP.Outside.V_meta_124563__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18489419234 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18489419234 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  constructor
  ·
    refine ⟨{ gates := [
      ⟨.or, [0, 2]⟩,
      ⟨.or, [1, 3]⟩,
      ⟨.or, [5, 7]⟩,
      ⟨.or, [8, 14]⟩,
      ⟨.or, [13, 15]⟩,
      ⟨.or, [9, 16]⟩,
      ⟨.or, [4, 6]⟩,
      ⟨.and, [17, 18]⟩,
      ⟨.or, [1, 11]⟩,
      ⟨.or, [14, 20]⟩,
      ⟨.and, [13, 15]⟩,
      ⟨.or, [12, 22]⟩,
      ⟨.or, [10, 23]⟩,
      ⟨.and, [21, 24]⟩,
      ⟨.or, [19, 25]⟩], output := 26 }, ?_, by decide, by decide, by decide +kernel⟩
    simp [PEqualNP.MetaComplexity.Monotone2]
  ·
    intro C hf _ hr
    let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec 36 := 18489419234
    have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 15 :=
      promiseLowerStock (stock := m68719476735stock) (by decide +kernel) m68719476735lower
    have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
      intro g hg
      have h := hf g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      exact ⟨by tauto, h.2⟩
    exact promLower raw target 15 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr
