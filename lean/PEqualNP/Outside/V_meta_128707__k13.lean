import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128707__k13

namespace Core

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 18446744073709551615
def target : Nat := 18085311443111553536
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rowGrid : Nat := 0x40000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001
def diagonalGrid : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := 0xfafbeeeffaf8aa0000000000000000000fafbeeeffaf8aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000fafbeeeffaf8aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000fafbeeeffaf8aa0000000000000000000000000000000000000000000000000000fafbeeeffaf8aa0000000000000000000000000000000000000000000000000000fafbeeeffaf8aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fafbeeeffaf8aa0000000000000000000fafbeeeffaf8aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000fafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa0000000000000000000fafbeeeffaf8aa0000000000000000000fafbeeeffaf8aa0000000000000000000fafbeeeffaf8aa0000000000000000000fafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa00
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := by decide +kernel
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets : Nat := 0x14104440141d57fc05041110050755ff014104440141d57fc05041110050755ff014104440141d57fcfafbeeeffaf8aa00014104440141d57fcfafbeeeffaf8aa00014104440141d57fc05041110050755ff014104440141d57fc05041110050755ff014104440141d57fcfafbeeeffaf8aa00014104440141d57fc05041110050755ff014104440141d57fc05041110050755ff014104440141d57fcfafbeeeffaf8aa00014104440141d57fc05041110050755ff014104440141d57fcfafbeeeffaf8aa00014104440141d57fc05041110050755ff014104440141d57fcfafbeeeffaf8aa00014104440141d57fc05041110050755ff014104440141d57fc05041110050755ff014104440141d57fc05041110050755ff014104440141d57fc05041110050755ff014104440141d57fcfafbeeeffaf8aa00014104440141d57fcfafbeeeffaf8aa00014104440141d57fc05041110050755ff014104440141d57fc05041110050755ff014104440141d57fcfafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa00014104440141d57fcfafbeeeffaf8aa00014104440141d57fcfafbeeeffaf8aa00014104440141d57fcfafbeeeffaf8aa00014104440141d57fcfafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa003ebefbbbfebe2a800fafbeeeffaf8aa00
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := by decide +kernel
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.matrixClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.matrixClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.matrixClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [32, 40, 42, 58, 62, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [32, 40, 42, 58, 62, 63] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 9 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩

theorem lower11 (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 11 ≤ s := by
  obtain ⟨b,u,total,binMin,notMin,_⟩ := counts ok
  omega
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 2048
    let tail := s >>> 11
    if code < 1024 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-1024]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: extras dictionary k (v/512)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 6 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact

end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x7,0x43,0x23,0x83,0x13,0xb,0x103,0x63,0x33,0x17,0x27,0x1b,0xc3,0x53,0x93,0x47,0x4b,0x3aaa880,0x2b,0xa3,0x123,0x203,0x73,0x10d,0x8b,0x2cf38c0,0x143,0x37,0x113,0x3aa8824,0x596480,0x3b,0x38c3288,0xf,0x87,0x8d,0xb3,0xaaa880,0x289,0x209,0xe3,0x149,0x145,0x67,0x20d,0x32c1050,0x99,0x189,0x219,0x38c1050,0x183,0x115,0x119,0x309,0x249,0x69a480,0x11d,0x5b,0x14d,0x205,0x6b,0x1d,0x9b,0x159,0x125,0x10b,0x409,0xd,0x19,0x185,0x169,0x129,0x12d,0x328a480,0x291,0x24d38c0,0x165,0x285,0x139,0x191,0x328a880,0x155,0x229,0x4d,0x109,0x124c124,0x215,0x3aa8a2c,0x824184,0x3aaa884,0x163,0x151,0x18d,0xad,0x245,0x114c32c,0x32caa8,0x89,0xab,0x135,0x199,0x1154534,0x311,0x2d,0x95,0x305,0x301,0xd3,0x59,0x211,0x65924c,0x34d164,0x9d,0x3aa8a24,0x6d,0x133,0x186514c,0x57,0x28b2c0,0x105,0x181,0x124d154,0x114d258,0x55514c,0xa7,0x34d250,0x39,0x3288824,0xc718c0,0xcd,0x107,0x2498658,0x131,0x35,0x32aa880,0x31,0x1b9,0x97,0x231,0x411,0x29,0x10c3288,0x171,0xb5,0x225,0xb1,0x2c9,0x179,0x329,0x239,0x1a9,0x85,0x28a480,0x328a884,0x28a880,0xa8a880,0x161,0x2484124,0xc34554,0x186480,0x15,0x3aa8884,0xa9,0xc9,0x195,0x11cf288,0x1154594,0x4510c0,0x534c70,0x269,0x319,0xbd,0x79,0x32ca24,0x2cd38c0,0x328a484,0x32a8824,0x3aa8880,0x111,0x5d,0x1865154,0x1a70c34,0x2f,0xb9,0xc5,0x2a9,0x299,0x259,0xdd,0x75,0x3d,0x251,0xcb,0x1b1,0x283,0x2cb8e2c,0x114d250,0x3aaa824,0x18c1050,0x91,0x351,0x153,0x4f,0x34d150,0x223,0x1a1,0x2882498,0x24828a8,0x1ad,0x19d,0xf9,0x584124,0x69,0x3aa6880,0x1f,0x396480,0xa5,0x221,0x2d1,0x331,0x2b1,0x175,0xf5,0x2a1,0x28a8a2c,0x2882494,0x45124c,0x1a78e34,0x1a70c24,0x596488,0xd9,0x34d0c0,0x15d,0x1d9,0x271,0x13d,0x2c738c0,0x55,0x3288884,0x3288880,0x324880,0x524880,0x2480050,0x3a98824,0xa9a480,0x25,0xa2c34c,0x1d1,0x243,0x34d050,0x261,0x1c3,0x1254124,0x659254,0x434554,0x2498450,0x49a480,0x1b5,0x349,0x1f1,0x1e9,0x1a5,0x2c1,0xc7,0x1c9,0x7d,0xd5,0xc34584,0x2498688,0xeaa880,0x65b2c0,0x3ae78c0,0x32a8a24,0x1aa8824,0x1aaa880,0x65,0x796480,0x121,0x38e480,0xd1,0x49]⟩
def extraWords : Array Nat := #[0xff00ff00ff00ff,0xfcfcfcfcfcfcfcfc,0x3333333333333333,0xcccccccc00000000,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0xffff0000ffff,0xfcfc0000fcfc0000,0xcccc0000cccc0000,0xffffffffff00ff00,0x303030303030303,0xf0f00000f0f00000,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xfff0fff0ff00ff00,0xf0f0f0f000000000,0xfffff0f0fffff0f0,0x33333333ffffffff,0xf0f0fffff0f0ffff,0xfafaaaaafafaaaaa,0x3333333300000000,0xaa00aa00aa00aa00,0xffffffffaa00aa00,0xbbbbbbbbbbbbbbbb,0xfcfcfcfccccccccc,0xffffaaaaffffaaaa,0x1111111111111111,0xfcfcf0f0fcfcf0f0,0x303ffff0303ffff,0xf0f0f0f0f0f0f0f,0xfffcfffcfffcfffc,0x3333ffff3333ffff,0xffffffff,0x5555555555555555,0xf000f00ff00ff,0x33003300330033,0xffffccccffffcccc,0xf000f000f000f,0xffaaffaaffaaffaa,0xff00ff0000000000,0xff00ff00000000,0xf0f00000f0f,0x3000300030003,0xffffaa00ffffaa00,0x3030f0f03030f0f,0xf0f0f0f0f0f00000,0xfcfcfcfc00000000,0xcccc0000cccc,0xcccccccccccc0000,0xffff0303ffff0303,0xffff000000000000,0xffff3333ffff3333,0xffcc0000ffcc0000,0x303ffff00000000,0x303030333333333,0xfcfcccccfcfccccc,0xffccff00ffccff00,0xcccccccc88888888,0xeeeeeeeecccccccc,0xeeeeeeeeaaaaaaaa,0xaaffaaffaaffaaff,0xffffccccffff0000,0xabababababababab,0x555500005555,0xfcfcfcfcf0f0f0f0,0xfffff0f0ffff0000,0xbb00bb00bb00bb00,0xfffcfffcffccffcc,0x5050505050505050,0x8888888888888888,0xffffffffffff0000,0xecececececececec,0xfff0fff000000000,0xfffcfffcff00ff00,0x33003300ff00ff00,0x4444444444444444,0xafafafafafafafaf,0xccccccccffffffff,0x505050505050505,0xfffffffff0f0f0f0,0xffff00000000,0xf0f0a0a0f0f0a0a0,0xffccffccff00ff00,0xf0f0fcfcf0f0fcfc,0xfefeaaaafefeaaaa,0xa0a0a0a0a0a0a0a0,0xffffffffaaaaaaaa,0xaaaaaaaa00000000,0xffffffffcccccccc,0x3030303030303030,0x333300003333,0xffffaaaaffff0000,0xfafafafaaaaaaaaa,0xfefeeeeefefeeeee,0xfcfcccccf0f00000,0xf3f3f3f3f3f3f3f3,0xffffeeeeffffeeee,0xeeeeeeee00000000,0xa8a8a8a8a8a8a8a8,0x55005500550055,0xfff00000fff00000,0xffffcccc00000000,0xff00ffffffffff,0x3330333033303330,0xffff3333ffff0000,0xccffccff00ff00ff,0xeeee0000eeee,0xffff1111ffff1111,0xeeccaa00eeccaa00,0xcccfcccfcccfcccf,0xfcfcfcfcfcfccccc,0x3000300330033,0xf0f0f0f00000000,0xdcdcdcdcdcdcdcdc,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xffffffff00ff00ff,0xff00ff00aa00aa00,0xffaaffaaff00ff00,0xfffcff00fffcff00,0xfffcfffccccccccc,0x3300ff003300ff,0x333333333333ffff,0xf0f0f0f0ffffffff,0xf0f0f0fffffffff,0xf000f000f000f0,0xfefefefefefefefe,0xffeeffeeffeeffee,0xf8f8f8f8f8f8f8f8,0xfffafffafffafffa,0xffccffcc00000000,0xf0fcf0fcf0fcf0fc,0xccfcccfcccfcccfc,0xfc00fc00fc00fc,0xcccccccc00cc00cc,0xcccc00000000,0xfcfca8a8fcfca8a8,0xfffffffffcfc0000,0xfcfcf0f0cccc0000,0x3333333377777777,0x1111111133333333,0x1111111155555555,0xf0f0000ffff,0xfff0fff0fff0ff00,0xaaaaeeeeaaaaaaaa,0xcccfcccf00000000,0xff50ff50ff50ff50,0xaaaa0000aaaa0000,0xffffffff33333333,0xaaaaffffaaaaffff,0xfafa0000fafa0000,0xfafafafa00000000,0xcccc8888cccc8888,0xfffff0f000000000,0xfff0ff00fff0ff00,0xfffffffff0f00000,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f000f000,0xffffffffffff,0xffffcccccccccccc,0xbabababababababa,0xbb33bb33bb33bb33,0xfefefefefafafafa,0xfefefefecccccccc,0x1313131313131313,0xfffc0000fffc0000,0xfcfcfcfca8a8a8a8,0x3030303ffffffff,0xfefefefeaaaaaaaa,0xfcfcfcfcfcfc0000,0x33ffff0033ffff,0xaaafaaafaaafaaaf,0xfff0aaa0fff0aaa0,0xf000fffffffff,0xaaaaafafaaaaafaf,0x303333303033333,0xfcfcfcfcf8f8f8f8,0xfefefefefcfcfcfc,0x30303030f0f0f0f,0x33003300ff00ff,0xfff00000ff000000,0xfcfcfcfcfcccfccc,0xfcfcfcfcfcfcf0f0,0xfcfcccccfcfc0000,0x3000300ff00ff,0x3000333333333,0xcccfcccfccffccff,0xffff000fffff00ff,0xc0c0c0c0c0c0c0c0,0x2222222222222222,0xe0e0e0e0e0e0e0e0,0xeaeaeaeaeaeaeaea,0xfafaf0f0fafaf0f0,0xfffff0f0f0f0f0f0,0xb0b0b0b0b0b0b0b0,0xffffbbbbffffbbbb,0xbbbbbbbb00000000,0x3030303000000000,0xffff333300000000,0xbbbbbbbbaaaaaaaa,0xf3f3f3f333333333,0x3333333333003300,0x3333333333330000,0xcceecceecceeccee,0xaafaaafaaafaaafa,0xf0fff0ff00ff00ff,0xaaaaeeeeaaaaeeee,0xfcfc0000fcfc,0x1111111100000000,0x111100001111,0x11111111ffffffff,0xffeeffeeff00ff00,0xfffafffaff00ff00,0x303030300000000,0xaabbaabbaabbaabb,0xfffff000fffff,0x444400004444,0xaaaabbbbaaaabbbb,0x333300000000,0x3333ffffffff,0xf00ff000f00ff,0xff00ff55ff55ff,0x55005500ff00ff,0xbbbbbbbbffffffff,0x30303030f0f0f0f0,0xffff3333ffffffff,0x33330000ffff,0xccc0ccc0cc00cc00,0xffccffccffccff00,0xff30ff30ff00ff00,0xfbfbbbbbfbfbbbbb,0x3330333033003300,0xfafafefefafafefe,0xfff00000ff00,0xffffababffffabab,0xab00ab00ab00ab00,0xffff030300000000,0x300ff000300ff00,0x101555501015555,0x300ff000300ff,0xfffcfffcfffcff00,0x113355ff113355ff,0xcccfcccf000f000f,0x33303330fff0fff0,0xfffcfff0ffccff00,0x3030f0f3333ffff,0x101111101011111,0x30333330f0fffff,0x303030303033333,0xf000f000f00ff,0x2323232323232323,0xaf00af00af00af,0xf3f3f3f3f0f0f0f0,0x3333333322222222,0x3333333330303030,0x88cc88cc88cc88cc,0xf0faf0faf0faf0fa,0xaaeeaaeeaaeeaaee,0xee00ee00ee00ee,0xf000f000000000,0xfa00fa00fa00fa,0xff00ff00aa00aa,0xfafafffffafaffff,0xfff00000fff0,0x1010101010101010,0x101010101010101,0x11001100110011,0x5000500050005,0xffffffff03030303,0xf0f3f0f3f0f3f0f3,0x33003300000000,0x330033ffffffff,0xffff000fffff000f,0xf000f00000000,0x3333777733337777,0xf0fffffffff,0x333333333333,0xf0f0f0f0f0f,0xbbb0bbb0bbb0bbb0,0xbbbabbbabbbabbba,0x3330333000000000,0xa8fca8fca8fca8fc,0xf0fcf0fc00cc00cc,0xccfcccfccccccccc,0xfcff00fffcff00ff,0xfcfcfcfc00fc00fc,0xfcfffcff00ff00ff,0xfcfcfcfcf0fcf0fc,0xfc00fc00cc00cc,0xaa88ffccaa88ffcc,0xf0f0fcfc00000000,0xf0f0fcfc0000cccc,0xaaaafefeaaaafefe,0xfcfc00000000,0xaaaafffaaaaafffa,0xfff000000000,0xfcfc0000cccc,0xff10ff10ff10ff10,0x1110111011101110,0xffff0101ffff0101,0xeeefeeefeeefeeef,0x11001100ff00ff,0x101010105050505,0x101010133333333,0x5000500ff00ff,0xa3a3a3a3a3a3a3a3,0xabababab00000000,0xab03ab03ab03ab03,0xabababab03030303,0x3ffff0003ffff,0x545400005454,0x303575703035757,0x303030357575757,0xababababffffffff,0xffff0303ffffffff,0x101010155555555,0x3000300ff00ff00,0x30303030303ffff,0xffffaaafffffaaaf,0xffff000f00000000,0x555000005550,0xf555f000f555f,0xcccfcccfffffffff,0xffff000fffffffff,0x303030307070707,0x101010103030303,0xababababafafafaf,0xffff0303ffff3333,0xc000c00cc00cc,0x333f333f33ff33ff,0xfffff00ffffff,0x303030303330333,0x303030303030f0f,0x330033003300ff,0xbbb0bbb0bb00bb00,0xfff0fffcff00ff00,0xeeefeeef00000000,0x30333330303ffff,0x30003000300ff,0x3000f003300ff,0x33303330ff00ff00,0xcccfcccf00ff00ff]
def p9u3d0 := pageBank extraWords 12 1 8 #[0xff]
def p9u3d1 := pageBank extraWords 11 15 14 #[0x10ff13fc2ff17fc6ff87fa17e1ef81de7bf9eee0ff83f68bfa2fa]
def p9u3d2 := pageBank extraWords 10 72 24 #[0x615f60a03f63003f60003fd0422fe0a22fa0045fe0c22fa004cfe4401dd4403fd2022fa0822fa0422fa4445fa444cfa,0x3c01dd081eee3c71ee0c1eee9a1eee2003fe0803f60015fe0403f60a03fe0c03f60018fe0621fd0601dd061efd2003f6,0xa07be0c07be2001de0801de0401de0a01de0c01de0221dd201eee081efe0071fe041eee0a1eee0c1efe004dfe3c07bd,0x4ffe0406f7001bfe20217e08217e0421fe007cfe004efe04217e0a217ef8217e0c217e9c217e2007be0807be0407be,0xfdf0019ff007dfe0012fe0404f70008bf000bfe0405ef]
def p9u3d3 := pageBank extraWords 9 119 31 #[0x13003ba21100fd4a2201fc808a03fd013007ea00006ff400f116d003222fa008825f220208bc8008115d012622da10888bd403908be84222679003022f9,0x4007fa00200fd40000afe800403f5001407fa00300fd402205fe880a22ea000127bc001117b8000397f080c22f2000899ec000063f442200ee808a01dd,0x800c03ba00a8077440300ea940601dd006003ba40187bd40150f7e800671fd100c3dca50187bb4c030f7a80301efd013407fa00002ff400f01eb009c03f5,0x1078039a60f0077404d00ee801e03de006407ec0019f7f40020afb001003b6101407cc00193ff40020c7b4006217d005442fa201887d407c01fe800012fd,0x1f003ba0270077400f0f6700321eee00483dfa20207b980080f57080c1ee6006c3dfa001137b881e03de80e207bd30780f7a02681ef481e00ee80e201dd,0x10100f6c00581ef440503d7009e07bd10180f6c00c8077807d00ee802401dd101003ac0040067800b00ee880a01ce013c03ba2030075801b00ee880221dd,0x1817ec00106fd800f10af0032217e101042ec005887f4002277b0010213e002c42fa202885b840610bb0036217d113842ec00781e7801903df00fa07bd,0x8f780001bff000412f600003b7c00202fd800505f700044fee]
def p9u3d4 := pageBank extraWords 8 59 37 #[0x40501f28051102fa400001f9ba0008a0bed000007dfe8002602fd40000831ea0088a01cd0007200ee80226007540024c07ba0088a03e50007201fa8000106fd40108825e20083022f1,0x41510ba8000104bd40c80c03aa0082a01d580a0300e28020c00754010543dca008301ee50044d01f28000202fd40001417da0000c0bf50000f01ee8000c80fd4000082bea0001003b5,0x11ee80209007540113c039a0083601d50044e00ea8020907b940106c3dcb0103c01c50101e00c6c060f0071401134039a0000623dd000001bfe8020193f940780c42ba064062175,0x1b885f40202c42ea0009c0bf50041b10ba8001b81ef40202c0f6a000001dbd00a0b03d68022781eb40302c0f6a0006e01dd]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 30 16 #[0x94fe1afe0efe0dfe16fe27febdfe02fe56fe05fe46fe06fe07fd01fd01dd03fd,0x33fe47fe28fe0afe10fe50fe04fe59fe58fe57fe0cfe11fe09fe25fe]
def p10u2d2 := pageBank extraWords 10 247 25 #[0xe01fe8680fd45807fa4e03fd0201fe8100fd55807fa0a03fd032d7e80183f51807fa0c03fd0601fa81afbf46007fa0018fd,0x1001fea800ff41007fa0803f55901feac00ff55c07fa0615fd000afeca80ff43007fa2203fd0901faca00ff46807fa0034fd,0x9400ee8d00776f403ba0401dd5600ee828077404fdba8c01dd0600ee809d37404e7ba7a01dd3301fea380ff4a007fa1403fd,0x600fe800f7f4cc03ba8e01dd1000eea8007741003bab201dd5800eeab807740453baea01dd0c00ee88807742403ba4a01dd,0x4b7e99807f4a003ba1401dd1000fe82007f40053fa2201fd0900fe8d007f43803ba1a01dd1600ee93807740803fa0a01fd,0xa03fe8801ff4100ffa0051fd0c03de9281ef4680f7a1c07fd0d03fe8b01ff49c0ffa0407fd0503fe8004ff4180ffa0030fd,0x11037f00187f81813ec1c06fe00407f0681bd8017ffcfe06fe02037f0101bd8140dfc0c46fa060dfe8006ff4cc0f7a5007fd,0x4bff02833b81413fc4a05fe1a02fd0020bf8380bdc1a05fe0202ff01017b8088dfc0081fe0040f70801bf800c5fc1806fe,0x2045f00022f80819dc4a02f61a017f0007ff8082dfc4e02fe0231ff0102ff40017fa0456fe00247f00123d80131fc0a04fe,0x2704ff00193f40181fc8e02fe28017f0500bf8085ffc002ffe02087f2800bf80809fc0404f659017f01163f95c05fc0008fe,0x3306ff0020ff8281bbc1a10fe0d027b000d7f8441bfc340dfe00127e8005df8442dfc1216fe00165f0705b78342dbc2227fe,0x107e8019bf89421fc005bfd0060ff0014bf80133fc0040fd33077f00127f8281dbc1c04fe0032ff07027f8681dfc0026fd,0x1c7f000e3d80029fc0014fa004d7f088a3f82823fc2204fe00157e94027f82813fc2009fe0404fb06026f80073bc001cfe,0x20ff000f3f81025fa0012fd004eff00172f800efbc003bfe001dfb001db780075fc003af610067700271f83009fc009bde,0x33fe8027bf80085fc000ffe0f086f0003f786421fc0019fe002eff28041f82808fc2004fe001f7f298137800a7bc8204fe,0x30bf80141fc009ffd00177f000bbb80063fc0031f6]
def p10u2d3 := pageBank extraWords 9 762 34 #[0x60c00fc4002018fd0000317f4001818fd0008863f4001218f50000313f4001c18fd0006863d4003043dd000010f74000418fd0001063d40030c3fd0002863f4000c18f9,0x62300fc4400c03f5003100fd4300c03f5110300fd4380c03f5004000fd5fc0c03f5050300fd418065af5003001bd40806bef5000300fd4008603dd020c00fd400305afd,0xd0280fd4080a03f5020280fb4080a03e5040196bd4002a5afd0001b1bf414065aed000100fd4014203fd0030043f400c004f50002983f4088c03f50000063f4080c03f5,0x1a0100fd4006802f5000f80fd4082c03f5270100fd408c603f5022b00fd4009003f5004c00ff4140803f50002857f4141803ed050480fd4680a03f9001a017f4380a03ed,0x470100fd4a00403f50a0100fd4085e03f5001780fd4082003f5500100fd408b003f5570100fd4080615f50001057d6540403f5000400fd4081003b5000400ed4081803e5,0x110680fd4681a03f5000b80df4442c03fd090b00fd4005803bd0e0b00f74342c03d5000028bf4444e03fd270480fd4005e03fd020200fd5640403f50001057f4001003bd,0x31ff4006810fd001a032f4009203fd0a0700f74380803f50007057f4381203f51a0700ff4000068fd330680fd4010603f50a0680f54342003f50006857d4006a03f5,0xa00ff4002803f9004d00ff4445003fd0a0880ff4440803f50008857f4a01203f50a0480fd4401203f50004857d4301203b5001c80f54003803f5002900ff4013203f5,0x401855d4008e157d0008057f40008157d00001a7f4002ac6fd00003f7f40000c8fd000200fd4012a157d100600fb40138037d0c0200fd4001815fd004d80f74007003f5,0x3fff428080375100200fd54c0803d5002980f55040803f5002080fd4007803f5004e80ff4000015fd002e00ef400ee03dd001d80fd400ec03dd001d00fd40000fefd,0x8000774005c03fd001700fb4006203f5000032ff4013c03fd000032bf4008403fd000780ff43c2003dd000780f74642003f5000c80ff4003203f5002e80ff4019210fd,0x6009fb74000303dd10009d374100274d505009d374010801dd06009d354020401dd11009cf74240273dd02009cf74020201dd006600774447a01dd091e80774087a01dd,0x4280774019a01dd022300774010201dd004080734400c01dd003100774300c01dd11030077400c201dd060480754017e01dd7f0300774080c01dd020300754140c01dd,0x22b00774009001dd002400754013001dd050200774012e01dd050600734141201dd250280774680a01d90000c1774080a01dd02028073410027edd0000c137414027ecd,0x20800775400401dd020200774080801d559010077408b001dd570100774080229dd750100774001001dd0204006740010019d250100754680401dd023180774000286dd,0x750880774401201dd040480754240229dd7504807743012019d000e0077400cc01dd250800774018201dd002900774013201dd0060007751c0401dd021780774005e01dd,0x1d00774007401d5000041b741002295d004380774010e01d51006007340138015d0c0200774007001dd001c00754002801dd000a00764013401dd110200774440229dd,0x2100774642001dd000c8077400ba01dd006704374400801dd001f00775040801dd002080774007801dd00350137400006add004e8077400b8019d001d80774007601d5,0x202807b4440c01fd0604807d4380c01dd004000774340c01d50203007d400223dfd00048f7f400043dfd006100774014001dd001700774005c01cd001880774006201d5,0x1113807749c1201dd280100774280401dd0202007d4000429fd0004007f4001001bd1a01007f4003e01dd020b007749c0401dd1a02807e4010401dd0e0280734340a01dd,0x2480774380801dd003280774381201dd1a0700774cc1a01dd004180774342001dd0d0200754006a01dd110680774681a01dd000b80574442c01dd090b007740058019d,0x21007f4001e01dd000c807f42808015d00020a5f4445001dd0a0880774440801fd00088a7f4a01201dd0a0480774401201fd0404807d4001229fd000e007f4cc1c01dd,0xd0301fd4080c07f5000981bf400006bfd00080c3f4000088fd00060c2f4000430f500028c3f4000054fd0000153b40000cffd000725bf4001a96fd000041ff4013c01dd,0xe0281fb4080a07ed001404ff4001413fd0009843b4002604fd000704fb4001a13fd000985bf4004e13fd000104fb4000a13ed0c0301ef400c207bd0e0301ff4010007fd,0x1781ff4080807f50001147f4001007bd020601eb4940407b51a0101ef4003e07fd020b01ff49c0407fd0000343f4012e07bd050601eb4940a07bd1a0281ee4010407fd,0x3281ef4681c07bd0000423f4cc1a07bd004181ff4281a07dd0d0801ff4340807f50006947f4006a07bd1a0681ef4002e077d0e0b01f74342c07dd280101ff4280407fd,0x1f01ef40014517d100601eb4300807bd001c01ef4007007b5000a01ef4002807b9003301ef4942007bd002901ef4cc1c07bd002481ff4281c07dd0e0201ff4001c51fd,0x606ff400221bfd000486fd400006cfd000706ff4001a1bf5000106ff400041bf5000286ff4003709fd000c06fe4014007bd000781ff4001e07dd000c81ff42808077d,0x118bd8001006f6020401ad8001006b6020601b9800c202f6000f81bd8000448f6020318fc8080c0bf5000302fd4080a06e6003f86ff4080c1bf5000806ff40000d1fd,0x34ff4002806fa00030abf40000d2fd0c03026d8007206d6000e01bd8000c20f50e03027d8000c26fd000042ff4006a06f6110681bd8000c24f5000342bf4000c0bfd,0x4016f8000a0bfd020281398001005ee0204016b8001005ae250101798680405ea000f817b8080a0bed000282fb4008c0bfd000781b78003206f6002e81be80000d4de,0x28ff8008205ee00028f3e8000a12fd004d81738141809ae001c81778003805ee0002883f4000a5bfd0002903e400010cfd0032817b8681c05ea000289bb4000a24fd,0x35bf4021a0bfd000602fb400340bfd00000cbf400640bbd00000caf4002c0bfd001382ff4007e0bfd00000fff400ac0bfd0000297f40090a5f50000357780000a4fe,0x1782ff408080bf5000402ef4006402bd003182ff400043ffd002382ff400500bfd000502ff400200bfd002802ff400080bfd000202fd400b20bfd002c02ff400ae0bfd,0x1053a800cc02f6000116fd4000089fe000114bb8003408be0001103f400141fde000f813d80000a6be000d07ff800002bfd000b809f8005802be000f85b78000464fd,0x4013d8000078de0000077f4005e08be0204012d800041dbd0045020f8001010be0004012d800f0089e001c022d800aa08be0004076f400001dbd020601398000414ee,0x2a3f4001e02de000104bf428040476001f00bd94c0404d600010f3d8080812f5000104bd4000019fe002e00af800ee02de00010efd800ec02de000029ff800043af6,0x1603678002c24dd00138abf4004e1cfe0013883f4002264fd0004993f40000aafe00010bbb8000431f6000119ff4009402de0001013d80004a8fd000012b780000a9fe,0x8893f4003424fd000043bf40000d7fd000b845f8002c2afd000b825f8003816fe00001b7f8002c20fd000b83978381216de001603a78002c26dd000b83578441a16de,0x21037f8000044fe000783778281a0456000684bd4006a04f600002aff428220dde1106813d8001a2afd0006903f4006624fd000509374002024fd0002093d400010ffd,0xa0702778380809f60007083f40000adfe0007103f4006626fd000509b74000826fd000044bf4001226fd000d09bf4000111fd00001bbf40000acfd0006a7ff4000110fd,0x21096f8004a0fde0012867d800205bfd000036ff40000dafd000044ff40000d9fd000727ff4000079fe00002bbf400000fde0a0701178001c12fd0000363f4009209fe,0x1006026b8300809b6001c84378007204d600001eb7400501cfe0005073f8003804f60000022f800002dfd0014083f4001420fd0008083f4000820f50006082f40000dcfd,0x2f053e8000114fd000899ff42822047e00088faf8002212fd00140abf400142afd00020abf40000affd000499ff4001e09fe00078277800008bfe0a02025d8001212f5,0x37f7400008dfd00590efd800768df5000037b7400008cfd00588ebd800748cf500078333800320cee000017ff8001812fd0000377740000b0fd001c2c3d4002804fa,0x22d3740000b4dd00022cff40000b3fd000023bf400a612dd000212f74008212fd0005049f4002012fd0009055f40000e2fd000912f7400004bdd0009387f40000e0fd,0x2dbf800008ffd000008ff4002023dd0007ad778001ee4de002203f78001e23dd000008f74001e19de00080dff4003237fd00000dff4001e04de000c813d80000e3fd,0x45bf4000115fd00002437800006ffe00480bb3800de2eee00001eff401ca31d6005b8c7d800627bf5]
def p10u2d4 := pageBank extraWords 8 736 41 #[0x220d0c7a80000610f7400004487ba00000443dd00000262fa800004063d4001020316a00001018b500040c0c7280006200bd400007c31ea00083043d500004361ee800001063d400101431ca00080c18f1,0x1e0601ea805d0300fc400035007aa00500c03f1000ca101f880022180f5400010cb5ba00001e18dd0000190c7a80000a063e4006024316a00007218d500001c0c7a800e04863d40000022ffa00006a18f5,0x680506568000029a3b4004014076a00080a15e500100501f284080280e94004014074ad0080a03e100680202f2801f0280f9400039807ba00003203f50000020afa80000400ed400101407ca00001e60dd,0x141f01ea80000f857d4000298076a00683e03f5002e0201ba802c0100ed400f85807aa000004a2f50000d501ee80005200fd400028c07ea01040a03e5000a3c01f88a0c0480e9401c81407aa00700a03e5,0x7801ea802f0400ed40010202b6a022810033500101001da800004056d403c020072a01541003b500040c0af280020a00f9400105007c200011203f500045201f2801a0400ed400031c05ea00006808b5,0xaa01fa80021700f9400000997ea000004caf500940201ea80002500f540002a407ea003c0403d500b80201da80770100f5403b00807aa00014e03f5005e030aba80003480bd400000991ea00001015f5,0x2e1101be80170480dd400e05807ea0000da03f5002e0e01ae9c090b00f54016038073a00002c68dd002e0d01aaa20d0b00f54016034072a00001aa2d5004e1c01fa80002500f740000bc2afa0008081575,0x341c5a80003c80fd400003c07ba503808035500920901fa940e0480f540070242bea00001468dd0000008cfe800000463f402103407ea00008803f5001e0d01ea80001a857d4a0883407aa00441a15f5,0xbc1401f8800073853e4a0881006ea003c1203f5001e0901ea80004580fd5006024074a00301215b500721001ea80001c8575401407007ea00283803f500001c0afa80001a03f740000d033ea00d0200cad,0x747e80440780f5400003dd1ba003c3203d500000f64ee800f0200f540000c42aea00001e15dd0000e60aee80000c857d4007830079a00641803e500005f01fa800034832f400a01007e200002815f9,0x80a0600e28006428075400333403b200023601dd01080400ea8005420073404201803aa00700273dd0004cc00ea801c1e8077400046803ba00012003dd00006f01fa80901700f340378b807ca00016c03f5,0xa01436680008e0077404281003aa00150a01cd00320600ea805d030076400a01803b2601812019500380600ea8002310075400401803aa10200c019500100600ca8061010075400112003aa00180286d5,0x8900ee801a04006740020050daa00014801dd0000a300ee804102807340028f003b2283012018d00380500e680080280674202810038a00200a01cd08100500c680080280636501014038ad0080a01c9,0x43b00ea800053807740010e803aa101002295500011e00ee8002438075400401003aa00bc10019d08100400ca808a0400474004040033a002008019500700800ca80550400674000474113a01980401d5,0xea1c00ee80000400674021094033a00943201d50000aa00ee800217007340010c403aa00080801d500011f016e80005480774000008d5ba00f80401d500043c00ea8002350135400006403ba017004019d,0x1643b00ea80b11d0075409021c03aa0000be01dd00000c356e8014020076402f05003b200447c019d000011356ea204008a57400022c03ba202402295540180900c69804048065400e01003aa00700229dd,0x580200ce80650280735a070140392007c0a01cd00380600fa9c06048075401a81803aa88340c01d5003e0600ea80000e0f7f40001bc03ba01bc5c01cd016e3100ea800000c87740000659dba00640801d5,0xad00ee8042068077400011003ba00d40801d5441a0400ea8017088057400b82402ba00702c01dd00006d00ee80270e00774a0101002aa0008082975003e0400ea8000530067400d07c03ba005c04015d,0x917e80005b00774a0881002ba004408297d001e0900ee800045807f4a0202402aa001012297500501c00ee800a0e0077400e01003ea00003829fd00002d00fe00003c8077402482403ba70101201d5,0xf186e80000c8c3d400000249fa00000091f900200c185680001c0c2d400000911ea00001030b5000a0c18568002028c39400015021da00000a54ed00005491f6800074953b40000099fea000000e9fd,0x413027280000f84fb400104c2dda009c0413ed00008209f680140301ee401a8180f6a00200c07b508180603d280610101ed400f8180fea00382606ed001a13037a80020981b94000030d77a0000046bf5,0xf09e680000c84fb400504c08fa00007c13bd00004909f6800a0704f3400704c09da00281a13dd001a130876800d09813d400005c26fa00382616cd001a130b6e80280104fb400500827da00005e13ed,0x45203d6800a0f81f7400f8100fea00683e07bd00002b03fe00170101df400f8580fba00000126fd00001a685e800000497f40328140f5ad0380a07a900100503d6ca020281e95a010140f5200001e13ed,0x93fe80002201ff40078340fba00281a515d006a0403da80170701d7400b8340eba5008080775007c0203da80080201ed4000020a37a10300807a500041403d680020a01ea40330080f6a00011207bd,0x1eb503ce80440781f7400003dd5ba00000129fd001e0c03c680190601eb400017c0f7a00500807b900bc1403dc80250781e740128640f6a0000f207fd281c0403ae800a07145740002b40f7a00000128fd,0x95fe80001a86fd400883437ea000004d1f50000080dfa80020406ed4000020376a0008181be500006c017a80000f86fd400101437ca0002541bdd0000720dfa80005086fe400106037e2000000eafd,0xc6305f88002030ffc400018817ea00300c0be500640605da80061f82fc400281817ca00001e1bdd0000190dfa80002e86fe400005037f20030121bb50000390dea80000e06fd40001b0197a0038121bf5,0x2206127a80009601af40000c80d7a00000c3ff900000269fa800003077d40010183b6a00200c1db50000060eda80020a01b88000009a5ea00000c2bf500000252fa80080302ed40190080d6a0000900bf5,0x4051ff480050202f9400d01417d200c80a0bad000a3f05f480000308f740000186fea0000012edd0000063d6a8000030b7d4006018416a00380c20f5000c09137a8000004b7f400001957ea00340c2af5,0x1c052074801a0289ba4000014ddda00000a1dbd0004051e7100020284b940000143bda00080a1dad00aa0802d5000802876b40000143b5a00080a5be500040520748000028afb4004014175a00c80405ad,0x2c05de8000004d3f40003b017ba00000133fd00000075fe8000004cbf400000263ba00000130fd00000097fe800002acfb40000151df200000addcd0000053d6e8000028b7b4002830415a00000ad8ed,0x9afe80003b02f740000e817ea00008ed67d00000405fa800c0202f9400005017da0000280be900005205f68000003b7f4000068657a00c8080bb500003276de800019012f40003ac657a00002e0b7d,0x2c0fcf00000b0af7400012817ba0020080bb5006402025a8000040fef4000009d9ba00005c0bed00003105fa80000782f7400501016ea014c080bd500003c05fa80002e02ef40001dc17ba0000760bf5,0x26e7a80000136fd4000009b5ea00000138fd00001a0ede800004102f40000026ffa000004d9f500141f022b00000f84bd40000026d7a00003e40fd00000a15ee8000020afd400006857fa00002e1f5e,0x10040eda8000040daf40000206c7a0000f01d9d000008774e80001c076d40001543b7a0000201dbd0000040eda80000e8daf40000746c7a00003aee9d00001d185a80020604b9400105009c401780414e2,0x2467a80000404bd4000001e1ba0000081df500004a044f0000042a2f4001020256a00005e1dbd0004040eda800007822780002e0116c00001012b5000008784e8000042c2d4000021df7a0001141d3d,0x225ee80000138fd400101169aa0000048ef500a602096a80020212f5400500824ea00082415750000e2017a80020912f54000009c1ea00000037fd0000026fee800001237d4000009bdba00000139fd,0x17122e80110b093740000b0493a00004e2dfd00001c327e8000003c7780000027dfa0000047bf50000025cee80000104bd400000a7bba000000b9dd0000009e7e8000004eff400000275fa00000423dd,0x24157e00000d35fe400005c54fa00002e1c7e00001616fe8000003cbf400005c40fa005c1c095e00000e36ef000e0b0837400005c4cba00242c26dd00002c134e80003705b7400b8441abc00342c2add,0x9ffe800006a3ff4000000e1fa00001a23dd00140d092a80001a84bd400001157ea00441a12f500140d156e800d020abd40000355ffa00008424fd00000f126e800a020915400504449ba00440824f5,0x281c0404ab000e0484bd400012441fa00281c20dd001c04107a80000050bf400000283fa002808265d00000079fe800a0489b740020244dea00004026fc000000a07e8000051bb7400000125fa000012acfd,0xf107e8000078837400501040ea00401820ad001804105a800012a3ef400009447ba00001e5bdd0000192dfa8000002ebf400000289fa00000143fd00000011ee800a0704974000001e9fa000012aefd,0x7b7e800a04849d4007830131c0000be09b6001809095a8000003d7780000e425aa0000207add0000043d6a80000e19ff400507008ec00003812f50000000ede8000140b7f40000285bfa0000082df5,0xb246fa80001d517d40002c519ea00001823cd00000c1bf68000003e3f400003097ba00002812f90000147bfc800a08849f400004497ba0028082a7d00003e155e80000488ff400782447ba00001223dd,0xe411ee80002208f7400003d77ba00017823dd000023a4ee80005d88f7400006447ba00001e37dd000000a47e80000208f740000106fea00000147fd00000f096e80000c84bd400012dc3ba00007746f5,0x7d6e8000003e7f40000b9f59a00005cf9ed000031a76a800018d37d4000394f7aa00016e7bf5000000a67e8000002f3f400000177fa00001f4bdd00000fa56e8000079c3740002d447ba0001780fdd]
def p10u2d5 := pageBank extraWords 7 135 42 #[0x2e0e0480d540038da03d500000b9a174000058689d2e110680d540001e203d5004a0400e54003c1003950069010329400082815e100027385384005c3e0355002c0f80e56a8200a03a100000053f7400082818e1,0xa168077000005a29fc00170e0057400585a01dc00001e8b7f0017c1201953804008a55402e010019504051e00706a8200a0189000034852e4783012038500007a80f5400d01e0c8d00340c83294005c380375,0x3e0104e9400283e13cd0000098afb0005c04136d001f0985b3410500c07a100000a1aee40008186ba5000f060c23400641830a5000001247c400001e54cd0000a8153340001ec01fc141c02005540070082975,0x20a06f8401b0040ca5000f3801f7000017407fc00003801ff010500807a1bc020a01e8400285607dc00170f81d7400585607dc00440784f340000f213ed140e098113400008813ed00170704d34005c1a135d,0x160ae740050080be1005e0a02f8400080a8ee1000802bbea400200a362d005502876a400143a362d0008028fea40014780be1000000545f400200c363500060e8d8d400200c3fb100140302f840000d814b9,0x42e6740000941d9d00000408e7400001152b500005c076d4002008363500081b220d400001e1d9d00040e8d8d400746c883500020a04b84000828f7e1000a0f849540028082b55000015903f000002e2b5d,0x1223ff00028482adc000057893f000002e2d7d0000073cb74005c1c205d001704899740000da26dd00161009b7000002e6e5d0000161ba74005c1a2a5d001708891740058482adc000016993f000000153dd,0xa0e049d400005a67fc000a020b5d400004023fc000f1008f70003c18208d00002f882d4000014f45d140e0484954000040aefc140e0208154000014f35d1404048995400284026dc0000052497400015820fc,0x1e925d00004908d7400000156dd00000055774003012238d000004be2d400000154dd]
def p10u2d6 := pageBank extraWords 6 15 34 #[0x5c40265c17120a97021223631910e8d8c5b00414a1171581d703c2670cc0009aebb0002670ec0a098af305c3e134d130b0af3008286ba1171680571a40414a1]
def p10u2d7 := pageBank extraWords 5 1 31 #[0x5c262b4c]
namespace Cp9u3d4
def R := chunk book p9u3d4 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe noNext ok
theorem c0 : R 0 8 0x80100200400801002004008010020040080b012000a58010020040080f0020040080b00200400801002028a580300200c058030060040180b00201c0480500200c0480300200c0480239e0040180b00a0940280900e00c0080501600c0180300a010bb80300200c0180500202c0080700200c04801006024058022ee0040180900a0440280900e00c0080500200c02805006008bb80700200c0380900a0440280900e0040080501600c028022ee02c0180900a0440280900e02c0280901601402803006008bb = true := by decide +kernel
theorem c8 : R 8 8 0x8010060240281100a01404807006004098050020140580500a008d18030160040080500a00c0280100200c0180900200c05801002000d18010020040080100200400805012004098010020040080101600400801002004058090020040580900a011558030020040080b00600c028030020040480100600c058010006340180301600c00805016024028010120240180b002024011770060040080100a00c018050060040080900200c0180b002000c680b0060240281100a0240380b00a0240480500a008a5801002004008210020040080b00200400801002028a5 = true := by decide +kernel
theorem c16 : R 16 8 0x8010060240281100a0240380900a0140080501602c008022ee01c058010020140180300a0040180900200c058010105840180b00200402805006014008010120040180b0020240117700602c0080100a00c0280100200c04801012004048022c200c0080301600c0180100602c008070120140080301200c00803012008e780300200c048010060240080700200c0080300a02c028022ee004008010120140880501201c0080500200c0280500458404809012024088030120140480502202404809022014028050120140480300e0140480501205c0280302200c0180500a0418c = true := by decide +kernel
theorem c24 : R 24 8 0x40280301e00c0280101a02c0180b0160240380300601c0380631a01c0080300e0240281100a024038010020140580300a008bb80100200400801002004008010020040080101602c008002ee004008010020040780100200400801016004008010005840080100200407801002004008010860040080100202c0080100068c0080100200407801002004008010160040080100052c0580b002004028150120140380100a0040280b00600c0080031a0040180100a0540480500e024028050020140580b002008bb = true := by decide +kernel
theorem c32 : R 32 8 0x400801042004108010020040080101202c0080104a0040080100202c058150020041080100202c0580100206c0480b00e0018c80100200400821002004008010860040080100202c00801000634008010020040d801002004008010160040080100052c0080100200400801002004008010020040080100202c0580100201c001cf00600c058030020140580900a0040480900602c008090045dc008030020140a805012014038050020140480500200c01803002000dc80700e02c038090160340280301601c0280701601c0480700a01c0280639e0140580700a02c0680b00e02c038030120240380300e018bb = true := by decide +kernel
theorem c40 : R 40 8 0x1002004008010020040080100a024008130020040080100202c008010020040080b0120040080b012014022ab0020040080d0020040780100200400801016004008010005dc008010020041080100200400801002004058010020040080031a0040080100203c008010020040080101600400801002000bb80100200400801002004078010020040081300202c00801002000d180700200c0380100a0540480500e02c0080501201405803006000d180100600402815012014038030020140080501600c01803002000d180101a004008210020040080100202c0080100a000a5 = true := by decide +kernel
theorem c48 : R 48 8 0x80500603c0180501a01c058030160240380300601c038062ee004008010020040080b00201c0080100202400801016008bb801002004008010020040080b0020040080900202c018142ee004008010020040a801002004018d1002004008010020040080b042004008010020040a80b00e004008150060940080b004c64008010020040080100202c008010020240080101602c0181431a00400801002004008010020040080100200c00801016008bb801002004008010020040080b0020040480100202c018142ee004008010020040080100202c008010020040080100e000bb = true := by decide +kernel
theorem c56 : R 56 3 0x40380b006024028030160140280701202c0380500e0140317701602c0180700e00c0680b00e0140580701202c0380700a010c680900601c058090020040280300a0040080301200401809002020d1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 8 0x20140280500a09c038050060140980f0060140180f0320140280700600c078050060140180f00a05c0180d0060140e80300a00c0881f05a0140880300c00c0380500e06c0281b00600c0a8030220940180f0060429f8070160240281100a024038030160240180300e2c4039c501a2ac038e900e5ac0300300e089298090120240481100602402811012014048090120440280500a0240280900601c0280902e0140480300a00c0a80900a0440280f16203c5585f1ba14ce180f38203c1142101602c0580b01602c0180b01202c0580b016094058030160240580b016024038090160240180901600c0581b16206cfe81d15606c798af1d206c113b300200c0080502a024028070060040180901601c588073f6034fc8072d201c5780704601c1d25300602c0180300a02c0580b00e02c0180900602c0180716201c6e80d15601cb480715e01c578070449fc008030120140880501201c018010060240580716201c6e80d15601c748072d601c1180600094c0280500a014038050060140b80301e0140b80300a0140280700600c0780500603c028170060140180d0060140e8030220841680502200c0280300c0040381b00a06c038050060440880300603c1280301e03a94 = true := by decide +kernel
theorem c8 : R 8 8 0x100200400801002004218010020040f80102601c018010020040f8010020040081f00205405801002000068010020040a80105e02c018010860040f80b04201c0081f03e01c0380b04201c1080f05939c0380100e00c0380300e0140180f00201c0380300e00c0280101a0340680d01a01c0081500e01c2380700e22c0380102600c0580700e01cc380700c0240380300601c0380600201c0300500d2ec0380500a01c008070160140180700e004018070160140680d0020340480300200c0f80700e11c0380701201c0d80700a06c0080700e61c0380301201c0d80700e0040380889a02c0380100e0140380900e01c0080300601c0480d0020340180d00c02c0280300201c0300901601c0280701e01c008070060040f80700c01c0380700a01c0280703601c0180e8c60140280500a01c0280300a00c0780502600c0281300a014038030060140180f00a04c0180f00a00c0680300a00c0a80503a03cb780300a0440180700607c0388b00e0140d80301e03c0182501e00c018150294a40280500a014038050060140980300a00c0780502e0140280700600c078050060140180f00a05c0180d0060140e80300a00c0880503a00c0300500601c0381b00a06c0180f02a00c0182502a00c0780e9fa02c0580b01602c058030160240580b01602c1280b00602c0480b01602c0480701202c0480301202c0180b0362c40d8dd03a2ac0d8f315e3a40d82276600c0580301202c0180901601c0580300602c0480300e2c40393d01a2ac038af00e5a4038af00e0893f = true := by decide +kernel
theorem c16 : R 16 8 0x40580b01602c0580b00602c0480b01602c0582501600c0580901602c0580900e024058090060240580900606c2581b12e0700d81b04402c2081b074ecc008030020140a80900a01c018010060240580300601c37807066030088060320180480707601c1127f00602c0180300a02c0580b00e02c0180901200c018070de01c1980c01e01c1180602e018038070749fc058030120140880501201c0180502e00c0580901200c0180300e1bc038dd01a2ac038af00e71c038e300e089608010060240281100a0240380300200c0480b00600c0383d00e0cc0600d00c0540382300e0ec030124fe0140280500a01c0280300a05c0180f00a05c0180500a0140380300603c0280301e0140b80300a00c0680300a074018110420b4028110060140180602601c0d80503600c038030220440181100603a73801002004008010020040080103200400801002004008010020040a8010021740080133600400813016014008010020040093b00200008801002004008ab0020000680101a0340680c91e0040080100210c008010020040081500204c01805002054008010020040080102a0040980b0020040001100210c00813016084028010020040a80001e02c0280102604c018030160940182501e0b273 = true := by decide +kernel
theorem c24 : R 24 8 0x80500601c0080701601c0180300e0040380b006034030270020340480300201c0480700200c0f80700c0940180701201c0d80700a06c00807012019d980500a0140282700e014018050060640281700a0140380300603c028130060140180f00a00c0680302a0140e80f17600c0280300a0440181f00e11c0180700e0140d80302a00c0780502e04c018110053f40280501e0140280700a00c0c80502600c0280500a01c0180301e0140180500603c028170060340180503a00c028030220140e80300c08c0180700e06c0281b0060540180502e04c0181100603a688030060340380708e00c0980700601c0180604600c0380300e14c4702100607c0385300601c0180700619c0381301a17c0380d01a0340680300e0540384700e03c1080700c07c0380f00e03c038060253f40380500a01c008070160140180700e004018070160140680d0020340480300200c0f80700e11c0480703601c0281b00201c0301f00a0240480703601c0080701201a1080500a0140280700a00c0780502600c0280300a05c0280500e00c0180f00a04c0180500603c0280301a00c0a80503a00c0280300a0440181f00e11c0180700e0140d8030220940181100603a5d80700e00c0380300e0240380100e00c038030060240381d01a0340680d00a00c0080100e01c0301d00e0180c80700a0040380700e2bc0380602a01c0480100a01c0880700e27c038070ba014038109ce02c0180900a0440280900a01c0180b02e00c0580901200c0180300e1bc0393d01a4ec0301d00e7240398700e0896b = true := by decide +kernel
theorem c32 : R 32 8 0x40180301a01c0385d00610c0380300c0cc0180700601c0180716e424ce80304201c018070061a4038b700601c2180d13e0340680d0060340180708601c2e80701e06c0380f04201c0303100e0181780700e1142253f00e0040380b00e0240280100601c0580300e0240380101a02c0680500600c0580103e01c0385d00a01c0780700207c0180b01601c0380701607c0280700601c038060560122680700201c0580900e0140380300e02c038070060040680b01a00c018030160040f80700e1740080700e01c0081f00a0240180701e01c0581f00a01c0180700e0181480286e01c0080900e0240380500e00c0380701201c0180101a0340280904e00c0180300201c0303100a01c0780700207c0080700a0140280700601c0780700e01c2980300a06c018068c60240380100e0140380900e01c0080300601c0480d0020340180903200c0280300201c0302f0060140280700a01c0780700601c0780700207c0080700e0180b80500606c028068c600c0180d00e01c0180605a00c0380300e1740181700e00c0385300601c0182f00e00c038270060bc2990300e0340380d01a034068110062040381f03e01c0380605601c0d81f00e0181480704207c0381100e27a9f80100200400801002004008030020040080102a0040080100600400801002004058050020040580301600c1091b0423dc188bf0423d40f8e804e089d980500a03c0280500e0140180f03200c0280300a05c0780500a01c0180301e0140980300a00c078050060340181500a074018050060140880303e01c2380300e01c0281b0060540180f0060441280302200a89 = true := by decide +kernel
theorem c40 : R 40 8 0x80100200400801002004008010020040080100200400801002004218010000ec008010020040a8010020540580700609c0080101602c0080101a001d980100207c0080100211400843002004038030020040081f0020040080103e0040a80b00200400039002004008150020540580300210c0080102610c0582100e0040a80103e01c0380703201c074d10020040085d00210c0080100200400039002034038010ce19ccf801042004338010020040080105e02c008010860042e80103e04c0588f01a0940080006e0040f80103e02c068010000d40680d01a0027e801002004008010020040080100200400801002004008010860040085d0020040a80100205406803002004000370020040080102a0040580100202c0580100203400421002004008010020040980103e0040980100201c018010020040f80100207c00815002004058010020001a80102a0040a80100202c0180102a0540081500207c0582100e01c0f8191760040f80700d39c068070020340480700a01c0180701601c038030020340580d00e3640180300602c0081f00e01c2e80100e01c0380103e02c0380901600c0380f00e02c0f80500601c0380605a00a3c80700e0040680b00e0140380300e01c048070060040680d00a0340180300201c0303300201c0280701e01c0081f0160240580300e03c0380500e00c0380700e174018050351340380d00201c0580701201c0380b00e02401803016034028030060340580700a01c0280101601c0180701e01c0581f00a01c0180700e01c2e80300a069e4 = true := by decide +kernel
theorem c48 : R 48 8 0x100200c048050220140280900e00c0081300a0040280b00a0140180707a01c8380c06e01c2080608a01cc3807044b5c0080701601c0480700a01c0380b00601c048030060340580d00a00c0180d01601c030450060040280701e01c0280101601c0180701e01c0581f00a01c0380700e01c2e80300a06a3c80b0060240281100a0240380b00a0240480500a00c0383d00e41c0603500e1040303100e08c030004fe0340380701a02c0680900e0ac060430160ac028070160340280d00e034058070620340604100e0340280d04e0340182701a0340580d0120340280d00a031ef8030060340380703200c0380300e0640181100e00c0780705601c0182900e00c0380f0060a40380300e0301f80701a0341380304e01c0680704201c0181104a01c0c81b00e01c0780703201c038070320628980700e0ac0680701a1a40580704a0340380d00e01c0603f00e0140180f01601c0280700602c0680d01a02c0380301201c0482500e01c2380700600c0380700e01c0380700e0181e47900e01c0680d00a01c0080701600c0180700e0040380b0060340080d01200c0080303e01c0384700601c0480703601c0281b00201c0480700201c048067920140280500a09c038050060140980f0060140180f0320140280700600c078050060140180f00a05c0180d0060140e80300a00c0881f05a0140880300c0f40180700e06c0281b006054018030220940181100603a9f = true := by decide +kernel
theorem c56 : R 56 8 0x40080100248c00843000144008010020040080d00e0043386609e0040780100219c0080100219c0080b002004218012460040f81301623c068250020002680103e0040f80b01a0040004b01a034068009fa0040080100200400801002004008010020040080100210c008012460040080009a0040080b0160040081f0020040980d00a0040080100207c0080b002004068008160040080100204c008010020540081300200401805002054008010020040a8010260040080b0020040004b0020540a80102a0040980b0420140081f00204c008010160140181504c06c0081500600a7380300200c058030060040180b00201c0480500200c0480300200c0480300c10c038970181240386300e2b95580300200c048010060240080700200c0080300a02c0280300c104039070180ec0384100e18c038af00e0895580100601c0580701201c0680700e02c0380900600c0580d00a00c0180103200c0580700a01c0180b01601c0180701e01c0581f00a01c0180700e0182380300a06a0580100200404805022014048070020140080300a0140180607e01cff80c07201c2080606601c1d807044a5404809012024088030120140480502202404809022014028050120140480300e0140480501205c0280302200c0180500a044079cb01e67c4f90716e674079c101e08a10 = true := by decide +kernel
theorem c64 : R 64 8 0x201c0080b00e0240380500e00c0380701201c0180101a0340280d00600c0080700c14c0080700a01c0780700207c0380b01202c0180701e01c0380700601c038070ba00c0281a8c602c0180b00a0940480500e02c028090120140280300e12c038fb01812c0386300c0bc0382300e0e93f801002004008010020040080100200400801216004008010020047d80100210c008012160040080b01a0040080103e004008010020040081f0020040980301a0040080d0011340080100205400843002004008010060d400801002004008010020040a80102602c008010020040080102610c0580504e0040080103e004098030020040a80102a02c0180304e00c0748f002004008010020040080100200400801002004008010860040090b002004008fb0020040580d0020040f80100204c018010020040080103e004008010020340040b002004008010260040080102a0040980100200c00801002054008010020540f85700204c00801016004008011f60040a815002054008130160141380103e0040980100200c0080304e0040a80b00539c00801002004008010560040080100200400801002004000510020042180100219c0080101602c0080100207c0080b0020040080103e0040081301600c0281d0020040680089a00400815002054008430020040080100601400815002004008010020040a80102602c008010020040080102610c058050020040081f00204c058050020540081500600c0182700603a47 = true := by decide +kernel
theorem c72 : R 72 8 0x80100204c008130260040980102600400801002014048010260040980102600400801002004058010020540085d0020540081300a09c0481100200400801016024008010160240280491e0040081f0020040081f08a00422801026004008070060040080103e0040a80103e0040080101600400815002174008000ae0040080b0060040a80103e01c0c8070360040a8010160840380700d344048090120240180900a024028090120240180900a02402811012014038050120140480500600c0480500a03c2580f0b609c658631ea03c7981b044ecc01801006004048090060040380100602c0080300a01c258070c6034658070c601c318072d201c1127f01a01c0080b00e01c0680700a01c0180700e024038030020340680501609c01803006004038060aa0040380500e03c0380103e02c0280900601c0780700a01c0180700e01c2e80300a06a5280700200402815012014038030020140580300a00c0382300e3ec0605100e6240305500e5ac038224fe0040080100205400815002004008030020040081500200400801016014008010260040080700a0040081500600c0580304a0842582009e27c7d81f33a07ce1853045084008030020140a80900a01c0180102600c008050160140280300e12c038fb0181340398900c14c039c700e08960 = true := by decide +kernel
theorem c80 : R 80 8 0x80101a0040080f0020040080b002004008090160f4058df0022fc00051000174008ab01a0892980100203c0080100203c0080100200c0280100200400811002004058050220040080100203c058050020040780b00600c0181918219ca886609e064cf81915603c11421002004008010022fc0080100200491801026034038010ce004008010ce004008010320041786739a02c0080108610c0080100232c0081508602c068010022fc0081308602c0680102a004cd80d01a0344f80101d4fc0080100200407801002004008010260040080b0020040080b07a02ca88011960002d80006e0049d80d044aac00801002004218010020040080102a0040980300a0040a801002004008010260040a80102602c0080100016c008150860040081308602c108050020040081f00204c058050020540a80300600c1380301d44c00801002004078010020040081300200405801002004058c101637c008bf000134000590022ac0682252a00400801002004008430020040081f00204c038030020040081f0020040080103e0040a80b00200400059002004008150020540580300207c2180100204c2180b04201c0081f03e01c0380703201c074fd01602c0580b21202c0582501602c0580b07a02c0580b0560340580b03202c0580b0160040580b0120140580904a0040585d01602c0580b00202c0580101415c0580101a03226 = true := by decide +kernel
theorem c88 : R 88 8 0x80100200400801002004008010060040180b39e0046f8000d60047d801066004e28070448f4008010020040006b002004008012160040980d002004008010020040080102a0041780b00200421843002004000670020542180b01a27c008000c60040984301a4240080102a0044080b01a02c1280d0d22783453f0020040080100204c00801002004008010060040180b0163b40095100019c0006500241c0093d00e0894a8010020040084300200400801002054008130060040080102a004008010020040a80102602c00801000194008150860040081308602c028270020040081f00204c018010020540a80b04a00c0182700603a8980100200400801026004008010020040080100600c058ed00237c000630023ec00907002374038224fe0040080100200400801002004008010160240080101630405951000184008cb0000ec008ab01a0893f8010020040084302a004008010020040a81f00601400815002004008010020040a80102602c008010020040080b04a05c058050020040081f00204c058050020540081500600c0181504c17c008149ce004008010020040084303e0040080103e114038650060040080103e0040080100207c00815016004008000ba0040080102a0040a80b006004218010160940b80b04201c0081500207c0380700e07c0c8e100207a9f = true := by decide +kernel
theorem c96 : R 96 8 0x80d00e0346880701a01c3d80d00e0341a8070f63447080d00e0341580d0560ac1582b01e01c5382b0560341883101a0340694d01a09c1880d01a0340694b01a0741880d01a52c0680f01a2040680d01a03c06908a7e0140180f0060140180d00e024088030120140280500e01c068ed0560f40694d01a12c0683d01a1bc038225560140180f006014068070060440380500a0140280700e0347682b182034a580d0960303780d0de01c1129500600c0680700e0640180700601c0c80302201c0180705601c0182900e00c0380f0060a40380300e0303780701a0341380304e01c06807032084038070360840381b00e01c0c81900e01c0380f00e0627e80500603c01805016034038030220140480500a0140380701a3b4158c101a52c0684b0180fc068b100e089558010020040080100200400805002004008010020040080b0020040080100202c0481b00200402801016014128ed02a37c0a85b12e3dc0a8dd036089d9801002004008010020040080100a0040080700200c0594f0025440006d00218c009070024f4038224fe0040080100210c0a8010020040080102a07c01801002004008010020040081503e15c00813016004008010020040582502e02c028270020040081f00204c018010020540081501600c0182700205273 = true := by decide +kernel
theorem c104 : R 104 8 0x40180b0020040280300a004008030120040480101200c0394b00c18c068bf00e6240384100e2bc0382252a0040180900a0440280900e00c0080500200c0280500600c0306f00e41c0605900e1040305300e38c03822556024048090360240380900a024028090120240280d00a0240280900a01c0280900a0240280700a01c0280504e3b4148c104e1282191b04e2c40d8227660140480700a0240680900e0140380500e0140380701a53c158c10181d40684b018104068b100e0893f80500603c0180501a01c0680500a0140380700e01c069cf0560f40607301a08c0683d01a2c4038224fe01c0382b01a034038070181cc0380d00e01c0686701201c0880701600c0480703a01c018050060340680b01601c0280b00e01c0380901601c038060e20140380700e01c0281100e01c2e4a501602c0580300e0240281100a0240380300a05c0480901200c0180740201c1980c0ae0183880704601811807074b5c0280501e00c0180300a00c0280300a01c0680300a04401805006014b880700600c0380f00601c0180301e00c0180f00600c0c8c10ce0f46884b03272c0c8b101e08a10 = true := by decide +kernel
theorem c112 : R 112 7 0x400801002004008010020040280900204c008010020040080b0020040080100202c0480100202c0480500a094608251be0546504917e0545581d044ecc0180301600c00805016024028010120240180b002024018060ea0183680c0c201c3180708201c57807044aac0380100601c04805022014048070020040280b0060140180707a01c1980c0ba01c208060aa01801807044aac0080100200400815002004008031a20040080100200400801016084008010020040081501601c0080102a00c1280101600c1083d042544338fb03e41c0f8dd0be08a108070160040080500600c0280100602400803016004048060e60183580d17e01cc480708201c74807044a540180b00200402805006014008010120040180b0020240180729a0183380d19601c318070820180e807044aac008030020140a80900a014038050020140080300a0140180300e12c0306501816c0386300c114039c900e08960 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112)))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 8 0x40280500a014038050060140980300a00c0780502e0140280700600c078050060140180f00a05c0180d0060140e80300a00c0880503a03c8f80300c09c0180700606c038550060540180f00603c0781907a0641983403e08c3181802e0641d81804986c0a81502a0542281503e15c0a83703e15c0a83703203c0a81508a07c0f85702a0dc0f85702a0dc0c81f03c08c0f85702a4ec0f02102a0dc1080f03e15c228ab08807c0a8eb06209c0c8510321440c8510321429480300600c0180d00601c0c80302a01c0c80301e01c0c80301e01c0c80302200c0180d00e01c0c80302a01c0c80301e01c0c80301e01c0c80302201c1580703e00c1480706a00c1480706a00c1480701e00c0780708a0300e8070320300d80c03200c1380d04e00c1380703207c2b807032064578070320600b80703207c2b80701e06416807032060008070320600a80701e0641694901602c0580b01605c108070160240580b01602c1080b0160940582500e02c0480b01602c058250160c4100130120340480b01201c0480b01206c0301101206c0581700e02c0e8b103a3741c8ab03a3cc0e83b15e3a40e822b020140280500a09c0380500a05c0780300a0140280700600c0780500603c028170060140180d0060140e8030220140e80f17600c0280300c0340181b00e11c0380500600c1280301e00c128191620646e8351560ec798191d2060078190457640180301a01c0384700605c0380300c0340180700601c018070aa2000580304201c2a80300e00c3380700601c0b80d11601c0680701a0340680713e01c0b80703a0740300700e018018071662c4268dd0d62ac268af09a5ac268af04608aec8090120240480901204c0380900a0240281b01205c0480901206c0480701201404805022024128090120740280d00a024028110120c40d00900a0180380904204c0380900a06c0300504e2c4139ed0522ac138f315e3a41382304e0eae180500a0140280700a00c028130060140180f00a05c0280500e00c0180f00a00c0280301e0140b80301a00c0281d0060140181100a0740791f0060180180700a00c0d8070aa00c078150322c40c93d06a4ec1d9690323a40c823030002e1 = true := by decide +kernel
theorem c8 : R 8 8 0x20140280f00a014038050060140281301e0140280700600c0280301e0140180f00a04c0180d0060140180502200c1280503a00c0380700a06c0382100a06c0182500600c1280301e064a58191ee0d45f8411ea06474818076060205ad0020040080100207c008130020040980100201c008010020040980102a0040f8010020040a8070020040980108a00400845002004058030160840381b00204c0980b04201c0580706246c188f71062fc188410621042284006e08ad680500a0140280700a00c0780502600c0280300a05c0280500e00c0180f00a04c0180500603c0280301a00c0a81b0ae0140880300a00c0281100e07c0281b00601c0380503600c0880f03246c0c8f706a2fc208f503005c0c8e9030092e180f01e0a41303f01e0601e80f06e0640781807603c1f82901e1343681911a03c3881901e0644680f0e20d4358191f20a4648350520d42480f18e0643a84c0720601b8950fe09c518190ae0601a81905a0601252900e0240380700601c0180500603c0480700a01c018070060240680d01a0340680700a0440380708e01c0389f00e0240b80500a01c0380606201c0302d00e01c0380605201c0302700e0343780d0660a81180c0660341180c03965c0580b01602c0582101605c0580b02e01c0580901602c0580b02e02c1280b04202c0380b01202c0a80b02e02c1880b0160c40480d01202c0481b00e11c04821036024030310120840582500e02c0e84b03a4f41c93b03a0ec0e8220361040e822c0a024048090120240481300e0240280900a06c048170120240481b01201c048050120140880904a0240481d00a0340280900a044048310340bc0280605a0140a80904201403805036018158090420841384b04e0cc1402104e0880c84104e0ec13822c360140280500a01c0280301e0140b80300a05c0180500a0140380300603c0281700603c0280300a00c0680304a0140e80300a07401805006084038470060181480700a00c0780f00603c018110321bc0c8dd06a2ac118f303238c0c8af03208af7 = true := by decide +kernel
theorem c16 : R 16 8 0x8030060340380708e00c0980700601c018060e600c0380300e14c4707100607c0385300601c0180700619c0381301a17c0380d01a0340680300e0540384700e03c1080700c1bc0380f00e03c038060d41941e89520e3302d8950822502701d15e1341163100e0140280700201c0580500601c0380100601c0580501a0340080d01200c0080303e01c0384701201c0d80700a06c0080700c1bc0280901201c0d80700201c0480701a0f4068330541640606d0181340601aa520140280500a01c0280301e0140980300a00c0281700a0140380300603c028130060140180f00a00c0680302a0140e80300a00c0281100607c0384700601c0380503600c088250060440180f0320f40c8f706a2f8258f50321040c8af03208af780500a0140280700a00c0281700603c028170060140280500e00c0180f00a00c0780502e00c0280301a00c0281d0060441082d00a04401805006018358070360140d80300e00c088110060440180f0320f40c833068158248630321040c8230300030d80303200c0c8033e200c1a80c0d200c0c8070321941e80304a0643c8070ca00c0c80703219033803022064168030060340380703200c1280700601c0c80302201c0c80301e01c1580704200c1480700601c0780301e01c1a80305201c1880c0ca01c0680d04e00c138070320303180704201c0c80703206c3c8070320602080701e01c0c80703201c0c80703203c168070320603094903e0782f81f08a2fc0f96d08a07c2205d03e0dc3281915a2b4228a303e31c2281f08a28c0f8910ca07c2287115816c2205924231c0f89114a0d42299508a2fc1888d0ca6042285708815c328650ca7bc22850a5201c0382b01a0343180703e0302a8070420340380c0a601c0d80c0a201c0780d00e0344a8072fe0344a8070c20340380d12a01c3080d12a01c3680d20a0ac6680d1060ac6682b0560ac148070da0ac1a8070da034188451460344a89409e0342280c09a034139bf23a034268450ea0341880c0960340c9bf23a034268310ea0341380c0920340c80c08e0344a89408a0340c8270fe524008010020040081303e004008070020040080103e004008150020540080100e004008010020540084503c10c0080101600c0080101601c0081500207c0582100e06c0580706246c188f71062fc188f5062104228e807e08ac0 = true := by decide +kernel
theorem c24 : R 24 8 0x81502a054658152d820c0a81f02a0784081506e0d41381518e054638ad15a07c0a81f18e0543883504e07c388ac0fe07cca8151960844682918a0783e921146054388a505207c2b81e0f60d41a83530607c285290020040080108a0040981f002004038010020040081f0020040f80102600400807006004008450020540084503e2ec0080101600c0081500202c108070020540081f0160840381b01601c1894d06218c418cb08a3d42286308a3cc11822bb20140280f00a014038050060140281301e0140280700a00c0280301e0140182500a0440180d006014018050060940281d00601c0380500e0840281b00600c0182500603c0c94d0327cc1a8cb0c63d40c8f304e08c13822ad6004008010020040f80102600400813002004038010020040081f00204c0081f002004008070060040980108a00400845002004058030160840381b00207c0a80b04201c0580706212c1886310632c2286308a3d4228f304608acb80500a0140280700a00c0780502600c0280300a05c0280500e0140181500a0440180500603c0280301a00c0a81b0ae0140880300a00c0281100e07c0281b00601c0380503600c0880f03212c0c85b06a32c318f503208c0c8f304e08ae180500601c0080701601c0180300e0040380b006034030790020340480300201c0480700200c0f80700c1dc0180701201c0d80700a06c0080701201c0606901a0cc1505f01a18c0607501a2ba5d80500a0140282700e014018050060640281700a0140380300603c028130060140180f00a00c0680302a0140e80f17600c0280300a0440181f00e11c0180700e0140d80302a00c0780502e04c018110060641e8191ee0d45f0551ea064208191d20641163100a0140780500a01c028030320140980300a0140280700600c078050060140180f00a05c0180d0060140e80300a00c0880503a00c0307300601c0381b00a06c018150060140b8130060440180f03019c0c833068170298630321040c83b03208b02 = true := by decide +kernel
theorem c32 : R 32 8 0x4048090120240380900a0240282701205c0480901204c0481100e0240280900a06c048090260240e81a136014068050120140480503e0184c80502a0240d80902e04c0280700e0240280504e12c1385b05232c1385b0c63d4138f303a08aec80d00e0040480700e0140380300e01c048070060040680d00a034038d900600c0080700c2540280103e01c0385d00201c0280300e03c0380500e00c0380f00e0241080300e0341180c1160a84180c0aa0304b80d075554048090360240480903a02409807012014048090120240d80900e0240280900a044048250120240280d00a024028110120c40280700a024048170260140380701e024108050220140d8270460984482810209c2d05108209c1d81d04570c0180301a01c0385d00604c0309500601c0180700601c018070a62384980303601c0186900e00c0385300601c0980d0be01c0680d01a0340180702a01c2e80701e0840380612201c0780701e01c0308d04612c4a8fb1981fc4a86312813c1196b09a08b1880901202404809036024098070120140480501205c0480901204c0481100e0240280904a0140d80901204c0481d00a0340280900a0241280503e01c2e8050220940280700e024108050220140d82709609ccb82919609c2d04d08209c1181d0458140380100e0240480700a01c0180701201c038030020340480d01a00c0180900207c038070ba004038061220040380300e03c0380904201c0280300e03c0380300e0342580c10e0a83e80c11e0302580d04544c048090120240480902e01c048050360240b805012024048090360240380900a0440482500a0240480903a014068050220941680904a0140480500c234028110220140880904201c0780904201403827096098428280f609c2d04708209c1182707586c0a81502a16c0a96c1160540f81503c2240a83706a0540a96d02a31c0f8ad03e0540f85702a1c41081503e1c4568fb03e6540a9970422341498303c21c908a302a1c4fa8ad03e15c0f0850420d41a98303e31a94 = true := by decide +kernel
theorem c40 : R 40 8 0x2004008010260040980100204c008010020040280100204c00813002004098010020040080b0020040a8010f601413809022004000bb00204c0980b0120740080100a0040581700a094768151be0505c81532e0cc7b81527a074115ad0020040080100207c008130020040980100201c008010020040980102a004008150020040580100204c0087b0020005b80100202c0680701e0040f80103e0540380103e02c0383129e1146f0870c6114198451ee1146e81904565c0080100204c09801002004008050120040980100204c00813002004008010160040080100200405809002054000b500205400813016094048210221cc008010160240280504a304128df02a32c0a0b20be2fc0a8ab07208ac08010020040080102607c0080100e194018010020040f80100207c00815002004058010020005780102a0041780100202c0180102a0040582100e0040a80103e02c1080701e06c3c80700e0c41e8311bc20c6584517e110588451560d4115d90020040085d00204c008010002bc008010020340380105e0b856801036004178010020041780100202c0080102a0042e80b0d20340880103e07c0080015202c068010002940580d01a030508c10c237c560ab1581fc5605a0462ac35822bb2004008010260040980100204c008010020040280900204c0081300204c0080100200400843016004008150021740282701204400800152004098130160940480100202c0480500a094608251be050538151941645f8152760e4115ad0020040080100207c008130020040980100201c018010020040f80102a0040f8010020040580100204c0085d0020005280100202c0180703201c0d80103e0540582100e01c038311820c46f07d1961105184517e1145583504565c1287904a1e4128c104a1e41883d04a1e41098104a1e40c9f701e14412825062084108250320840d87904a0dc100a10420940d80f0361e41209f0420c40e8270361e41809d0320640d87904215c0c85103214294 = true := by decide +kernel
theorem c48 : R 48 8 0x80d00e034238a61a201c0e80d08e01c0680719e0340380d00e0340882b05e0341580d0560ac1582b0560340780d0f60340780d05e0341482901a0306680d01a034060cb01a0306380d01a19c768ad1821986786709619c1e86f16208c115d90120240481101206c0481d0120340480501208402809012044048390120241c805056014048050120141380d0f60140780903a014060cd00a0440880501e0240280d00a034028050523b4cc8c105212c1484b07a46c1484b03a08ad68090120240d8090360240e80901a0240280900a024108090360241c809012014158050120140480504e0341780501e0240e80501a0140480503a03c0280d00a034028050523b4cc8c105208c1482307a104148b103a08ab58030060340380703200c0880703200c0380300e00c0382b00e06c0182900e00c1480700601c0180703a0343d80701832c0380d00e0340380f00e0640381901e01c0780700e01c3294f30a3042584b0c83243283d0ca1bc0c822b2e00c0180d00e01c0c80302201c0c80300e00c0380301e01c1580701e00c148070060a40380300e00c0382701a0bc0380c18e01c0680701a01c0780703201c0780700e0640780700e1941998518212c258640ce1941e865162064115ad00200400813026004008010020140080100200409801026048628010020040080b0020040080100202c0481d002054000c3002054008130160940481100200402801016014128ed02a37c0a85b028304198f702a3740e822b020040081f0020040081303e0040080700200400801002054008150020540f8e1002004058010020005f80102a0043d80100202c0680102a0040380103e0040a80103e01c0780703202c0383129e1146f08b0c61147b8450661146e819045764008010021ec00813002004000bf0020040080d0020040980105e004008010020040080b0020040a8010f6034179091c20040a80102a0540080017602c0685f0020005b80d16e0040580d0663b4568df1582f4568fb15a41c198dd09a08aec = true := by decide +kernel
theorem c56 : R 56 8 0x2024048090120240481300e0240280900a06c048170120240481b01201c04805012094028110120940480903a0140680501201408809062014030e100a0440a80901205c0980500e01c078090420140d81b04e12c130b905029c1385a0da1041383b03a08b2380b0060240281100a0240380300a05c01809012024018061960185b80c14a0186f8061220186e806050a540280500a014038050060140980300a00c0780502e0140280700600c078050060140180f00a05c0180d0060140e80300a00c0880503a00c030dd00601c0381b00a06c0180f02a00c0182502a00c0780f0303240c833068288478630321040c8e303208b188090120240e80901206c0481b01a0240280900a0240480901206c0483903836c0282b00a0240280900a0340280900a03c0483100a09c060d900a03c0481d0120c40e80501a0140680500a0a4769991820a4258290941a48d829162074115d900600c0680700e0640180703200c0880700601c0180705601c0182900e03c0182903259c0380300e00c1480701835c0382701a1ec0380d00e0340380f00e01c0780703201c0780703201c0c81900e01c3294f30a0f41194d0ca0f43283d0ca2c40c822c6201c0382b01a01c0686901201c0880d00e01c060d700e0340380500603c0480700a01c0180901a0340680500e01c0281100e01c2380500a01c0380700e01c038061a601c0380d0660a85080c1aa0341180c0ca0345955501602c1080b01602c108310160c40581700e02c0480b01602c058250160940582101601c0580901602c1280b06202c0580901a0240580903601c2380902202c1080900e0240580900e0741181d0660e04f81d04607411063082074595c300a0140780500a01c0280301e0640181900a05c0180500a0140380300603c0281700603c0280300a00c068030220140e80300a0740180500606c038470060186980300e00c0880301e00c088030320f40c833068274118230300ec0c0410320eb02 = true := by decide +kernel
theorem c64 : R 64 8 0x101602c0580b01602c0180b01202c0580b016094058030160240580b01602403809016024018090160240181a1b60686281c1da0684d078086068093b300602c0180901600c0480b00e02c01809006024018061b20186180c16a018758061320183b8060209fc048090120240480902606c0380900a0240281b04e024048090360240380900a024028110120940480900a0340280900a0440a82d0120940280700a0240281104a0140380701e024108050220140d8270960986082816609c2d07508209c1d81d04586c0280500a0141380700a00c0281301e00c0280301e0640280500e00c0180f00a00c0280301e0140b80301a00c0281d0060140181103e0b4028110060187480300e01c0d80503600c0a8030060441280302200c0781907a0641983416025c31819082060078190459cc0380b0120140880501201c0180901200c018061ae0185f80c15e0187280612a0187480601894c04809012024088030120140880900a02404809022014028050120140480300e0140481700a0240180500a00c0880500a044070d101c2b42f0e70a424c0707101c02a10803006034038070060187280300e00c0385d00605c0380300e14c018070060bc0380300e09c0182f0a640c0380d00e0340680d01a0440188100e07c0f80700e0187180703607c038061be01c1081f00e0440389e1a833c4a0bd1982ac4a86312a100198af09a08b3980b0060240281100a0240280700602c0b8050160240480300c334030bb0182a4030e300c3840306f00c0c155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (appendSafe (cs c56) (cs c64)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 8 0x83706c1941b06306e15c1b85106e3ac3885712215c1b87906e240308560be274648560ba4743a8790a20cc769bb1bc1042d8331ee0cc6e927044e741b8360b60d82c8370ae0dc2882d0e21c43a8910ae0dc2882d12015c2b05513a1242b0530fe35c288500a2304938de07e328128be01a2ac8882273a06c0d83903a0702781b06c1340d8270360982581b07e0e40e81d0fe06c4e84d0c209c0d8270fe06c4881d2260e4648290d60a41c82909206c488270ea130248270ae0702382608a2544681d0ea09c1682608608c259b80826d81f02308208c1d60506e0dc898ea07a0dc2b8360760dc898eb0ea1c42b83723a2747c8b91f244c6289d0ac0e43f87f0f00dc1184b24e16c888cb0c63d42d8f3046089ce80f01e0a41303501e0601980f06e0640781806203c1f82901e1343681911a03c3881901e0644680f0e20d4358191f20a4648350520d42480f18e0643a84c05e060168950fe09c518190ae0601581905a0601402707a6d41999004808c3100b15d8141b8372263a8108370ae0d80f8372263ac3a8910ae0dc8e8711f22e47c91318a2742b01d0fe1fc3c01b08246c938f72222fc208f50823a00c82273a044088110220740881902203c1681107e03c1681107e0440881d0360640880f05a0441f80f05a0441f81b07203c1480f0920443e80f0920443e82602e03c1681c02a098098110e603c168180220600781b0f2144378510662d0068230b402c2060507e0fc3e8720120f80383f05a0fc3e8730ea2444c87105a0fc628b90925242487d144010018720021e4598b124e374888ab0763cc578e9046089ce = true := by decide +kernel
theorem c8 : R 8 7 0x202c0580b01602c0b82100e02c0480b01602c0582101602c1280b04a01c0580901602c0580b04a02c1882011e02406809016024038090160240d80611a0240880b0420240381c0f2070328380b60702781c1140d01081c0116040280500a0141380700a0140b80f0060140280500e00c0180f00a00c0780502e00c0280301a00c0281d0060440281d01e2ec018050060184380303601c2380300e00c088030060440180f0301dc0c0630681602603d0300cc0c08903001aec8030060340380708e00c0b8070060184380300e00c0380300e154400850060840385500601c0186700e00c0381701a22c0380d00e0340680d00e0440384700e0740e80700c204038060f81d03784c0c21a82b84c1061302484c05c058025d901602c0580b0160840581701602c0b8070160240580b01602c0b80b04a02c1080b00e02c0480b02a02c0b80b06202c058310120340480b01206c038470120184080902e05c048070381b40e05f0701540e07f0381181601d038052d680500a0140280700a00c0780502e00c028170060140280500e00c0180f00a05c0180f00a00c0280301a00c1280503a00c0281d0060140182100e11c018060fa00c0380301e0440c0690301741a0520880e40c07b0300ac0c010b2e0441681105a044738110920703c81105a0603b81105a03c2881105a0440881d0360640880f02203c1681107e06c1c80f05203c0880f0920443e8260ea03c0e80f05a0703980f03203c168180e203c1680f05a144198b40a208c11027082144596051ce124709672065f42882d0a20b4c987116a2445a8e716a39c5d06f0a01b42806b0a01a4280670a2144de8ed3763042584b07a46c378b1046089ce = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x107e0fc3e87203a0f80d83f05a0fc3e8730ea2444c87105a0fc628b90925242487d144064160170580500901124c03c8800c01402003004004001ce = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d7
def R := chunk book p10u2d7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0x22180b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 8 0x22180b88602c0000b0011100b4008010001080080b01602021 = true := by decide +kernel
theorem c8 : R 8 7 0x24600b00101202c058010101bc0080900810c0580b0101080088805a2180b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 8 0x80901202402809012020000b10020040480b0100040280901031c048090160140580900026c0180500a00c04803006014058050083cc0280500a02401805002014020c701602c0b80b01602c0b805002024000f301202c0580b0141bc048090160140080900202058 = true := by decide +kernel
theorem c8 : R 8 8 0x80101200c04059002024008080b20240480900a0040580300a020638010020040080b00a0104d00100a014028050120140180500a0106e80500a0140280500a0140280418e0140280500a0140480500a01063 = true := by decide +kernel
theorem c16 : R 16 8 0x80100e00400811002004008010020040580023e004008110020040080100202c050dd002004008010120200009b01200c048090060240280b01602c00808212014028090060140208501602c0580b00a0240009b012024048050120240409b01200816 = true := by decide +kernel
theorem c24 : R 24 8 0x40280a0041080190e05a2200b801002004028010160040080a18e0080b8010020040080500202c0080101600079 = true := by decide +kernel
theorem c32 : R 32 8 0x10020040080100202c0409b002004008010020240209b01202c018170120140409b0160281680b0140b00080402e0100b = true := by decide +kernel
theorem c40 : R 40 8 0x809006024028050120204d8050080282100b11001cb28a908c2100480a058024020060860040080100200400801002010020dd0020040080000a02c0009b00200400801002004000050120106e = true := by decide +kernel
theorem c48 : R 48 8 0x801000024020120dc0480390e0860280802c01c05c058040580300b80b01602c0580a01202c050b001202016 = true := by decide +kernel
theorem c56 : R 56 8 0x80901202c0401500a014048090103740480901201404809010050580111100b00701601a220168010020040080100821400801002004020050020005898e01622021 = true := by decide +kernel
theorem c64 : R 64 8 0x100a014028010120140080900031c0180100200404805012004058010160008480b01602c01809008214028090120040280500826c0080300600c0106f00a01400805012024028081620040080100a0240080100a00063801002004008090100504d = true := by decide +kernel
theorem c72 : R 72 8 0x40080100200400809002004058010043cc0080100a0040480100200058801002004028090020104d80300202c0481701202c018050020240080823e004048130120040481300202c0580100a0208f80500e02404809002014020b10120140580101600405809016014040f300201c0180300600842 = true := by decide +kernel
theorem c80 : R 80 8 0x200c0080100600c018030060006380b00a00c018030060080b0b101202402809016014008090020206e80901202c0401500a014048090103740280300a01404803006004028041ba004008010020240080101200c010dd1865901680100600c00803002024008010160040180319c048a5 = true := by decide +kernel
theorem c88 : R 88 8 0x801002004008030020040080218e004038010020040080300200863801002004008050020040080218e0240480901201404801006024058010120208f809002024048050f60240080101202c048030104d4028050120240287b0120040280500a010848050120140480b0120143d80500a0140201823e004038010020040080300202863 = true := by decide +kernel
theorem c96 : R 96 8 0x1d4600b40580b01602c0280b01426c0580b01602c0506e0340580d0160366381600100200400801002004008010020086e = true := by decide +kernel
theorem c104 : R 104 8 0x98f31c0b40400205a0000b9410020200e0590120240580a0381bc048050020202c = true := by decide +kernel
theorem c112 : R 112 8 0x40480501010c8701700005c0580b01602c0280b016028588090120282190f21c0b40480b0160140506f3d63b816 = true := by decide +kernel
theorem c120 : R 120 8 0x4048040580000091802e4600b80100201c008010020040080500200405109002004008050020040580101031c008090120240280100a02058 = true := by decide +kernel
theorem c128 : R 128 7 0x202c0580b006024020850120240180b0020204280b01602c0580a0de02400801002000378010020040080100202c008090143740480900a01402801012024050c70020040080100200842 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 8 0x80500a0140480300a02c0280b00a01410805008000a58090120240180900a0840580302e0240280823e02c0280701200c0d8050060140380700e0240b807006018bb80b01601c0580b01e02c0580901201c0480901601c0516100a024058090120240580b0120140480901202c0480900a024041a301600c04805022014048070160140480900a0140114b01600c048050220140480500e02c0180b02e01404805016014021a30120240281100a01c0080500600c028050060089a = true := by decide +kernel
theorem c8 : R 8 8 0x20240502d01602c0580b04a0240580b01602c0580901602c0580b022024058090220240080b02e0291e80b0160240580b04a02c0480b01202c0580b0144d40580b01601c0580b01e02c0580b01201c0480b01602c0380b016028dc80b01602c0080900a0440280900e0140580900a014018022ee0240480b01205c0480901200c048050160240b8050120240481101600c0480b0120040423d00a024028050120140280b00a00c0280500a00c0080500a010c68090120240481100602402811012014048090120440280500a03c0480501200c0380501205c0280908600c0180500604181 = true := by decide +kernel
theorem c16 : R 16 8 0x80b0060240280900e02c0180501202402109002024008090120040180b0160040b80b0020240580502e02c0180400202c0082501602c05253012024038090120240380b00a024028090060140880501602c058003720240480901200c04805022024028090120240180500a0240b8050120140380504a024028090060240280255602c0180900e0440280501201c05809012014011350160240480701202c0309b0120240580b0120240480b01600c0480504a02c0280501202c0480900e00c0480842202c048170120240480300a02c048090220140480b012028bb = true := by decide +kernel
theorem c24 : R 24 8 0x200c0080b00600c0080300201c0280100600c0480b012008bb809006004028010060140080502a02c0480100602c05161012024048090060240280902e0140480901200c028050120140480500e0140480501201401803012014022ab012004008090160040480300202c0580100a04c0580b0120040180101602c051fb01602c0080300a0040580300a004098090160240214b012004038090120240780101202c008070020240480b00e02404809016028f280501202c0480901202c0080900a0240480b012024028090106340580301600c0180301601c0480a0060140380301200c04809012008dc = true := by decide +kernel
theorem c32 : R 32 8 0x10120240180900a0840480b00605c0480536202c028050105dc0080500e0240181b00a00c7880500e0040980300200c05803006018dc80300200c058030060040180b00201c0480500200c0480300200c0480239e00c008030120040180900201c0080300200c0280b00a008bb80100200404805022014048070020140080300a014011610120240480902200c04805012014088090120240880500a0140480501200c038050120140481700a00c08803006014028106320040180900a0440280501201c01801026014008050160140280234600c0580300602c018090160140280501202401805006008bb = true := by decide +kernel
theorem c40 : R 40 8 0x80b01602c0580b01602c0180300a0240b80023e00405801002004058090020040080b01201c0180a29600c01809006024018030120140280500e01c0180700e0140180300601401803004844008010020240281100a01404807006004098050020140080500a008dc80901200404813012024048030120140580904a0140580902e024048110020040580b016021298050120140280900a014028030220140280500a0140180700e00c0280500879404809012024088030120140480502202404809022014028050120140480700e0140400500a0240b803006014028105da0140080501600c0480328a02c0280b006094048030163c400809016020e7 = true := by decide +kernel
theorem c48 : R 48 8 0x80300202c0180b00600c008030160040380900a00401809006004018090047940180100602400803012004038010060040180501601401177006004048050220040180100e014058002120040180900a0140380300204c028010160140213500e00c048010120140080300e0140080502a02c0480101200c0180a37202404807012024048070120140180502202c0280b00602c0080834600c048090060240280300a0140480700e00c0480901200c0118d00200c048070220140180501201c018010260140080b00a008c6 = true := by decide +kernel
theorem c56 : R 56 8 0x80500601c6780700a00c01807006014018050060240180300a02c0280439e0040080100a0240181b00a00c0280700204c0180100600c038063460240481b0120240180900a0240281b012024048110060140280900a0241280500e014048050120140181b00602402805034c640480100e01c0280900a004780c700e01c008070120140880100e0240080700c0240380700e0040380501601c0280500c89c018010060240281100200c0480100e008038030020040180501600c028050047ec0380300c0240180300e0140300700a01c0380301600c0380300c68c0180b0060240281101600c0480b00e02c0280901200c02805006008dc = true := by decide +kernel
theorem c64 : R 64 8 0x40080100a0140480401e00c0280500a0100680500a0840217700a0240280500a014048090060140480300a00c0280100a0141080500a010001fb01202404809006014028090080340480901200c2e80500a0240280908e0140394700a0240280900600c0181104a0140200a63202404801012024048090220040480b002024008030020240580b00200c048083f600c0280500200c048070060140580300a51401805042010bb80901200404813012024048030120140580902e0240481100202c0180904a020fd8090060240180501202c018170120140410901605c0580b01602c0581700a02c0480b01602c028170160240581701602cd8809012024058050060240580900a05976 = true := by decide +kernel
theorem c72 : R 72 8 0x4048090120240180900a0240281101202408809006014028090220140481700601c0280900a0240280302200c0480500a0418c80500a0240280302a02402804026014048050060140280500a00c04805006014028050088f40280102a0240280900a0140280500a00c048050060140280500868c048090060440480501201408809012024a380500a0140480501201c038050120440280902e0140181100600c02805020c0c0180900a00c0180500a0080880300a01c0280300601401803012008dc80901202404811006024028090120240880500a0140480501200c038050120140481700a00c08803006014028105ae0240480901251c0180900a0240281101200c028050120140480700e0140481100a024d88050060440180300a014082ed01202404809022024048090120240880300e0140580902e0240480b00e020028090121091e = true := by decide +kernel
theorem c80 : R 80 8 0x80300200c048050220040180900201c0080300a02c0180500a008d180300202c0180900a04400803012004038010060140580300a014011b900e00c00803012014088010060240080700200c0280b0060140280237201c01801006024008030120040380100600401805016004058050046e40180301601c0080d002014018050260040480101452c0480901200c048050420240580302e0240200f0120140417701600c0580900a0440280900e02c02809012014028022c2024048010020240980901200c048050120140580902e024048110060040580901202113 = true := by decide +kernel
theorem c88 : R 88 8 0x200c0380300200c0980900601c0f80900a04400803006024008070040540180102600c0080300a02c0080300a014012ed0060040180301201408801006024008070060040180501600c0280500473c018010060240281100200c0480100e004018050160040180500a008dc801002004018030120140880501201c0080500200c028050046340180500600c0201300a00c0280300e01c0180300600c01803006008dc80500a01c0180300a00c0280300a00c0280319e014018050060140180700e01c0380500600c01803006009558070060040180900200c0080700200c0280b0004d40180100600c0201100200c0480100e0140080300a02c01805006008dc = true := by decide +kernel
theorem c96 : R 96 8 0x10120240481b01201c04805012014088090120240301700a0240280902e0140300900a0240d8050220940280700e02402805020cb80b80500a0282c8090120240480301201404805022024048090060140280900a0240b80500c01c0280900a0440a80500600c0480500a0418180b01602c0580b0160140480901602c0580b0160240481701202c0580b00a0841280901602405809016014022c1012004030430060140180500600c0280300a00c0380700a00c0180300600c0180300473c0180300201c0080d0060040180502e0040480100202c0017700a00c078030060340380d006014038030060089a = true := by decide +kernel
theorem c104 : R 104 8 0x40280100e0280b80810a0140280100a04c0280900a0280f8010120140d8050060001080100a02c008043f40840280300e004008030060086380500a0040281300a0240280100a04c0280a03a00404805022014018010060040280b0160040226900e01c008070160180f80100e02c0080700c0240380900c06c0380100e00c0480700201c048064d20000f80500601c0201c13600c0080301600c0180100602c0080700401c0480003201400803006024018010060240123d0120100d80500a0140080403200c008050120140380300a010c6 = true := by decide +kernel
theorem c112 : R 112 8 0x20240480901202c0180501202c0482500a024058070060240418d01202405809012024058030120141280b00a0140480b01201c031a3012004028080b201c0080300e0240080500e0140080700e0040980700602c0380300c6e40480700201c0280300200c048010120540380500a0240080700201c0280b00c7ec0080101204c0480900602c048090220140080b012020b080402e0200b = true := by decide +kernel
theorem c120 : R 120 8 0x80b01602c0580b0160140580901602c0580b02e05c028170160240580b0160240480901601401809016024028165ae01c0080300e0240080700a0040380100e0040380301601c0318d0060040180b00600c008030160040380900a004018090060040180900473c0380301601c0080700201c0380b00e00c03807016004041770020240180100e0240309b00600400809006020428010120240380900c21400805012024028090120240480900a0040580300a020b0 = true := by decide +kernel
theorem c128 : R 128 8 0x2024028030060140280500a01c0102700a00c0180900458404809026024048030120140480901200c028050120140481700a01c0280900a0240280300602402805020aac0480100c10c018010060240106f002004048070220140280900e0040080300a0089a80b01602c0580b0160940580b0060240580b0140940580b00a020d180901200c0480502e0240580900808c0280823e02c0580b01602c0580a04a02c0180b00a0081180b00a000bb = true := by decide +kernel
theorem c136 : R 136 8 0x202c0080101602c23801016004058030020040180b01602c058010006e40580100202c0080b00202c2180b0060040580102a02c0580b01602c018040147ec0380005a0040480100e0240080613600c0080302a00c018080520140580100e0081380900200c00803016004011e50060040181301200c0480100600c0180900201c0102700200c00803016004011fb01201c048090100a40480701200c0380900a00c0580b016004041a30120240380901201c028090120140180502202c05803006020c6 = true := by decide +kernel
theorem c144 : R 144 8 0x40180700200c0180301601c04807006024018010160040480231a00400801012014048070060040280100a0140113500600c0080301600c0402900200c0580204a00c0080701201400803006024018010060240125300600c028050020240102300e00c0180300a02c018030085dc048090020240980900a02c04801012024048010120240880b00200c0080901602c008090060213480b01602c0580b01602c0580b0060140100f01601404817002028151b901201400809002024018010160248580b00202c0580100601453801016004001fb012014008090120040402b00602c0580b00202c0580300803405803002000f2 = true := by decide +kernel
theorem c152 : R 152 8 0x20240480b01205c00809012024058010060140480b0120940280901601c018090108440380100601c0280100a01c0280100e01c0081500e00c0580700600c031cf0120240580904a0040480901202c0080300a0140480b00e00c0480837200c008030060040180900201c02801006004018050160140118d00602c0480300602c018090160140280b00601404809006014011a300e0140380b00600c0080300201c018cf00a0040180300200c0580101073c0280500e00c01805006014018050060340180501e00c0280300a0740180700601c0380500600c0281702600c012d700601c0080300600c0580701201c0180900600405801012008c6 = true := by decide +kernel
theorem c160 : R 160 8 0x8010020040080f002004008010260040580100200400161006004048040b200400801002004008010020040080100200400801016010bb80300200c058030060040180b0060040380900a0040180301200c00803012008fd80300200c048050220040180900201c0180102600c0080300a02c0180500a008fd8030060040180b00600c008030160040380900a0040180301200c00803012008fd80300200c0180900a044008030120040380300200c0280b0060140280239e00c008030120040180900201c0080300200c0280b00a008bb = true := by decide +kernel
theorem c168 : R 168 8 0x20040080100200407801002004008010260040084300200405801002018e7801002004008010020040080100204c05801002028a5801002004008010020040080102602c008010144d40080100200400801002004008010020040080b0060240b80101468c0080d0020040080100202c0080b00202884801002004008010020040081300202c0080100202c00161002004008010020040080b002004050f30060240580100200042 = true := by decide +kernel
theorem c176 : R 176 8 0x10020040080101e004008010020040580100047c008010020040680100203c008010020040080b0020040080831a0040080100204c00801002004008010020040580100200400801016024001e500200400801002004078010020040080b00a00400805002004001a3002004078010020040780100200401805002004008010220040080b00a044008010020040780b00a00c01803004b5c0080100205400801002004008010003cc008010020040080f0020040080100202c04801002004001770160040080101602c008010160286e = true := by decide +kernel
theorem c184 : R 184 8 0x4058010020040580b01602c008010143cc00801002004008010020040080100200405809002028b080101a00400801002004008010160040580423e00400801002004008010020040580101442400801002004008010020040980100202c0011f0020040080100200400801086004008010020289a801002004008010020040080108600400801002004008011260040280b01479400801002004008010020040580100200407801016028b0 = true := by decide +kernel
theorem c192 : R 192 8 0x20040080100203c0080100200400801026004008010160040018d0020040080100200400801002004008010060040080700a0040080100202c018004220040680100203c008010020040081300200405801002000178083460040080100204c00801002004008010020040081301600400801002054008010160240023d00200400801002004078010020040080b00a0040080100a004008003720040080f0020040080f0020040080300a004008010020440080005a02c02811002004038050020040780b00600c012ed0020040081500200400801002004008010020009a80100200400801002004688010020040980100200405801016000d1 = true := by decide +kernel
theorem c200 : R 200 8 0x4008010020040080101e00400801016004008010020040a80100202c0480100200108801002004008130020040080100200401801002004058090020040980039e0340080100202c0580100202c0480101442400801002004008010020040080100202c0480100052c00801002004078010020040081300201c0411f00200400801002004008130020040080b0020009a801002004068010020040080100210c008010020040080005e02c0080a39e00400801002004008050020040080101e00405801002028bb = true := by decide +kernel
theorem c208 : R 208 8 0x10020040080700200405805002004028010020040414b00203c0080101e00400801006014008010020042380100203c058050220040080100203c058050020040780b00600c013030020040080100200400801006004008010020040080b0060140d8003720040080f002004008010060640280100200400031002004058050220040080100203c058050020040780b00603c018026060040880100200423801002004008050120040080100204405809002004008010160240b8010020440580900a0116b8010020040080f002004008010020040880300a004008010160240080005a004002110120240480902200c0480502202402809006044048050120140480300e0140481700a0240180500a00c0880500a04176801006004008010020040080100200079 = true := by decide +kernel
theorem c216 : R 216 8 0x4008010020040080f0020040080100204c0080100202c04801002004001cf0020040080d0020040080100200400801026004008010160240080100073c008010020340080101e00400801002004058090020040017700601c0c80700600c0680501a0340680d01847c008010020340080100200400801002004098010020040580301205c0080100a004042270020040080d002004078010020040080101602400801002020c680100200400803002004008010020040080b0020040080102a00405809002004042110020040080100e004008010020040080f0020040080b00a01408801002014008010020011e = true := by decide +kernel
theorem c224 : R 224 8 0x40680301600c0480502202c0180900602c0180900a0240480300468c00801002034008010020040080100204c0080701052c0480b01a0240480901e02c0480b00a02c048090120240480901468c00801006004008150020040080100200400801002000b08010020040680100203c008010020040081300200405801002000171b90160340480901e024058050120240480a2120040080100200400801002004008010160240080029600400801002004078010020040080101602400801002000bb = true := by decide +kernel
theorem c232 : R 232 8 0x8010020040280a0de0040080f0020040080f0020040080300a0040080100204400801016014088010020040080f0160140080101e02c01803004c640080100200409801002004008010020040011f0020040081500200400801002004008002120040080100204c008010020340080101e0040080100200400813002004008130020040080b0060240b801002004002ed00200400801002004078010020040080101602400801002014001a30020040080101a0040080f0020040080100202c04801002004008083720040680100203c0080100202c008010020208f = true := by decide +kernel
theorem c240 : R 240 8 0x80b01602c0580b0160141280b01202c0580b0144d40380501010c0080100204c0080100200400801002004008010020040080101600c048170007ec028050080cc0380701e01c0380700601c0380700a018b0801002004008010020040080b0160040080101600405161002004008050020040080101600400035002004078010160040080b01473c00033002004078010020040080100202c00801010528198030160202c = true := by decide +kernel
theorem c248 : R 248 8 0x200400801002004078010020040080101602400801002000bb8010020040080d002004078010020040080101602400801002000d18010020040680100203c008010020040080b01200400801002020d180100200409801002004018010020040080006a004008010020040a80100202c0480902e00400801014a540580b01602c1280b01602c0580b0120240580901602c0b8090160240880900202c0980a47a004008030020040080100200400801126004008011a20040580b01202c091e50020040080100233c008010020040280b00200400801126004051a30020040280100204c00801002004008010020009a = true := by decide +kernel
theorem c256 : R 256 8 0x20040380500200c0780300a0140380102601c0080301601c018023460140180b0100d8378010020040080101e0040080100200409801002004058090020040080039e004008010020040080f0020040080100202c0480100200402800346004008010020340080101e0040080100200405809002004008010106e40580b00202c0080b00202c0080b01202c0080b00052c0280b00a0240580501200c0580b00a02402805012010b080101a004008010020040580100202079 = true := by decide +kernel
theorem c264 : R 264 8 0x10020040080100203c008010020040080b0060240b8010020040280101073c0080102600400801016004008010220040080b01452c058010020040580b0160940580101602c048010023c40580b01468c0080700a0040180f0060147880500e0040980300200c0580300e008dc80500e00821809002024008060de004008130020040080b0120040080100202c0413500200016 = true := by decide +kernel
theorem c272 : R 272 8 0x10020240181100600c0280100200c098090120040080500200c0081300a0040580301200c018024d2014008060860240380d00a00c0780300a0140380500e01c0380700c5840280301e00c0280d01a0340380700a0240680d01852c0080d00a0040180f0060140280700204c0180b00e01c0380231a0040080f0020040080f0020040080300a0040080100204400801016014088010020040080f0160140080101e02c01803004c640080100e014038010023c05880701201c0380500603c0480700a0140380700e0240b80500a01c0380700e018fd = true := by decide +kernel
theorem c280 : R 280 8 0x2004008010020040080b002004008010020440080101600400800346004008050120103780700201c0180100201c0280500201c0380102601c0180b00e00c031b9002004018010020040880b0120040080102200405809002020c680100a028218090120240180900a024028090120240580b0104d40180301200c08803012024048040760140180300a00c01803012094011ce07600c00805002004048010000e06e = true := by decide +kernel
theorem c288 : R 288 8 0x80500201821801002000218050140f84d042082014038020dc104028030140f03703f21c0f01c84f09e8a81b8da18e01c008070060040080700a0040380100e02c0080700c584048090020040380a10a0040480100e02037 = true := by decide +kernel
theorem c296 : R 296 8 0x40480901600405809016024058090160240b80900a0140480831a0040080100200400801002004008010160240080029600c0480a08600c0480a0860240480100201c0180a136024008070060282208501200c018070120240404300a00c0181100600c02803016008c68090120240180500609c038050041040180302200c01805006020d1 = true := by decide +kernel
theorem c304 : R 304 8 0x80100200400801002024008010260040580823e014048070220140194701202400803006014048050085840580b01602c0580b016028248090060240511f01602c0580b01605c0580b0160040580b01602c0581701602401803016028f280b01602c0580b01602c0580b016028238090060240516101602c0580b01605c0580b0160040580b01601401803016028c68050120240381100a0240480300a00c0180900a010a580b01602c0580b01602c0080b01602c02803006028a5 = true := by decide +kernel
theorem c312 : R 312 8 0x8090160240004f012004058010060240580501202c04049012020d18050120140004d012004018050120140210901602c0580b01602c0582501602c0580b01602c0b809006024051a301602c0580b02e02c058050120240580b01602c0580502e02c0480b01602c0480904a0240580900412c0480b00a01176801002000278010020040080009a0040580904a0040080b0106340080100200400801002004028090020040080100200405801002004008010020040980b0060440580452a01404807022014048050060140280900a0140204a296024048090120440180900a024028110120240494700a0140280900a0240180700a024048170260140181100a00c0880500a04197 = true := by decide +kernel
theorem c320 : R 320 8 0x100200400801002004008010020040005500a00c008020a05dc0080100204c0080100200c008010020040211f00a004008010120240180300431c028870060282c80900602c028080de0140380500a0240180300600c0280500842400801002004008010001440080b0120940080102600400053016024008003ca01404807022014000510020240080300a0140280900a010bb = true := by decide +kernel
theorem c328 : R 328 8 0x80500e0140280900817c018050060140280423e2182e8031de02c0280700a0147780b02e3bc438020ae00c0180309c168e705900415c048030060084d8870140b40580b01602c0580b01602c0b8870103cc0080100200400801002004008430020040080100200400055002020298010007ec008050260140280102a00c018090020240080101200c021770020140980500a0240080502a01404807006024008090020140180700a0140880500a0111e = true := by decide +kernel
theorem c336 : R 336 8 0x1940102d00600c0480300a0204280b01602c0580b01602c0580b01602c050620c202c048090120282c80a39e024058080c602404809016024128080ae02404809012020bb06100415c028040de3bc0502d006014028040ba0284280501602c0180510e00c6780b00600879 = true := by decide +kernel
theorem c344 : R 344 8 0x202c0580b01602c058030160240580b01602c1282500602c0480b01602c0406b01202c0480301202c0480255600c0280b0060140406501600c028041e6028338030120240208501602c0580301602c0580b01602c0180900a02c028020be028c680b01602c0580b01602c1280a0d202c0410901602c0582501602c0480b01602c0506701602c0580b0141740580a37019c0580500621c43085006024048020ba02042 = true := by decide +kernel
theorem c352 : R 352 8 0x20240080b002004048010260240380101202c0080b0160240480834602c0480b0160240480901602405809016024058050045840080102600400813002004008130020040580100202c0080a31a02c058010160040580b00210c0580b0163c40580b0120040580a3460040281300a0140480100a05402809012024008130020240480100601c0280500a0440280500a0113f8010020040980100200400803002004008010020140516101600c0280900e014008d101200c058f100a02c0180901200c0280437202c0580b01602c0580b0160283280b01602c04803012028bb = true := by decide +kernel
theorem c360 : R 360 8 0x10020040080100201409801002004008d100e0040114b00200c0180100630c008000ba010380f300601400801006024048030060086e80500200400801012024780b00e243cb28db1b41b4278da0b636cd98db0d213c6d14b00a004008000de02404059008318378010020082b8030041b058801012024048090160040480b0120940480b01205c04803012020d1 = true := by decide +kernel
theorem c368 : R 368 8 0x10020140280900e044028010020140180300a0240280500817c021a300a004028050120040281500a01404807012014088010120040280300e01402805022014028044d2014008050260140280900a014048090120040280300e01402805022014028043f600400801002004008010020003a80500600401135002004008010020040080100200400801006004008000aa00c0180237200400801002004008000ea00401805002004688010020040080b00a004008071a2004008000e600c018032460016b8010060040080100600400801002010798050020140480100202400807006024008130020140280b00201c0280500a010fd = true := by decide +kernel
theorem c376 : R 376 8 0x40480b0160240480b016024058090160140111f00a004008010020240480900419401076212004038010020040480301200c018041e6014028090120046180500a014028050220108f80100a0140280102a00c048010260040480100a0040480300a014021b9012004048090160040080900204c048970020040406f0120240580901202c0406301201c048084d20140080500a0140480500200419803012004098010081bc028050120183080500a0140880500a0113f8050020140180900a0104d = true := by decide +kernel
theorem c384 : R 384 8 0x20040080100200400801002004008080a6004008010020003980034600400801002004008130020040080100a00400809002000bb8010020040980100200400803002004008010084d402801002004048080d20083c0c7002404048020ce01c0409b0120240480b00230c048090120240480821200400801002004008010020040980100202c0080101600400808346024048090160040480b0120940480b01205c04803012020bb = true := by decide +kernel
theorem c392 : R 392 8 0x200400801026004058010020040080103e0040080b002020bb80300200400801012024028020d60083d10901202c0080101202c0080900602405809042024018090105dc008090160240081300202c008090160240580902e0240180901068c00801002004098010020040080501200400813002004008010160240080102a004008430120940d8010020102780100a0118c80100200400801002004008050260040080500e00400802098634008010020040980100200400801002054008010020040080102600400805002004008050020040027f002004008010020040080119e004008010020003a8010020043d801012010f2 = true := by decide +kernel
theorem c400 : R 400 8 0x4048090060240282101202c018170120103e80900a020b080100a01c048030360140180500e0040180100600c0380700c634008050060240281100a0140480700e00c0081300a0040280100a014018023ca0040180b00600c0180b00e0240380301200c01801016004018023460040180900a02c0380301202401801012004018022960040580301601c018090160140080b002024021350120240281100a01c0580300602402804212024058010020240580101200c0480b0120940480b01205c04803012020e7 = true := by decide +kernel
theorem c408 : R 408 8 0x80901202c048170120240480b0060140480b0120940280901601c03809012020fd80101204c0480901200c0580901204402801016024048082ee0200b8010120140880501201c0080500200c02805006008a58090120040481301202404803012014048050160240b80901204401801016024048090108f40280900a0140480500a0140280500a00c0480500e0140280500a010dc809012024048110060240280900a044048090120440280500a0240280900601c0280900a0240b8050060440180300a0440831900a014028090081f401805006014028040fe0140282100a010c6 = true := by decide +kernel
theorem c416 : R 416 8 0x100200c0480501201c01803002014008050060089a80900200c0280300201c008050160240180b002000a5801012004048090020204080301602c0580100a02c058090060103f80b0060040021101202403809012024038050120240280300a0440580b00e024048083720240480901200c04805012014088090120240180500a0240280902e014038050360240280900a00c0180900a044082ed00200c048070220140280900e0040080300a00c0114b01602c0580b01602c0580b0060140107d01601404817002028401a30020240480701201842 = true := by decide +kernel
theorem c424 : R 424 8 0x803006004018090020240180218e0140180410a00c0380100600c018090060088f80700602c0380b00200402803006014008030120040180b002020d18010020040080300201400801002000418050060040116100602c0180100a0040280300600c048010120089a80500600c0180b00a0140180300600c01109006014058010020140280300e0140080101200404801012008c680100602c0180300602c0380900e00c0480300600405801006008d1 = true := by decide +kernel
theorem c432 : R 432 8 0x2004008010020040a80100200401087002004008010020040080b042004008010020040a80b00e00c128010160096b8090120040580500a0240580b00a4c40205500a24c0108300a24c0207e39e0140480500a0240280300a0240280500a0140213500201c05801002004028070020040280100e02400809002024031a30060040180900a04400803012004038010060140580300a014011a300600c018090060140280300a00c0180500a00c0180300a00c01805006008421fb01600c0180502200c0480700600c10803012024048022c200c0180b0060040280b006084048050020040180900200c05801012008e7 = true := by decide +kernel
theorem c440 : R 440 8 0x100405c0180b01600c0180b00602c0380701600c0180301052c0180b01600c0180b00602c0380701600c0180301052c0280300601c0380100200c0180500605c0280226a01c0080300602c018070120140880501201c0080100a02c018050046e40280100a00c05801002004028030020040080500a02c0080900a024028050107ec0080100203400801002004008150020040080100201c0080100201c031cf00a0040281500a014010890120040080502a0140080f012004038030120040980100a0140180700a0140880500a01176 = true := by decide +kernel
theorem c448 : R 448 8 0x1002004008010020540080100200c028010020040081300200405801002004008010160140180300600c072ab00602c008010020140080500200c048010120209a801002004068010020040080101600c0080101600c008062ee004008010101640480901601c0580410a02c0580a11602c0580b01602c0580b01600c0480b0160140318d00a00c05801002004008050160040480900a0140414b01201016 = true := by decide +kernel
theorem c456 : R 456 8 0x4028030060104780500a01c0080300a02c0480300452c0380b0020040280500600c028010120040180211a02c0080900468c02805002004019230020240280500200c0080900a0240080b002000dc80301600c0080500a0040280900600c05801012008a580300a0140280300602c0280500600c018030044d400801002004008010020040080100e0240080101452c0180b0020040280500202404801012008848010020040080100200400843006014008010020040080101600400801002004058050020040580300600955 = true := by decide +kernel
theorem c464 : R 464 8 0x101602c0b80b01602c0b8050020240080927e0201680812e02049807046020021fb00a0040281500a014010950120040080502a0140080f01201c03803012004098010120104980700e0140280502201402805022011a28010020040080102a00400801004244008010020040080100202c10801002004038070020040a80304a00405825004bb40280900a0140480900a00c0180500a0240280500852c0080b006004048070360140080900a0047780b0060240480300a010dc80100e02c008010023c402807002004028010120040380b002024031b900600c018090060140280700a01c0180300a0140280300600c0180300a00c0108e42202c0180300a0440180900a01c0180b04200c04809012008bb = true := by decide +kernel
theorem c472 : R 472 8 0x80101602c0580b00210c05801002004058ef01602c0580b016028d180b0020040080101610c0580b00202c1280101602c0080100202c001b901602c0580b01602c0080b01602c0480901047c008010020040080d002004008010020040080700e0040080100202c038010160290880300202c0481701202c018050020240580b0068b40183300c0bc0108d00608c0109844e01c0080300e0240281100a0140480700200c0081300a0040280b00a00c011e500a004028030160040080100a00c008010020240281100a02c008090120140580b0120140a2530020040080d0020040080100205400801002004008070020040380100e028f2 = true := by decide +kernel
theorem c480 : R 480 8 0x200c0580300a02c0182101201c0480101202c008030045840180b00201402805002004048010160240111f00e00c048010120140180100e01c008050160240180213202c028003720040080100200400801002014048010020040080100210c05801002004028090020040580900a0113f8010020040080100200400801002004038050020040080b0006340180b0020040080500a004028010120040180b012008b080100200406801002004008070020040080b00a0040080b0146340280b0020040480b0120040080b01200405809012108b0 = true := by decide +kernel
theorem c488 : R 488 8 0x100600c058030020140580304200c018090020440280100200c0480100602c0080900489c0180301600c0580501600c108030060240581100a02c0580901202c0180901602c0180900494c0480701202c04801012024058090360040080701202c0080701202c008050160240522700601c0080300a02c0182101201c048090160240580b012008c680b01602c0580b02e02c0580b0160140580b01602c0016100600c058030020140580900a0040480901200c0480b002024011a3002004008010020040080108601404801026004008010020040580100200400801016024008010160240280458200c0180b0060040280b0120140080901200c05801012008bb = true := by decide +kernel
theorem c496 : R 496 8 0x20040180300202c0182100a0040180300248c0180300202c0080234602c0580b01602c1080b01602c058050160240580a29602c0580b01602c0b80b01602c0580b04202c0180b01602c0580b0006e40380b0060040180500200c0180300600c0180826a02c0580b01602c0580b0060140480a1e601c0580300600c0180b00e0240380314e00c048030120240118d01602c0580b0160840580b0160840580301602c0580b016000c680700e01c058070020140580704201c0380701201c088070020040380900201c0580101201929 = true := by decide +kernel
theorem c504 : R 504 8 0x100600c05803016014058030420240280b0160240480b0060240580b006024011fb00e00c0180b0060040280b006084048050020040180900200c05801012008f280700600c058030020140580304202402801006024008030160040480239e00c0180300601401807012004058001e601c058010020140180300a0040180900200c058010105840080100200c0080100a0040080013a01401801016000b08010020040080100200401801002014008010060040080010602c0080300479400801002004008010002740080300a0040080100200400847006014918010020040080b00a1740080013600c0180302a0518c = true := by decide +kernel
theorem c512 : R 512 8 0x100e00c0180301600c0080501600c1080301201400801006024008030160040480242200c0180b0060040180b0060840080900a0040280300600c0180b002024011e50160040080500e01c0380701601c0380900201c058010105dc038090020140280300a0140180900200c0180300852c0380300602c008010060140180500200c0108d01200404801012008dc80300602c0180100a02c0182101201400801006024008030160040480239e00c0580301600c0080501600c1080900a004008030120040180b002024011e500600c05803002014058030420240280100200c0480100602405801012008f2 = true := by decide +kernel
theorem c520 : R 520 8 0x40280500a0240180500a00c9a80312e0184f8031420080380326468c0080300c284038070020040309f00e004038050020040380900201c038d900e0183622700600c0280300a00c0280314e00c0380500a0140180300600c01803006008f280300600c048030060140280300e00c0180500600c0180300600c0280239e01c0580300a0440180900e00c048090060088f80300600c0480300a02c0780500600c0280500601c0280500a00c0180300423c0280300600c010844fe02c0580b00e02c0580f01602c0580b01201c0480b01602c0380b00e028e780300600c058030020140580304200c048050020040180900200c05801012008fd = true := by decide +kernel
theorem c528 : R 528 8 0x201402809006014028033c200c8080614a00cef80214e00cee18d002014030a700e034048030360140180500e0040980700e00c0380700c73c0080100200400815002004008031a20040080100200400801016084008010020040081501601c0080102a00c128010160098c8050020240480900e3bc978021443740080100e00c008030020185280300600c018010060040480100202c00803006338382270020185280b0020040080500e01c0080500201c0480100e01c0380900c73c03807002014058010163c4540a21ba00c028050060240180300a014039340de25c030a100e2840300900e4c8e7 = true := by decide +kernel
theorem c536 : R 536 8 0x2014028050060240280501200c0280500a0108f80900a014048050060140480500a0140210900a024028050120040180500a014020f30020140280b00200400805016004048090060140480900a0240580b012010f28050020140180b00200400805006004008050160040480300a0440280b01079400805026014028090020140a8050120240080900201c0281b00601c0280500a0440280500894c00809016004048010160040480b012094058090160240b809006024041cf00a0240381100a0240080300a0140480500a0109a = true := by decide +kernel
theorem c544 : R 544 8 0x10020040a8010020040080215e004008010020040a80100202c108010020040080102a02c038010020540182500602c0130300600c068030060185780300e00c0080300202c0080301601c0180300600c128010160091e80728201c0180700601c6780300e00c0680d00e0304880d01a0340680700c21c0394500e0185680700e01c038065ae004008010420040080100233c00809016004008010020840580101602c108010020840581b00202c0580b002024052ed01602c0580b01602c019450160241280b01602c0580b01206c0280901602c0582501201c0480b04a024018090160517680500a0140180501200c0280100a00402804156014021610120240580501202c029af0081d4028930042740295f0082a8c680b01602c0580500a014049310101cc048930102a40109b012248d1 = true := by decide +kernel
theorem c552 : R 552 8 0x4028050020140a8050042d4048010020140a80500a0040780900201c018090082dc0080500a00c0380500a0140880500a0118c80500a0140080502a034028050042d40280300a014028090120240080500601c0280500a04402805008a540280508e00c4380300a00c0280300a0340680300a11c0180500a0440a80d01a00c0609501a03401802112008598030060098c8010020040080102a00400801006344008010020040080100200c0a8210020040080102a01c0380100205401a2f00202c0182465e0040080f0020040080f0020040080300a004008010020440080100a0440a8010020040080f01601c0780100203c0580300600997801002004098010020040080100a344048010020040080100202c1280100200400801026014098250020040980b00e02c0231900a0040280301200400801012004038030120040980501601c0209300a0140280500889c00801002034008010002c40080100201c0080100200405805002028dc = true := by decide +kernel
theorem c560 : R 560 8 0x10020040080d00200400801002004008070020040380100c5dc0280500a01402809012014028030960085d80616200c1180202200c1d1cf01602c0580b01602c0580b00602c0580907a020188081720205b8070460241d1fb012024088090120440180900a0240281101e0240481100a0140280900a03c0480300e0140480501205c0280302200c0480500a041a280100211c0080100203c0080100200c028010020040081100200407805022054008010020040780b00e0040080f01600c0180265e0240480901251c0180900a024028110120240481100a0140280900a0240180700a024048170260140181100600c02805020c640080502a014028090020140a805012024028010120040380412e00c0380500a0140281100a0140227f002004008150020040a801002004018151a2004008010020040080b042004008010020040a80700e004008150060940180b006091a2 = true := by decide +kernel
theorem c568 : R 568 8 0x8070060040180900a04400803012004038010060140580300a008d180901202400809012014048090060240280900a02c04817012024088010060040580b012021298010020040080102a0040080100601400801002004098010020540580102a00400801002054058070020040a80b00600c0131900a004028030160040080100a00c008010020140280b00a004048050120140580b01089c0280500a014028090120140280326e0085f80617a00c5080202600c7f1cf00600c0280301200c0380300a004078050060140280300a0140180501200c028030060140125300a0140480500a00c0480500a0040280500a00c0280300a014021a30020040080101a0040080017a004008010020040a80100200403801002004008070020191e = true := by decide +kernel
theorem c576 : R 576 8 0x2024048090120240180900a0840480901600c0b80900a020bb8010020040380100203c0080100202c0580700202c0016100e02c018070120140880501201c05805012024028022c200c0180b0060040280b0120140080901200c05801012008bb8010020040080100203c008010020040080b01200400801000634018010060240281100200c0480100e004018050160040180500a008dc8010020040680100203c008010020040080b012004008010006340380300602c0180100a02c0480500202c0480900602405801012008dc = true := by decide +kernel
theorem c584 : R 584 8 0x8010020040380100203c008010020040080b00e00400801002000d180500a0140480700a0140280900a00c0280900a014028042ee0040680100203c0080100202c008010020240313500e004018030120140880500602403803002014008030042640280300473c0380900601c048050220140280700e0040280300600c0180231a0040380100203c0080100201c0080100200c0313500201c0680900a0440280900e0185380700e01c0080501601c031a300a00c078030060340080d00601c0380500e0089a = true := by decide +kernel
theorem c592 : R 592 8 0x1002004008010002fc008010020040080b00e00400801002018c680700200c0380900a0440280900e0040080501600c028022ee0040080100e0040080f0020040080100202c0380100200400806346004008010020040080100201c018010f600400801002004058010020040080101601c0080101601c0380655601c0180301600c0280b01201c0480901202c008030045840580b01602c0580b01602c0b80b01602c058050160240580a31a01c01807006014058090160440280901202405135002004008010002ec008010020040080b01200400801002008c6 = true := by decide +kernel
theorem c600 : R 600 8 0x40280500e0140181500a00c0280301e014030c70060140980300a00c0280300e00c0380700a06c0180302a00c1281500600c0732e18e00c000c40b2004008010020040a8010020040180500200400801026004008030020040080100202c0281b0020040a80304a05401802606024020c20860140180a1841640280500a0240280500a00c028050064dc0189700c304018a1004054018fe3ca00c038050060240180701600c0080300a02c018090020440280100200c0480900200c0480b0020240129500e00c0080300e0240281100200c0480100e0040080300a02c0180500a008f2 = true := by decide +kernel
theorem c608 : R 608 8 0x202c0480b096258688221ac074590dc1aa7ac0080300a0206709b0120240480900e0240280900a06c048090360206980900a0240280900a01c028090260240b81300a01c0380819a0140281a632010698050020206880819c2c400801002004008010020040280900204c00801002004008050020040080100204c048170260040080b01032c028045da0240580819a0240480b01032c04803012024048090085849a0c906431c31017264268648031843102c = true := by decide +kernel
theorem c616 : R 616 8 0xdd21e5906284f1b66c86d0b10120240480901201c0480900a06c048090160140514b0120240580900202c008081920240480b01602404807012020c680900612c1903a1b2088108b218c3640180500600c448090040e06380500a0140180f0160040080100a02c050d700a014048030120240480501202c058090088f40280500a00c8580b002004008050143540280501200c08809012024028090160240222701602c0184b12c34c1101e1aa2c86e = true := by decide +kernel
theorem c624 : R 624 8 0x4018021b810c0180300810c04805012014610da10a004028030160006f08500a01c0380b00200c00803016004008030120140080900e01c05801012018f28010020040080100200c028010020040081300200401801002004008010160140d8010020540182502a00c012c10003701680100600021 = true := by decide +kernel
theorem c632 : R 632 8 0x202c0580b01602c0580b0160140580b01602c00135002024028041bc1bc0180700e02c008070020140580100e0140080901201c0580101201c038a60ec7ec0380100e024008010020140280100e0040380501600403805006010dc809012024048030120140480502203c048090060140280900a0240b80500c29c0280900a0440a80500600c0480500a0418180101202404805012024018050160240481100a0040580b002020d180500602c008010020040081300a02c028010120240280b016020d180501200021 = true := by decide +kernel
theorem c640 : R 640 8 0x10160287480b01602c0580b01602c0580901602c0180901202c0280b0160140b80b0120291e8081ce0240480b0143904d0e701202c038090160104d0e521e4647e8db1b433cd984f09e138708da23e02c0580b01602c0580b00a0140480b0144240580b01202c0580a1c60240580b01602c0280b01452c0580b01438c0580701202c0580b0160240580b0060240480b00a014038090147ec0480900e02c0280b01038058 = true := by decide +kernel
theorem c648 : R 648 8 0x40580501678c800e72c43b8759421b83bc0480900e0240308511200401801012024040ec16200c440eb112004040e41343ac00801002020378090160040080901202c0480b0160240480b00a0040980b012020d1809016004048090160040480b012094058090160240b809006024041b9002024038061ce0240380100a0040280701201c038081d2018c6 = true := by decide +kernel
theorem c656 : R 656 8 0x40280900a014048050060140280900a0140211f00601c0380b00e0040280b00e0240280901201c058010120183c1a301602c0580b01602c0580b01602c0280b01202c0514b01602c0580b01602c0580901202c0180901202c028090145dc00801002004008010020040280900204c008010020040080b0020040080100202c0480100202c04805008aac0380300201c068061de02c0380614e01c048061e201c0180101202c031cf012020788090160040480901202c0080300a0240281501601404809016024038030120211e80901201c058050143b04d = true := by decide +kernel
theorem c664 : R 664 8 0x128200400809012024010f816200c018073b602c018001ea004008030160040480102601404803006024058090043d9138030160040080100a0287580500a02c0480900a02c058082ee0040080d0020007a8010020040080101600c008010060040080a3460040080101a004008010020040080b006004000f300202c018010146e400801002004008010020040080100200084801002004008130020040080b00200400801002000a580901602404809016024018090160140480b01209401809012020d1 = true := by decide +kernel
theorem c672 : R 672 8 0x1002004008010020040181900a0040080100204c0080101600400801002004058050020040a80b006094018025820140180a1f81640480507a400210fb2c43fca10c61fe0040180701201c0880500a00c04807002004058030045dc0080100200400815002004008031a20040080100200400801016084008010020040081501601c0080102a00c128010160098c8090083f0218030060287d80807c2107d80b0020040080100a0040180500602400803016020b0 = true := by decide +kernel
theorem c680 : R 680 8 0x100a00c0180701600c008010020140580900204c0280901200c0480b012008221fb00201402803012014050ef012014088050043fc0080b016010c680b01600c0580900602c02801016024f480820a024f28080520187a8093cc7940580b0160240580901202c0580907a0201a808206024118041e60241d1cf012024048070120140480900e004028090120140180502202c0280b016020f280500a0240280300a00c2580312e018808030c6008138032c0634048090120240d8030120140480502203c048090060140280900a0240b80500e0140480502a0240280300602402805020c0c00801002004008010020040080100202c01805036000b0 = true := by decide +kernel
theorem c688 : R 688 8 0x1002024008090120040408100602c0580b002014058090060105480b006004001fb00a01404043002004048010020540080100202c008010020009a80900601821809006024048010120240080300a02c04809012020a58090120040380b00a0287c0b10120240080100e02c0180a1ec31c0080100200409801000414008010020040080900200405805012058dc = true := by decide +kernel
theorem c696 : R 696 8 0x4018010060240281100200c0480100e0040180501600c0280500468c0380300600c05803002014058030420240280100200c0480100602c008090047ec0380300200c0180900a04400803012004038010060140580300a014011cf00200400801026004008010020140480020a004008010160040080102a004008430160241280100202c04805008b5c018010060240080b0060840180500600c018010160040117700a0140080500a00c0580500a0208180501602404801022024018050120240080901602c048044d2004008010020540480100200400801002024008010020440080100205c0580b0120440023d0120040480900a0240480100602c0580102e02c0080b01600c020ab0160041280b0160291e = true := by decide +kernel
theorem c704 : R 704 8 0x40580b01602c0580b01602c0280b01202c0580b042028b080100200406801002004008010020040080b00200405805010420d1807016004008050060140080900602c0080823e00c0580300a02c0480b022014048090060240513500e0140080300601c0180300602c0380900041c0280301200c00809016024011fb00e004018070120140480700200c008050160140114b0160140580101602c0580100202c0580501602c0080b0160040580437200c0180b0060040280b006084048050020040180900200c05801012008e7 = true := by decide +kernel
theorem c712 : R 712 8 0x40080100200400801002004008010120040080901052c0380100e00c0080100e0140280100e01c0081300e00c0580700600c031cf01602c0510d01602c0580b01602c0480901200c048090160140480a3720040080100204c00801002004008010020040580a29602c05801016004058010160040580900202c00135012020858010160240080101202c0080900600404809002020c68010020040080100200400801002004058090020040116100600c0580300200c058010120140080900600c05801012008c6 = true := by decide +kernel
theorem c720 : R 720 8 0x80300602c0180100a02c0480500202404803016004048022ee02c0580b01602c0580b0160140580901602c0580b016010bb80b01602c0580b01602c0580b012024058090060240480b00a024051b90120140d80b002004048090020240080901600c00815016024041a301202c0480901202c028090120040280901600c008090105dc0180700e02c0080700200c0580100201c0280101201c0380b0020240380714c1e9088010020040980100202c008010020040080f002004058002ee02c0580b01602c0582501600c0580901602c0580b016010bb = true := by decide +kernel
theorem c728 : R 728 8 0x400801002004008010020040280900204c008010020040080b0020040080100204c058090260040080b012014022d700600c0580300201405803012014008010060240480100602c0080900473c0080100200409801002004008050120040980100200400801016004008010020040980902e04c00801016024028045da00c0180301600c0080501600c108030120140080100602400803016004048023f6004008010020040a80102a00400803032014008010020040980100202c008010020040080b00a004008150060940a803004c640380300600c058030020140580304200c048050020040180900200c05801012009088090120240481b0060240280900a044078090120240180500a0240280902e014038050120140881500a00c0180900a0140831900e00c0080300e0240281100200c0480100e0040080300a02c0180500a008f2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (appendSafe (cs c208) (cs c216)))) (appendSafe (appendSafe (cs c224) (appendSafe (cs c232) (cs c240))) (appendSafe (cs c248) (appendSafe (cs c256) (cs c264))))) (appendSafe (appendSafe (appendSafe (cs c272) (appendSafe (cs c280) (cs c288))) (appendSafe (cs c296) (appendSafe (cs c304) (cs c312)))) (appendSafe (appendSafe (cs c320) (appendSafe (cs c328) (cs c336))) (appendSafe (cs c344) (appendSafe (cs c352) (cs c360))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c368) (cs c376)) (appendSafe (cs c384) (appendSafe (cs c392) (cs c400)))) (appendSafe (appendSafe (cs c408) (appendSafe (cs c416) (cs c424))) (appendSafe (cs c432) (appendSafe (cs c440) (cs c448))))) (appendSafe (appendSafe (appendSafe (cs c456) (appendSafe (cs c464) (cs c472))) (appendSafe (cs c480) (appendSafe (cs c488) (cs c496)))) (appendSafe (appendSafe (cs c504) (appendSafe (cs c512) (cs c520))) (appendSafe (cs c528) (appendSafe (cs c536) (cs c544)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c552) (cs c560)) (appendSafe (cs c568) (appendSafe (cs c576) (cs c584)))) (appendSafe (appendSafe (cs c592) (appendSafe (cs c600) (cs c608))) (appendSafe (cs c616) (appendSafe (cs c624) (cs c632))))) (appendSafe (appendSafe (appendSafe (cs c640) (appendSafe (cs c648) (cs c656))) (appendSafe (cs c664) (appendSafe (cs c672) (cs c680)))) (appendSafe (appendSafe (cs c688) (appendSafe (cs c696) (cs c704))) (appendSafe (cs c712) (appendSafe (cs c720) (cs c728))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 8 0x10120240480902e0240481101a0240281d01201404808042024048090220300f8050120940280900a03005805036044028110120140680503609c1680900a03c0480d0120140646301602c0580b01602c1280b04202c128070060640480b01602c0582101602c1080b04a0240580901602c0500901001c058250120340480b01206c0d80900609c0481b01607c038068f20941281d04a0841280f0220b40d82403806c1082501e0940d8250400640781d0360740d82705a06c1080f01cb040380500e00c0380300a00c0780300e01c018070060140680701a0340501900601c0381b00601c0380306201c0380301e01c0380700e01c0300073a00c0180d00e01c0181700e00c0301700601c018070060180a01202200c0300f00601c0100d00e00c0380c01601c0680c01200c0680d00e03c0d80702201c0380f00e03c038060051e40480701201c0280700e01c048030060340280800e00c0180d01601c0380b04201c0280500601c0300500a01c018065da01c0280501601c0580500601c0380701600c0280d01a0340480b03a00c0580304201c0480703601c0281b00e0180180900e06c038050160240480900cf240280500a014038050060140180502200c0280500a01c0180300a00c078050060140180d0060140180503a00c0f80500601c0180600201c0280301e03c1f80301e03a10 = true := by decide +kernel
theorem c8 : R 8 8 0x20140280500a01c0280300a00c0280300a0440280500e00c018050060140180f00a00c0680300a00c108050060140880300e01c0280700a06c0180f01e0dc0180f01d0840280301601c0580700600c0380701600c068060620340480b03a00c0380900e00c0380605e0240381b00e0140d80300e0240480900cd6c0280501e0140280700a00c0c80502e00c0281500a0140380300603c0280301e0140b80300a00c0680300a0740181100a074018050060180b8070360140d80300e00c0880502e05c0181100600c0880301d44c0380300a01c0780b00e02c0180300e020158070160340180500e03c068090140740180700c03c0480703601c0380300e0140e8090060440380503600c0380405a0240480900d18c0180501600c0580500600c0180f00600c038550160140b80300600c018030060280f80901406c0280301200c048090120098c80500a0140280700a00c0281701e0fc0180f00a00c0280500a0181580300603c02817006014010250060140e80e05200c108050060140180604e01c0280300e00c0880502e00c088030292940581701605c0580b01602c0580b00a0240480b01605c0b87301605c058170420fc0581700a05c0780b01602c0580502e02c0480b01602c0480904a024058090040340480b00a0123c80d00a01c0580d016014018030180940680b0060340600b0120301180d00a0440680301e0340180301a0240681d01a0340680901a03404809012031d9 = true := by decide +kernel
theorem c16 : R 16 8 0x100e0140280700200c0580500601c0380100601c0280d01a0040680d0060040181f00e01c2380900e06c0280100607c0380700601c03809016024033b300e02c0480700a01c0380b00e00c0180b01a00c0180d0160040f80700e01c0080501200c0482500e01c2380500e00c0380606ccbc048090120240480902e01c04805036024028090120240481b01201c01805012094028090120240880501a014048050120140d81b00a0440480503601c028067ea01c0580700e00c0280301e02c0380300e00c0580d00e0340380b04a01c0180900e0241280700e11c0380300601c038070be01c0334500a0140280500e0140180f00a04c018050060140b80500a01c0180301e0140980300a00c078050060340181500a074018050060140880303e01c2380300e01c0281b0060441280302200c074bb0120240480901206c0481500e00c0c8050120140d80904a024048090360240a80501201404805036024128090360201a80501a014048040660241280503e00c1380503e0240d80700e01c078090420140d8090414fc0380500e00c0380300a00c0780300e01c018070060140680d0100d40180d00601c0381f00601c0380700e01c0180f00e01c0380301e01c0338701201c0480700a01c0380701200c0180d00a020198030060340080700a01c0081f00e0140280500e01c0300500601976 = true := by decide +kernel
theorem c24 : R 24 8 0x80500a0140280700a00c0280300a00c0280500a01c0180300a00c0280300a00c0680300a00c0280300a00c0380300e03c038050060441280301e039d980500601c0080b00e00c0180700201c0180d00c0fc0080d0060040380700200c0f80700e11c0180700c0f40380700a06c0480b012019ad80500a0140282700e0140780300a0940181900a05c0280500e00c0180f00a04c0180500603c0280301a00c0a80503a0381d80300a00c0281100607c0384700601c0380503600c0a80301e00c1280502e04c018110055540380300a01c0780700202c0180300e0243d80100e01c0680300a01c0780101a00c0080700e11c0380700e0040181f00e0140e80300e0101c80300e0140d80901602403437006014018010160140180300603c0080303e00c0180300e08c0280300600c0080300221c0280100600c0480b0120097680d00a01c068010160140180301a21c0080d00200c0780d01a11c0180d01a0340281100600c0080d08a0340680d0020340680d01202c0480c70e0240480903a0240980901206c0680900a024028090121ec048130120240688700a0240280900a07c0684700a06c1280501a0141380900a0240280d01a0240280481601c0280700600c0280301e00c0380700601c0280d01a0340180700e06c0380308601c0380700e0193f = true := by decide +kernel
theorem c32 : R 32 8 0x100600c0680700e11c0181300e00c0380300c11c0180700601c2988e08a00c0f8070a600c0380300e00c338070260342f80701a0340680d00601c0a80708e01c0782100e0182180701e01c0780700c0127e80700201c0280701201c0380100600c018070120040680301a0140180100e01c0380300a01c0180102a01c0384700201c0303700a01c0d80700603c0280703601a058070160240280700e02c038050060140580300a034030410060240480700601c0180503601c0280700ca54048090120240e80903a0240b807012014048090120240d80900e00c0280904a014048090120440280d00a0240d8050120140d80902e0140880900a06c0380f00a01c0280503518c0380900e02c0280701200c0380b00e0240180901a02c0180d01601c1080701206c0280503601c0280900e0241080700a01c0480b00cd6c0380100e00c0380500603c0080700e00c0180101a01c0680100e00c0580700e01c0385300600c0380700e018022d700a0140280500e0140180502e00c0780502e00c0280500a01c0180301e0140180f00a05c018050060340180503a00c0882105a0140880300a00c0300500e06c0281b00601c0181102200c0880301d39c0380500e00c0380300a00c0780300e01c018070060140680d01a0340180700603c0380708e01c0180f00e01c038070061140380700e01c0180f00e01c0380700c00210 = true := by decide +kernel
theorem c40 : R 40 8 0x40680100e0340480901a00c0080301230c068d50060240081f01a0342380101a0302680101a01c0580901a0740680d01a01c0380d0120240480d018ecc0380100e00c0380300e01c0105b00201c0180700600c0280101a0340680701a01c0081f00e01c2380700207c0380301600c0380f00e01c0380300e03c038067ea0140380300e00c0280301e00c0380300601c0180d00e0340680300e01c0780301201c0381b00e00c2280700e01c0180f00e01c038066b600c0180d00e01c0181300e00c0380300c164018070060182b0540a600c0385300601c0105100e008278070181340680d01a0340680300e14c0f83700e01c0781500e01c0782100e03c0380f00e018014fd01a0340480700a01c0380b00e00c0180b01a01c6c8030060340580700e01c0080b00e0240580700e11c0280300cb5c0380d01601c0280701e01c0380701200c0180d00a0340180d00201c0380500e0040f80b01202c0380608e0140380300e01c0281b00601c0738700e02c0380900e01c0580701200c0180b01a0140180301a0182580b00e0140380b00e01c0304900a01c0180658201c058070120140080701600c0380900602c068050060340580103e01c0280700207c0580700e0182180500e0216b = true := by decide +kernel
theorem c48 : R 48 8 0x80500a01c0080b00e02c0280300e01c00807016014068060de0040680900601c0380701e0040181f00e0183680300e0240381b00e0140d80100e0240380100e0240342101a01c0280501a02c0280300e01c0080300e0140680d002034038550060040181f00e0183580900e06c0280100e0183480501201c0380100e0183380b002021fa80700e0140280d0020140180700e00c0380b00a0340680d0120340080303e01c0480703601c0281b00e0182c8050120240380301e00405801012019d980700a01c0780700201c0580300e0203280100a01c058060be0340280701e004068090060040380708e0240381b00e0040380503a024038090060440380100e0240342100e0140280700201c0f80700a0342f80300e0203280300a02c0284f09e004068060c60040181f00e01c2380700a004038060c20140480700201c038550160040340b00602401801006004048072720140380300200c0080301201c0280300200c008d50023540580500200c0580300200c0105101600c128026e202c0580b01602c0580b01602c1080b01605c0580b04202c0580701202c0580b0aa02c0580a0be02c0580101602c0580300a00c0280209e02c0539d00a00c0680101a02c0280300e13c008d501a02c0680701e0040680c09a01c048090181740680700e004068070120340080d0120340080d012031ce = true := by decide +kernel
theorem c56 : R 56 8 0x40180300600c0080301a00c048061120040181f0060184380300e0240100d0060240308500200c018090120003c8010060140580300414402805004ecc040830120240480901200c028050120140480901200c3385500a19c0791f0120140400d012024018670a8204048050ce204048050120143b88100a0240280900600c0280409d18c5480701a11c0381301a0183f80d00e0340380c0fa01c2788f0a41ec0381f01a01c4780d0be13c0607901a13c4080d0be0541b80d08e0342986901a0340607301a0340680d0181340680d01a030054e701a0340080700e0303b80d00a00c0780101a01c0180c0ea0140080d0181cc0680d01a0340680102a0340380102a01c0685f00602c0680700e0342f8030060340380d00c1c22680d00601c0680101a00c0180900a0440080d0120040381301a0342380701a0340180101a0340680101a0140580d00a0140631900e0040380300e0140180f00201c038030060040680d00e0340380702600c0580700e03c0380700e14c0180300e01c0380700c011a280700201c0180700a00c0780100e01c018050020340380d00201c0180b00e01c0180300e01c038070a8a540280500a0140380500603c028130060140180f00a05c0280500e00c0180f00a04c0180500603c028110060340181500a074018050060440281100607c0385300601c108070360140d80302a00c078030220940181100603ac0 = true := by decide +kernel
theorem c64 : R 64 8 0x100600c0180c15600c018061520040181300e00c018070be00c0380300200c04803012014088010060240080700200c0280b006014028026e201c0380c14e0140180700a00c0780300e01c018070060140680d0060340680300e01c0380700e0840180502601c0380700603c0380700603c0380700e019ef80300607c0680700e1140181300e00c0380300e00c030a01342540180611e00c0380300e008528070181f40380d01a0340680d00e0540380701e00c0980700c1640380f00e03c038061452940180301a00c0180708e01c0180700601c0180100601c048050220040180500201c0080300a02c0180500a009608090a6024088090120243d80902614c1b80701201404804142024048110120440385300614c0280f0102140280f01219c2908101204c0481d0a427c0284f00a0240280900e07c0385300a0540486700a094048670260140305700e01c02804029814028050082740281101a0142f80300a00c028021360140181b00a23c0180511e00c0280300a00c0280301e0144780311e2dc0188f01a00c0680300e154018020aa00c4780311e00c0101294a0440885f0202604b81101e0440709502206c0809301e23c0781101e0442985f01c244078521020382d05316e14c0780e020c640180301a01c0384700601c0185300e00c0308f00601c0180711e00c0f80700601c018670a601c0685f00e0342980d01a0340180700e11c0380f04201c038b611822c038070aa03c8f80700c03a68 = true := by decide +kernel
theorem c72 : R 72 8 0x101a00c0180617e004018130060185e80300e00c0180617600c0180300e00c0080302600c0180703e0240281100200c0180900201c0080300a02c0180500a009fa80701a0340080d00e00c04805022004068090020340680100e04c0680d0be01c0680701a0340180101a0140580d00a0140631900600c0380708e0040181300e00c0680300e0185c80300e01c0680701a11c0080700e01c048050220040380900201c0307f00e01c0380100e0140580700a0140340b01a00c0381300e01c0684500e0104e80300e00c0380300e0340380d00c2dc0380700e01c0380700e01c0380701e00c0380700e019a28030060340384700e00c0d8070060185380300e00c0387b00607c0384700601c0180700601c0980d08e1185a80701a0340680d00601c0f80708e01c0a80616601c1080302601c0380700e01c034d100e0040180500e01c0109700201c0380300a0040680701a0185880100e00c0580700601c0380700601c0780700cb5c0180301a00c0180708e0040181300e00c018070be00c0180300e06c0080300a00c048050220040180900201c0080300a02c0180500a009b880700200c0480700a00c0780100e01c0180615e0140080d00e034030ad00201c0380102a01c0385f00602c0380700e01c2f80300601c0380700e151d9 = true := by decide +kernel
theorem c80 : R 80 8 0x40280500a0140380500603c0281700603c028170060140280500e00c0180f00a05c0180f00a05c018050060340182500a074070c90060441082d00a044018050060840307100e06c0281b00601c0181102200c0880301e00c0880301d70c0280300a0040680b00221c048041ba0140280500a0040281300a0140280900a02c0184f00200c0a80900a074018050020240281d00a00c000c700201405801008c640680500e00c0381f00e0306180300a00c0380700601c0180501a0186280701a0340180700e01c0180f00e0182480300e01c0381b0060140b80700e01c0380700e01c0343701a01c028070183040180500603c0180700e00c0380300a0340380d00e14c0680300601c0380700e01c0380700e00c0780700e00c0180700ce1c0180301a00c018060920040181300601c2280300e00c0180608e00c0180703e00401803012014088010060140080700200c0280b0060140280273a01c0380c1860140380c18200c0280301e00c0380700601c0180501a01c0680d01a00c0380700e06c0180502e01c0180700e01c0180f00e01c0180300e019ef80500a0140280f00e0140180f00a0440180500603c0281100a0140780300600c0780502200c0280301e0140880701a00c2f80502200c0280301e0142a8070a600c4780300e03c0385300e1540180f00603c0180f00603ab5 = true := by decide +kernel
theorem c88 : R 88 8 0x1186024438001c4384028090d20040381f01201c028c301a0240280100a01c0280500213c00887006028668030040797680901202404801012024048090ba004048130120240e80901a30c0280b012094048010120240880901202c000790120040980901202c02809012354043c900a0140282700a0340280304e0140980300a00c1380502e0140280c1be0086e80502600c0280304e0140b80301835c0181500a074130cf006014138030220641680503a00c2280c0ee00c0680d03a0140e80302a00c1380302200c135c21be00c0080300600c068090043340280300200c048022c200c0180100605401805004374018050060140180f0060206a80100a00c1380500601c000db00601c0180f00200c0180102a00c010d90120040180300600c073f500a0140280500e0140180f00a04c0180500603c0281700a0140380300603c028130060140180f00a05c0180c1a600c0a80503a0386580300a00c0881f05a0140880303e0183a80300e01c0d80503600c0a80301e00c0880301d65c0680d00201c060d701a024060d500200c060d301a0240080d0181cc068050183440680101a01c0180d00a0340080d0020340280d00a031b880500a0141380501a014018050060140d82619e00c0780500a014060cd006014018050220986580300a0440180c0e600c0282700603c1080301a00c0682701a0140180301e00c0182701c3225d = true := by decide +kernel
theorem c96 : R 96 8 0x100a00c0680d1520040680b0060003c8090123509a809012024040f10120240680700a024020ef01205c0480905e0243480909e1a4048050120140880905e0240480501a14c020d1012014088090620140688f00a0202e8050360241880d01a0344585300a044020eca7e0240480900202404809002024058090121ec0080903e02404809036014618050120140580914e004548010120240580501202404345012024048090360740680900a024028290120243d8090260240480d10e014048050120240980903a0745d80503e0342380502a0240e80504a0240980501a0141380900a0240280d01a024028049a20240481101206c0e8bb01201c0480504e02402811012044048090360240d81d01201c0480501206c0281101206c0480900c38c0280900a0240b80500c1fc028090360140882500a01c0380900a014084fd01a0040380900a03401801006034020eb0060040680500207c0680c1d2004068070160140680c1ce0340380700a03406809018cbc0480908a024098090260240481101a0240280901039404809012044060e100a0240280904a0140607d00a054048050360240980501a0140780900a06c0481b00a0340680900a0140e48f0120240487b01204c348370120240180900a024020e50120240481102200c2980500a02402827012094048130121a40e96f00a0540288f00a054048d100a09404825026014278050120140480500600c04805008082aa = true := by decide +kernel
theorem c104 : R 104 8 0x202c0581701602c0580b00a03c0480901602c0b80b02e02c0b80b02e02c1080b02e0140780902e0240880b02e02c0580b0160140b80b01202c0580b012024128090160240108301202c0280497602c0580b01602c0580b0160840580b0160840580b02e02c0380901602c0510101602c0580b01602c051050060140480500440c0480a6b602c0580b0160288080b01602c178070060240580b01602c1780b04a01c1782f01202c0580b05e02c0582f0120342a809016024038810aa0240505f01201c4081c1fe0240588100e01a4780701a0140680101a02c028030183dc0080d0160140680c1f601c0680100603c0680c1fa00c068090183bc068050220040680d0120340080d0120340080d0120320580300e0307d80300601c0080d00e02c0380701a01c060f900201c0380b00e084030f500201c0580100e0183f8070120187880700201c0180900e0040380900cfd40680500e0307c82b0160140180301a21c0080d00200c0780d01a11c0180d01a0340281100600c0080d01a11c0680d0020340680d00203405801010ecc0680d00a01c1580100a00c0180c1e60340580301a0303e80301a024060ef01a014088030060340680901a0342380d01a024068010160040480c7383dc020f510e004278441e60140486900600c278090d2014058010060540684f0be00c278091b61a4028030060040684f0bc3540084f09e0047780b000091ef = true := by decide +kernel
theorem c112 : R 112 8 0x100a0140380500a00c0780100a04c0180500a00c0780500a014028050020140980500a014048050143d40080900a06c0280300042400805016004023b300a00c0380100e07c0380701044c0180300a02c0111900c45c0080d00c43c0080700200c0a80700c4540180700e014008070160040335b00a0140a80500a01c0280300a04c078370060140280500c4440180300a00c028170043cc0180503a0388680300a00c0280300c41c0180700e014018150060140881100600c07463012024041130120240486901a01c2f80501201088809012024348090121a40284f0be014048050120140688f0d20140406500a4240480501a14c2f04500a0242980501e0241780d01a01c1782f00a010155130220440e81a21e0440781101c4340886902214c4780f02203c088e104e17c1381d04e0440706316e06c0780e050b5c01802214424038a700604c0380300e00c0310700601c018070a61782280302a01c2988f00601c0180700619c0381309e17c0384e1b431c6d80300e0540384700e0840181300e0183080700e03c0380604d44c0380300a01c0080701600c0380500e0040380b01a00c0280101a0240180100e0184380700e0240381b00e0040181500e0140e80300e0149c809006044038050360040380900d18c0280500a0140380500603c028130060140180f00a0140280700600c0780502600c0280300a05c018a90060540281d006014018050060540385300601c038050060540180f00a05c0980300603a68 = true := by decide +kernel
theorem c120 : R 120 8 0x100a0140280100a0240280b00a0140280100a0240280b00a014038010120140480901201c0380100607c0480503a024018110120140d80100e0084680500e0240081b0120140081f00a0101c80900a084028040594fc048090120240480900e00c0212301205402121012054048090120240380300a4e40486700a4e4048670120240280d13e0140980913e0140b80921201c0380503e0208f8050420208e80503e01c5b8b611601c109392de0249c5970060140180100602c0280300a01c0380300600c0780100607c0180300601c6c80b00a05c0180300200c058011860240280100602401801006024013b300a00c0280101a02c0084f0120106e80300a00c0080301446c0580500201c050e30104d40180423601c0580500600c0180f00200c0f80300600c0382300a00c0180300200c2080300221c018cf00a0040180300200c05801010d6c0180500601c0080500600c0180f00600c0180300e3640580502e00c018030060287080910e00c0480300202c00809004c0c0280500a0040281300a0140280900a02c0080900a0740180309e004018150120140e80300a00c028002160040280b0020118c = true := by decide +kernel
theorem c128 : R 128 8 0x80500a0140282700e014018050060640281700a0140380300603c028130060140180f00a00c0680302a0140e80f17600c0280300a0440181f00e11c0180700e0140d80302a00c0780502e04c018110053f40280501e0140280700a00c078190060140280500e00c0180500601401805006034018050060140180503a00c0380300e01c028030060140b813006009e480500e01c0080701600c0180701044c008070160188080d00c4ac0380101a0240180700e03c0080700c4a40380900e06c0380100e01c0480700201c048067be0140280500a01c0780500603c028130060140180f00a05c0280500e00c0180f00a0440180500603c028110060340181500a074018050060440281100607c0385300601c078070360140d80302a00c0780302200c0755501a01c0180500e03c0680b00600c0380100e01c0680300a01c0780101a01c5380300201c0384700e01c038010060540380424e00c0380424600c038050360040380b0020222680700e00c0280701e0340080300601c0411100e02c0312501a00c0280701e0340480d00e0184780701201c0d80700601c0281d00601c0212101200c0880700a06c0080b0020240347900a0140280500e0140180f00a0540180500603c0282500a0140380300603c028110060140180f00a0440380d00603c0281d0060140182700a0440181f00e14c0180701e01c0d80503600c0f80301e00c0d80301d4fc048090120240481d01204c0380900a0240281d01205c0480901214c0804501204c0380300a0240281d01219c0e0ff01204c0481d00a0340280900a0440483100e07c0385300a0540481d00a0441280500e0740380f00e1540281100a072ec = true := by decide +kernel
theorem c136 : R 136 8 0x100600c0680700e00c0780700601c0c80300e00c0382b00e00c0c80700601c0180f00e00c1480701a01c0680d00609c0680300e01c0180f01e00c0780f06e01c0c80700e01a2680500a01c0780500603c0c13300a00c0280500a01c0180302a0140180501e00c078050060340180508a00c0280300a0740180703e00c0380700a06c018150060140b81300600a3180700a00c0680100e00c0180700e02c0180d00c4c40680901a01c0480700a06c0180700c4b40180701201c0d80700a06c0080b0020240337100600c0680700e0640180700603c0380300e00c0382b00e00c148070060640380300e00c148070183040380d00e0340680300e0640380301e03c0380700603c0783f00e01a2680b02e02c0b80b02e02c0580b01602c0280901202c0581701605c058170420fc0581700a05c0780b02e0240880b02e02c0580a24a02c0281701605c0480b02e02c058090120940480b012008528090160140252900e0340580700e01c048030060340280d0060340312f00e01c0081f0160240580700c4b4028070060194a80901206c0480901206c0481700e06c04805012014048090120240d80902e01c018050120140480902e0240880701a014048050120140d80902e014088090360140380f00a01c078050092940280500a014038050060140b80301e0140b80301e0140280500e00c0180f00a00c0780502e00c0280301a00c0281d0060441082d00a04401805006018518070360140d80300e00c0881100a05c0181100603a94 = true := by decide +kernel
theorem c144 : R 144 8 0x20140380500e0040380b00e00c0180700201c0580301a004068090060040380708a0240381b00e0040181f00e0182480300e0240381b00e0140d80100e024033f500a0140780500a01c028030320140980300a0140280700600c078050060140180f00a05c0180d0060140e80300a00c0880503a00c0304700601c0381b00a06c018150060140b8130060440180e9a20140280500a01c0280301e0140980300a00c0780502e0140280700600c0780502600c0280301e0140b80301a00c0a80503a00c028030220140880303e0185780300e01c0d80503600c0a80301e00c0880301d4a40280500a0140380500603c028130060141280301e0140b80500a01c0180301e0140980300a00c0780502e00c0680302a0140e80300a00c0880502200c0f80615a00c038070360140d80302a00c0780302200c0753f00a0140280500e0140180f00a04c0180500603c0281700a0140380300603c028130060140180f00a05c0180d0060540281d0060140181100a0440181f00e17c0180700e06c0281b0060540180f0060441280302200c0756b00a0140280504e01c0280301e0140980300a00c0780502e0140280700600c0780502600c0280301e0140b80301a00c0a80503a00c028030220140880303e0185580300e01c0d80503600c0a80301e00c0880301d4fc0280500a0141380700a00c0780502600c0280301e0140b80500a01c0180301e0140980300a00c0780502e00c0680302a0140e80300a00c0880502200c0f8070a600c038070360140d80302a00c0780502e04c0181100603ac080500a0140280700a00c0780502600c0280301e0140b80500a01c0180301e0140980300a00c0780502e00c0680302a0140e80300a00c0880502200c0f8070be00c038070360140d80302a00c0780502e04c0181100603ab5 = true := by decide +kernel
theorem c152 : R 152 8 0x80500a03c0280500e0140180502600c0280301e0140b80500a01c0180301e0140180500603c028170060340180503a00c028030220140880300e17c0180701e01c0d80503600c0a80300a05c0980302200c0752900a014068050060140181900a05c0280501846c0180502600c0280304e0140180c1f200c0a80504e00c028270060840281d0060340180d01a0140e80300609c0281702600c088028f20340280301a02c0380300601c0080700603403135002034038a70060040380706a01c0080303e01c0384700601c0380700a06c008070160040439d00a0140280504e01c0280300a00c0c8050220140280700600c0780502200c0280301e0140180d0060140180502200c0780708e00c0380700a06c0180f00603c0281102200c078028f20440881d03629c0880f02203c0882f02229c6780f02203c0882708e09c0e82702203c2a8d903603c0729501a01c0280701a00c0280300e01c0180700a0340380d00e11c0180300e01c0180502e01c0181500e01c0180f00e01c0180300ccbc0180301a01c0384700604c0383500601c0180700601c0180714e00c0f80708e00c0380300e00c0381301a11c0380d01a0340680300e0540306b00e0840181300e0183480700e03c0380694a0140280500a09c0380500603c0281300603c0280300a05c0280500e00c0180f00a04c0180f00a00c078050060340181500a074018050060140880303e0183580300c19c0380503600c0882500a04c0181100603a9f = true := by decide +kernel
theorem c160 : R 160 8 0x80d00a0340380d0020340580500601c0180c2320040680b00e0340080301e034060e90060340480c27e0340281100e0340080708a034060e701a0340480d03a034038230020340480d0020340480c9ce00c0180700201c0580700e00c0380100e02c0080d01200c0080701201c0080703e01c0313900e01c0480703601c0313700201c048066b600c0180d00e01c0180626a00c0a8070060189880304a01c0180625600c031170061040380300e08c0110500e034038410184f40680d0184ec0182300e07c030b100e01c0381b00c1040381f00c0fc0381b00c0c29f80700200c0280700e004038070060140080d00e0340313900201c0080700602c0180700e00c0380f00e0195580700a01c018070060140180700e00c0380300a0340380d01a00c0380700601c0380703601c0380700e01c0380700cbb40180301a01c0384700604c0380300e00c0312d00601c018070d200c0f80625200c0380300e008818070260307480701a0340680d00601c0f8070a601c0a80708e01c0782100e01c0380f00e01c0302e9fa01c0280500e004038070160140180700e004018070160140680101a0240180700e0040181f00e01c2380900e06c038050360040380501201c0080700c0f40480704201a1b8070160240280700e02c038050060140580300a0340313701601c0180901201c0180300a06c0380500e01955 = true := by decide +kernel
theorem c168 : R 168 8 0x4008010020040081f0020040080103e00409807006004008010020540080100207c0081301600400801002004008150020bc058030020040f80b00e07c0081500207c038070160840380e94a01c0280700e0140380f00e0040380b00e00c0380300e0040380b0060340180d00c5240080d01200c0080303e01c030bd00601c0480703601c0281b00200c0f80700c51c0180701201c0d80700a06c0080701201a9f80500a0140280700a03c0180f00a04c0180500603c0281700a0140380300603c028130060140180f00a05c0180c28a00c0a80503a00c028030220140880303e018a180300e01c0d80503600c0a80301e00c0880301d5540280500a0141380700a00c0780502603c1b80300a00c078182660140b80500a01c0180301e0140980300a00c0780502e00c0680302a0140e80f2de00c028030220140880303e01c2980300e01c0d80503600c0a80301e0140b8130060440180ec0a0140280500a01c0280301e0140980300a00c0780502e0140280700600c0780502600c0280301e0140b80301a00c0a80503a00c028030220140880303e0185d80300e01c0d80503600c0a80301e0140b8130060440180ead60140380500e0040380b00e00c0180700201c0580300600c068061f6004068090060040380900e0040181f00e018a080300e0240381b00e0140d80100e024033f500a0140780500a01c028030320140980300a00c0780502e03c1f80500a01c0180301e0140180500603c028170060340180503a00c028030220140e80300c2e40180700e06c0281b0060540180502e04c0181100603aaa80300a00c0280300200c0580500600c0380f00600c0180f00200c0f80300600c038230160140b80300600c0080308200c0180704602c000eb0120140080301200c0080301200a31 = true := by decide +kernel
theorem c176 : R 176 8 0x201402805016024038050060140180501600c1280100a04c028050160040480b0020240580100a0113f80700e0140380f00e02c0180500a014058010045440180b00201c0380b00201c0f80300e01c0380503602c0182500e01c2e80700cd140680501a0340580700601c0c80501a00c058010060340680d00a0440580304a0040682f00600c0680d0160040682f01a0340580101853c0680c73a004008010260040980100204c008010020040280900204c0081300204c008010020040080b0120040a80105e0040a801026014138090220040082f0020540080504a0240080101602402804976004008010020040f80102600400813002004038030020040081f0020540081f0020040080b0060040a80105e0040014f002004058030020540081f00e0640381b0020540080704201c03806976014028050020240380500200c0a80100a0540280301e0140180500a014008010020240080900a0113f80700e0140380f00e0040180500a014008010045340080300201c0380100e07c0380503600c0380700e0140d80700cbb40680501a0340080700601c0c80501a00c00801002030a580d00a0440680301e0340680500600c0080d01a0040680d01a0318c = true := by decide +kernel
theorem c184 : R 184 8 0x40580b01602c0080b01602c0580b00202c0580b01600c0080d00a02c0482500202c2e80b01602405801014574058010145698c8030060340180700601c0180703200c038210060440690f00e00c0380300e00c0382100604c0380d00e0340680304e01c1280d05e01c0380700e06c0382100e07c0380703201c0780703d2940580b01602c0080b01602c0080b00202c0080b01602c0580900e00c1380b0120940080a2b202c048010160016080b01602c0580b01601c3280301202c0982101602c0580b02a02c058090160241080b01602c0580b01200c0480a2ae02c0582101201c0d81f01202c0f82106e01c0380904a02a3180b01602c0580b00202c0580b00202c0580101602c068030160241280101619c0580b016024058010145540580900202c0080b0ccd14008010021ec00813002004001570020040080d00e00417801026004178010020040f80100202c0080103e0041780102a0043380b0d20340880103e004008002aa02c1880d002000a980b01a034064e701602c0580b0160840580b01601c0180901604c0580b01602c0a80b0160240580904202c0580b01602c04803012028a980700e07c03807012094053b3002004008010020040081f00204c0080100e00c008010020040081f00204c0081f00202c008010020040a8010ce0040086701600c0081f00207c0081f00202c0380703201c0780704201a52 = true := by decide +kernel
theorem c192 : R 192 8 0x1002004008010020040081f0020040d80100207c0080100202c00801002004008010020040090f0120040080a5820040a8010260040080100200400801002014048010260040d80501e0040a8010020040a80100200405801002000b280100202c0480100202c0a80900a011ef8010020040080103e0040080102607c1b80100201c018002e20040080102a0040080b002004008010005bc0080101600c038070020540080b04201c0d80700cfd4008010020040081300204c00801002004028090020040081300204c00801002004058010020040f81f0020042180b0120040a80102a07c1b80102a0040980b04a0240d80100202c048050092ec0080100200400801002064008010020040080d0060040084300203406801002029088010020040080100200400819002004008010020040080103e0040085d0020040f80101600c0080103e0040080103e0040680d0020040580c70e0040080100204c008010005b400801002034038002d45a0b380100224c00801000594008010160040016303e0dc008012b60540080a2c20340081f03e004008002be02c0680d01a034064a5002004008010020040080100200400801002004008010260040085d0020040a80101a00c00801086004008002be0040080b01a02400801016031ce = true := by decide +kernel
theorem c200 : R 200 8 0x801002004008010ba004098002f60040080101a01c0082f0020040f8010360040082f002004058010020540082f002054008010005e40580d0020540085d0161a40681b002000ae80b0d20340680c9ce004008010020040080102a0040980102a00401805002054008010020040a8010260040081301600400801002054008130020540080b00a0040a8010ba0040015b0160140182700603c018250053440080100200400801002064008010020040080100202c02801002004008010020bc00801016031348010020040980102600409801026004098010020040280900204c0081300204c0081300200400801016004008150020bc0081500204c05825012044008150020bc0081500204c0582501206c0080102602c048050095540981302604c0f8370260540980f02204c0981f02a0540980f02a054178150260940881503e0dc1081b01e03960801002004008010020040080100200400801002004008130020042e801002000bb801002000ba80b00e00c1380d0120040080a65e0040080100207c0080102607c0080108601c328030020040081f0020540081f0020040080b002004098010ba0040016d0020040580300207c0081f03e0dc0081500207c0582100e03c0d8790020540080b04201c03806ad60040080100207c00801002004008010021ec008010005c400801002174008011260040580100204c0080104e0040080104e004008002e602c0380304e0340480100202a1b = true := by decide +kernel
theorem c208 : R 208 8 0x100200400801002004008130020040d80100204c0080100202c00801002004008010020040080501200400183002004058006320040080100210c00801002004218010020240580108610c5d80100210c218010020040480100210c2180100210c0080100202c0e8010020040480b002000c080b02e02c0580a8c60140280500a0340280300a00c138050060940281100a09c028db00a00c0280300a00c1280502600c0680300a00c02811006094028130060340680503a00c1280d05e00c0182700603c018149760040080100200400801002000c680100200400801002004008010260040085d002004098010160240080103e0040680d0020040f80100202c068007660040080100204c0080100062c0080100203403800310618c28010020bc0080100060c0080030202c0080105e04c1b80100207c098010145fc0680103e07c0080d01a0040015f0160340680c97602c0582b0160040580b01602c0580101602c0580b006004058090160040517b01602c0480300a0740580904a0040585d0160019780b01602c0580b01602c0580300a02c1280b01602c0580b01202c0482501604c0580b01602c0480501602c048050120940517d00600c04825016051d980b01602c0580b01602c0580300a024058130160540580b01602c0581701202c0482501602c0580300a0540580b0120140480a2f200c0180902e029d9 = true := by decide +kernel
theorem c216 : R 216 8 0x10020040080100200400819002004008010020040080b00a004008010020040080100058c0580c4d2004008010020040f8010260040f801026004008070060040080103e0040a80103e0040a80100202c008010260041780102a000b180100210c058030020540081f0160840381b0020540081f0160840380f00e01a9f81302604c0981f0260540980f02204c0981f02a0540980f022050b18150266b41281102a07c1081b01e03955801002004008130260040080100210c0280900204c0081300204c008010020040080b0020040980102604c1b80102a000cc80102a0040980b04a024108110e60040080100202c0480100202c048050093f4008010020040082b0020040080100200400801002054008010020540080032e0340180100062c008010006540080101600405801002000c980b00a024183df00204c0080102600409801002004008010020140480100204c0082f0020040084302602c008010260040980102a0041380102a0042181317602c128090220040082f002004058150120040080b0120140251300200400813002004008130260dc0080100200402809002004098003220040080108602c00801002174028270120040081f04e0b40081300210c0582501209400801016024028048f200400801002004008010260040082f002004001910020040080100200400815002004338db0060040080100063c00801016004008010020bc05805012059ef = true := by decide +kernel
theorem c224 : R 224 8 0x40080100e000db80900204c0080100e000da80101a0040380900e01c0680500603c0480700a0140380700e0240b80500a01c0380700e019b880105e004078010f60040982f06e00400800366004008010060140082f0020bc0082f0020bc07801032000ce80b032004078010260041780103e0041782705a0040a8010ce02c108050aa0443980100200400189016014008002d602c01803005814001b100203c0080105e0040080035e0040080100e00c0081900214c0586900603c0082f0020040082f002004058031020040780f002000c380b00e0040016901601c0380689a0bc071ac35603c0c1a901e0640781901e0bc1782f01c69c0c1a5032038d182f05e060c61850d209c0c8182ce0640c819030c64001a1002004008010020040080100200c028010360bc168010020bc0f801002000b280b0020041782f00200417801002004058010020040586700a0040018301600c0180289a004008010020040080100067c0080103600400893002004008002ca03400801000674008010020040080b0020040580900200400800302001c3801002004008010020040c801002004008010020040a80b00a0040080100207c008010020bc008012b6004008002c60340580c65e02c0580b016028cd80b01602c068070123f4058130161a40580b01619c0580b01202c0482101604c0580b016028bf80901a09c048250160bc0580a2c20240681d0120840582f01a0340482501620273 = true := by decide +kernel
theorem c232 : R 232 8 0x100200400801002004001ab002004008010020040080b012004008010020040f8010020040580301a204002ab0020040080105e0040081300200417801002004068010020040081500200400801002004078010020040080101602400801002001a28010020040082b0020040c801002004008010020040080b006004008010020040080101603400801016014061ca5ae0040080100204c00801002004061b900e000d91ae35200400893002004001c9002004058010020540080a3360340081f0020040018b0160340080038e02c061c501a0321b801002004001c3002004098010020740080100203400801002004098010020040080101e00400801002004058090020040080065e004008010020040080103200400801002004001c10020040080102a0040085f01601400801002004008010be004008010006fc0580901a229c3801002004001bd00200409801002004001bb0020040685f002004008010020040680100203c008010020040080b01200400801000d140680d0564240280d0546e40680701a00c0381900a0340180b00200c0680d00a02c068fd01a014088030060340580d01a02c0680d016031b8 = true := by decide +kernel
theorem c240 : R 240 8 0x40080100200400801026004008010260040081b00200405801002004008003b600400801002004001d90020040580b01205c0032f0020040081300204c00801026004008010020140480102600409801026004008010020042180b0020040a80105e0040a80102602c128090220040082f00204c0080b04a02400801016024028049a2004008010260040081300204c008010020040280900200409801026004098010020040080b00200400893002004218130160940480102a0040f82705a0040a80108604c5d80b04a0240880100202c048050094a4008010020040081f0020040f80102600400807006004008010020540081f00204c00801016004008010020540082f002004058030020040f80b00e0040a80103e02c1080703601c0348f0020040080100204c008130020040080108601404801002004098010260040080100210c0580100204c008130020040f81f00204c0080b0120040a80103e01413809036004098010160240280503939c008003ae00400813002000ea801002000e9801002004068010020040080100204c008010020340080101e004008010020040080b01200400801000ecc0080102600400801056004001b1002004008010020040080b01a004008010007440080100202c0380c39e00400801000c0c008010020040a80100204c0080101a424038010f60040d8010ba004008010020040580100204c0082f00207c001c3002054001cd0163f4068470221cc008010020040580d0020040580d01a03268 = true := by decide +kernel
theorem c248 : R 248 8 0x80900204c0480102600400801002024008130020140080901202402803012014048050120240480b016021558010020040080100204c008003ce004008010020040080100200400815002000f580100202c03803102004008010160140481665e004008010020040081303e004008063d200c001e50020040081503e0040080b0020040080100078c0080101600c0080103e07c1b80100207c0580701e0040a8010160840380f00e01a4780700e030f480700a01c0780700601c0280500a02c008023c202c0180701601c0180700e01c0281b01601c1080700a06c0380b00cd14008010020040180103e0040180103e0240181100e0040180301200c0880300e0240480900877c02803006014018030060241280268a000f3801002004178003ca0040080105e004008050120040082f0020041782f002000c880b0d20240080105e06c0080105e0b8ee80100222c0580905e004001710160240080101602417805009344008010021ec00813002004001e3002004001e03be0041782e3ba0040980105e0bc0080100207c008010160040081f0020bc0081500219c0586909e0440081f0020040018f01613c008002de02c2715029944c0080102a004008010020540080100a03c048010260040a8010260040d80103e0040a80102a0040a80b04a024088010020040a80100200405801002000d080100202c0480100202c0a80900a01268 = true := by decide +kernel
theorem c256 : R 256 8 0x8010020040081f00200415801002004001e5002004008011260040080105e0040580100200413801002054008003f2004008003ea02c0380304e0040580100202c028083ed1340080100209c0081300200400827002054008010060140082f01c774008150020040082f0360040d80100202c008010260041780102a0041380b0420140880103e0041780100209c0580500207c0082701609c0180f00600ac081502a0740a81f02a07c0a80f0220b8d381b03e0540f81501e0440f82f03e0741381103e07c1682103603c072c10020040081300204c008010020040081300210c0280900204c008130020040080100204c008430160040081300204c0081500209c0280f012044008011260040980108602c0a80900204c001730160240281100a042aa84308610c218430847d42181102e10c218430861544081102e10c218123e60440b81310224c0b96f02e14c122c10020040980100204c008010020040280900204c0081300204c0081300207c0081b002054008130160940481100204c008010020040080b0020040080100202c0480100202c0480500923c00801002000f680100207c0080100207c008010360040080b00200400801002004001f1002004008010160040080b00a020f732f00a014021ed00a0240280700a00c0280300a02c018250020140a80500a02c0080b01202c048050160114a = true := by decide +kernel
theorem c264 : R 264 8 0x10020040080100207c0081300207c00813002004038650060040080103e0040a80103e0040a80100202c0080102a000dd80102a0041780100202c0180102a0040f80b04201c0d80102a0040f80b04201c0d80700d4fc0981302604c0f81302a04c0785102204c0981f02a0540980f02a050fe8150260940881503e0840d80f01caac0981302604c0f81302a04c0781102604c0f81502a04c0781502a17c0a81304a0440a81f04206c0780e52a0a8f680c3d201c0680701e0340380d00e0340380d0546e40682b01a0ac1580705601c0681901a0343280d01a0343282701a0343280d01a1941380d01a194138d701a1940680d0191e4008010020040081f00204c0081f00204c0080100e194018010020040f80102a0040f80102a0040080b0020040a80036a0040a80105e0040080b0060040a80103e02c1080701e06c0081500207c0582100e03c0d87900e01ac081302604c0981f0260540980f0a20440981303e0540a81301e0540a1fb02a04c1281102a07c1081b0f203c072c10020040080102604c00801002004028090020040981300079c0080100202c0080100204c098370020044980100204c058250120840080103e004008430160241080100202c0480500923c098130260dc0981f0260540980f02204c0981f02a0540980f022054178150260dc1281102a07c1081b01e03960 = true := by decide +kernel
theorem c272 : R 272 8 0x40080100217400813002414008010020040080d00e0043d80103600417801002004008010160040081f0020bc0081500065c058fd01a0440081f00200400195016034008010160340680c94a004008010020040f8010260040081300207c008070ca00c0080100207c0081500207c0080103e0040580100204c00197002000e380100064c0580300207c0f83700207c0381900e06c0081f02a0040582100e01c0355500a0140280500e1940180504a03c0180500a0140180500603c0280301e0141280300a00c018030087140180f00a11c0180500603c0380700e00c0d80500606c0281a8420941283104a084c082501e0940d8243ec7bc1082501e0940d82503a094071cb0360c40787904206c1081b034b04008010020040980102600409801002004008050120040980100204c00813002004008010160040080103a0040080b0120040a8003860040a80102602c128090220040080b0120140248f02604c0981303e04c0a81301e0440981303e0540a81301e0540a1c102a04c1281102a07c1081b01e0394a8010020040080103e0040980103e0040980100201c018010020040f80102a0040f80102a0040080b002004098010be0040a80037e0040080b0060040a80103e02c108070360040a80103e02c1080701e01c0352902604c0981303e04c0a81301e0440981303e0540a81301e0540a1ff02a04c1281102a07c1081b01e0394a = true := by decide +kernel
theorem c280 : R 280 8 0x8010260040980102600400801026004008010020140480102604c1b8010260040f8010360040a80102602c1380102a00409813002004001db0020040980b0020040080100202c0480100202c048050093f40080100200400801002004008010020040080100202c048010020040f80100202c0180c406001348010020042e801026004008004020040080101a01c0082f00206c00893002004001d90020040580100204c0082f0020540085d0148140681100207c0080100202c068010005dc0580d01a0325d8010020040980102600400813002004008130020140480102600409801026004008010020042180b002004098010260040a8010ba014138090220040080102600405809002000ba80b012014024d101602c0580b01605c108070160240580b01602c1080b0160940582500e02c0480b01602c0380b01202c0480301202c0481b00480c0481101609404806792004008010020ac00801002004008010020040080120a00400800402004008150020042e80100202c0380304e0040580100202c02809060dc40081500204c00815002004008010020540080100a03c048010260040d80102a07c1b80102a0040a80102a02c0780102a004001f10020540f8010020040a80b002004001c900200405809002004058150120140253f002004008010020ac0080100200400801002004001d1002004058030020040080103e0040080b0020040580501a11976 = true := by decide +kernel
theorem c288 : R 288 8 0x80300600c0480302200c028090120240180500a0140182700601c038050088340380500600c0180300603c0180904a0140131900e0340480d01a00c0280301e0240680500e00c0480d01a0340680d00e0341180d01205c068050220340280500e0340680701a031a28010260040980100204c0081300200400801002014048010260040980103e0040d80102a0040980b04a0040880102600400801002004058010020040080102602c0480100202c048050092940081500204c0080102a0040080102a00400801006014008130020540081300206c0081500205405827002044008010020540080100202c008010020bc008010160140080102a02c1280300600a688010020040980102604c0081300204c098370020040080100a0240081300204c0081300204c0080100200405801002054001d500205400813016094048110020540020b00205400813016094048210221cc0080101602402804b2e04c098130260dc0f81302a04c0781102604c0f81502a04c078150288240a81304a0443981503e0840d80f01cb04008010020040081f00204c0f80103e0040981f06e004008070ca00c0080100207c0081500207c0081500200405801002054001d30020540082f002004058030020540081f0160840381b0020540081f0160840380f0361e403806b5a04c0981302607c0983702a04c0785102204c0981f02a0540980f02a051038150260940881503e0840d87901e0396b = true := by decide +kernel
theorem c296 : R 296 8 0x101a01c0480d01a01c0080100a00c0780300a354038030020340621901a0340080d01a0340680902200c0480701a08c0680500a0340680d00e0340680c7920040080301200c03805012221088890160088f80300600c0480302200c028010020240480300a0010a8070060040280304e01c0121700e0140180300a00c0180f00600c0131901a0040680901201c0080101a224042150060240081f01a0342e80101a0310780101a01c0580901a0340680700e0340685d0120340280d018e1c0280500a09c0281301a01401805006014018050360143d80502a0344480300a00c0280300a00c0980d0ba00c138190060340180d01a0140180300600c0182700502c0280500a0140980d00a00c1380500601401805022011098050188440180502200c0280300a0440180c41e00c1381f06e0140182702a0140180f04200c0680301a0340280301e00c0780301e00a6880d00e0240680d00e0040080500603c0180500e00c0080d01883c0080d01a0340680d01a00c0880d00a01c0682301a0140280d00e0340680d01a031d98090120240480b012024018090120140d80b01205c048050220240480901202c0480500a02c0480b00602955 = true := by decide +kernel
theorem c304 : R 304 8 0x40680100a0240680501a00c0080500e00111803016350b08a900e0342e8070260340380c44e01c0680701a01c5084f05e149128070360342f84f09e01c4780c4460340388101a17c0a83701a174068530d20340680d0188640680d01a0310780d01a0345080c9ce0340280d00201c0622101a00c0381900a034018010020310f80d00603c068010060540080d0be0340680502200c0180d0020040685f01a0340080101a17c0680d01a0340644d01a0040680901a01c0080100a00c0780901a014048010220340685d0020340080d01a0340280d01a0240280501a0340680c63202c0580b01602c0080b00202c0581701602c058010020040582101602c0580b0120c40080b0160040580a4360046a80b0023540580904a004018007660240480903a02409809012034048050120140482101204c0481b0120740484f012014048050120340f80d0ba0140e82700a0340280900a0240280d01a0240281d00908404809012024098090120340480501201404825010874048090360242780900a0210d8050120840481d0260dc048050188640281b02a0240281b04a014068050360240d80501a034048050360126880d0020340280501a01c0080100a30c068031aa00c028010260340685d002034062190020340380b0060340680d0be014068050120340680700e031d9 = true := by decide +kernel
theorem c312 : R 312 8 0x20240480900202c008090260040481b0060240280900a0240080101202400809002224048050120213f80300200c01809006044028010020240480900213c0080300a0040a80500609c018070088b40180500600c0180904a00c0131901a0240682b00e0040080500603c0480d00a0240081101a0342f80101a0040680101a01c0380501a0340480500a0340680c6320040080700217404801026004008070020bc0080d00201c0680700e0342e80900e0311580700e01c0280301e0240380500a01c0380701205c0280500e01c0380700d084068070188ac0480d0548a4038010020140180f00601403803002034062270020340080d01a0340280701a08c0680501a01c0680d00e0340680c73a0341580701a0ac3480901a0a91480d00a00c0780901a014038030120340680700e0140680701a3640680902e0140280d00e0340680701a01c0639d00a0140280500a0240281100a0140480100a03c0080501e01c028030120140180500a00c0780900a044048010260140282700213c008050060140484f0060240281100a0140280301e0240481700a01c0480500a01402804b020140780501e0140280f00e0140180f00a00c0280301e0140880504e0140780303200c29803032014078030320140780709e00c028110060140180f00a0440380300601c078070a60140d80300603c0180f00603c0180f00603acb = true := by decide +kernel
theorem c320 : R 320 8 0x40280500a0140982701a014018050060d4028110088e40280c46e00c028110060140180502200c062270060540280301e0840180d0060340680500600c1380300609c0782d00603c0148f0020040087b00204c17837002004002390020040080300a004178010020040880f0020040581900a044008130020bc0081f0020bc1382d002054008670160840281102a0040080100202c0280100084c0580300600aaa8c300a224002371420040282f00201c0d80300e00c6180d00a004008070060140280109e0044480301484401803140bb40280500a01400805012004029450020140a80d18600c048050220140182700a0040080900a0240180900088c028010260140280b1aa01402805008ecc0881103a0440c81101e0440782d0220711a23302203c0880f0220991080f03a09c0887301e0640c81b0f203c0782c5da014028010120111a80500e0140280301e0140080302a00402813006014028050020040281300200402813012004008050260240280500a011c380700e0140380f00200c0323300e014028050020040381f0048c40080100e07c018070020040381f00e00c038010060540380645e01c0380503601c0380700cfd40981302604c0f81302a04c0781102604c0f81502a04c0781502887c0a81304a0443981503e0840d87901e03960 = true := by decide +kernel
theorem c328 : R 328 8 0x2024048090120740680900a024028290120840481301206c0481d01090c04805012014048090260240e80503e0312280502a0240e80504a0241081100a0340280900a0240280d01a0240281d0093440680101203415807002004062412320240180101a0311380500207c0680d0ba004068070160340280d01a01c0380501a0140680d01a0241880c73a004008010260040982f06e0040080100200400805012004008110020bc0080100202c1380905e0040980103a0040a80105e09c1680102a0040980b04a024178150020040080043a02c0480100202c048050094a1218004824640484f03a08c0080905e004278090d20240480300a0040f84f00a0040a80d09e17c0084f00e02c0284f09e01c0321500a594068770120c4113df0120240480900202c0080847e0040481b0120240e8091520240480503a0240080101202404805016001118010120240580b01086c04809010e1c0280500a00402809002004048090020143d80100a06c018c30060240281b0060140180900a06c008a90020140280b00a0140280468a0140280d00a00c028110060140183500a06c0287b00a05406889006014018050060140181301a1740181f00a09c0181500a09c0182100a06c0880301a00c0680d00a00c0180300600c1380297603400805006034038010020340123d00600c0080d0060040980d0188ec0080d00e02c0180d0060340680d00a0740680700e03197 = true := by decide +kernel
theorem c336 : R 336 8 0x40480901202404259012024048030120140480900a06c0580902e024048090160140580901202c0180b012021608030060240181100e014008010120240480109e004018050020540280304e004018050060112780300a00c0180301209401319002004008010060040f8010060040f8090060440380100601c0180300c94c018090060440180300602404809008934028030060140180300602412802792024048004ae004068044aa01c028070144240180300494c04803006019288050020040480901200c028004820040180100a00c1380700492c0380500600c0880300600c0280300603c01803004ecc0180300600c0325100602401811006024048090060140280500609c038050060112480700a00c0180300a00c0180301e00c04825006009b824e49a2240424a49208c0080100a13c0780901a00c028070060240081301a13c2f80109e0042723045a00c0680511201c068530ee0240b80509e01c3b21700e1dc1120d22c91a318090120240080b0020040480b0020240980101206c0480923201c0280900a02c048210022a40080901202c0480901202181 = true := by decide +kernel
theorem c344 : R 344 8 0x8090120240480901202405801012044008090360240481101200c048050120240281d0160240b80100202404809012024058010120011e80501202405803016024044210120240481d0120440480901a0240280900a074048210120440481b012074042570120140480503a024108090260240e80503e0311d80501e0240e8050360940280d00a0240281b0120c40280d01a08c0483100a0740281cb020340380d012034068070020040280901a014038030120040880d0188ec0080d0020340680d0120340280d00e0341180d01205c0280701a0340380d01a031ef803006034018070060440f80700601c0c86501896c0325300601c0181100e00c0380300e0311580701a01c0680d00609c0380f00e01c0c80703601c0381900e01c0c81b0f201c0381891e00c0182a4b20192880300e00c0880700601c0180705601c0182900e03c0183500e1940180304e0640382a45201c158070560ac0180701e01c0380706a06c0380706a01c038350363140380697602404805016004048130020240d80301201404805012004008090120040480109e0040480b0120213f80900204c048010260040080100200400805002024028090120212d8090120240180900a024028090120240580b010bb12d2590020040180301201c0280846e00444803006028b0 = true := by decide +kernel
theorem c352 : R 352 8 0x1012024048090160240485f0120240026f0120040580b0020240480900e0240580300e024028110160213080300c9b40480901202c04269012021ce80b01602c0580b08e02c0b80a4d602c0b8070160240580b01602c1082f0160840582f05e2ec0582f00e02c0480b016094058310160940582f0121dc0480b01203c0385501204405261012044038550120440526901201ab581702e05c0b26702e03c0b81102e05c0b82f1760bc0781702205c1282f02219c0881701e15408265022039558090120240480901200c028050220240b80501205c04809012024018110120140880902e01404817012024028050360140880902e0140880900a019318050360213080501200c0780301e00c078029ce02c048090120240580901202405817012024048090160143b80900a1a40580902e024028110120240480900a0740580501202c0482101213c0639d0160140480500a0140480501201405825012014048090120243b80500897c0480503a0140280500a0140182701200c0680900a01434805008e1c0580b01602c0581701605c0580b00a02c0480b01602c0581702e02c058050160240584301605c0581701602c108090120240580501e0240e80900e1540480b012012108010020040081300204c008130020040080100a02400813002004098010260040080100202c008010020040080b04a0241080102a0012e80102a0040980b04a024108110020040580900a0125d = true := by decide +kernel
theorem c360 : R 360 8 0x20140080900a0140280900a01149801002014008150020cc0180900204c008045160140181100a0140280900a074028030060140180f0120314380500a06c028050090840380101201c038030020040280c5220040180051e01c06805000a340080651601c018070060440380500e01c0281d00a0140380700e00942807004a040380700d02c0280500e01c0580b00e01c0380300e02c03803008a240588650e02c0180f00e0140e80300e0140e80300a02c0380705e01c0328500e01c04387012024048090120240180500a0240281101205c04809010a0c048030220240a8050120440481702a0240480500a06c0280900a0440481700a019408050120140880905e044708030060140880301e0441f8050220140856b0120240480b0120013b8090120240080b002024048084fe01c0480b006024058084d6014018064fa0140480900a044058084f60240435b012024048090220240480300a03c0280901202404809006044048050120240b81101202402805036014048050220240b81107e0140327300a0240281101211c0896700600c0281100a044082789a2004008004ee0040080105e00400801002014048010020bc0080105e0040082f002004058090020041782f0020013780b0120bc348bb002004178144ea004008550120bc34801002014024a500a0140280500e00c018050060140127300a0140280711e1793880500623c178050060140286705e00c2785300601401805006014038070060093680303a00c4780300498a26 = true := by decide +kernel
theorem c368 : R 368 8 0x10120240480901202c042ab0120240480901202c0482101202404808550a9c0580900a014028090120140880b0120814d80901202c0482101201c0482079202c0580b01602c0580b01602c0580b01602c0582501602c0b80b0160294b80910e02c0580b016024048090120294c80a60600c012a45460195080300e00c0329f00601c0180700601c4580305e01c2a88100e00c3380700601c3b29d00e00c03876534a640385505e3840380700e0bc0388101e01c038070aa01c0328497602c0580b01602c1080b01602c0b8070160240580b01602c1880b04a02c1082500e02c0480b02602c0529701602c188090ee0240580b0420841f80b01201c1780900e0740482502202c048069760040080100207c008010020040080100207c00801002004008010f60040028f00202c0380100204c0080102a0040080102a0040080052a01c06801008a0c008010020040044d00205400813002004008010020040080100a0240081300204c0081300204c0281501e0040080100204c008010160040080051a0040080b012004008050020540580484200400801002224008330122214580700a024032890120340618d00a0040280900a0140480500a3f4048010260040080111200c0080100a0244480500a0440480503a00c0280901a21c0280500a011a2 = true := by decide +kernel
theorem c376 : R 376 8 0x10120040480901202c048005960040080900204c0480903a0242780100202c042c90120240884f0120240480b0120c40480900a0240281d01602405809042024068090120c40446300e0040480700e00c0080100a031638010060342f80701a014002c500200c032c309e01c018070120440180900e01c0281d00a01403807006154038070049b40380700e08c0346301602c0580b01602c0580b01602c0580b01602c0480b0160940580b04a02c0580b05e0243b80901602404809014a940530301602c0580b02e02c0581701602c1080b00e02c0480b01602c0580b01605c0580a57602c0580b01602c0580b0160295a2b101602404809014a8c053b301602c0580b01602c0b8070160240580b01602c1082101602c128070160240580b01602c052c1040afc042af01202c0480701202c0480657a02405821012019fa2bb00a0140380b00e01c0380700601c0380b00cae401804564ab40488700e29c0180700a0740480301e01c0281d0060140380653e0240380705e01c0480900cfd40580b014adc0580b014ad40580a56602c0480b0160bc0582f01602c1280b0620943b80b01202c0583105e1cc058090eca740480a52e02c108210160243b80855202c0487701202c108085112ec4380a562024042ae55a00c0580301a00c018770060140582f01200c0e80b0ee1d94e80910e014038270121dc0180854e01c02867012014048770eca19e4 = true := by decide +kernel
theorem c384 : R 384 8 0x2d5006004008010020196980500a01c0280500ca6c0380300e018d18010020140080100202444807006024042990084d40486901204c048090120240380900a024022d101205c048130120bc0486905e3840486900e17c0482f00a054042cf012084098090120142780501201408809062014038050120140d80905e1a47080500e014088070aa0140880459970c0480901204c048130120240180900a02402811012024098090260240481d00a0140280900a0240481301204c0281500a0540281501205c098bb01205c0880501a17c0280900a024188050060142f80300a04402810aaa004008010260040080102604c1b8010020040080501200400813002004098132ba0040080100202c048010021ec028270120040081f02a0dc0081300210c0482503a004008044de004028170093440080100200400801002004008130020040980100204c00801002004028010020040080100201404801000b14008010120040080a68a02c0580b01602c0580b01605c0380b01202c0a80b01602c0b84317602c0582508602c0380b0120840b80b01602c052c90123540480b08a0240380904202c0b80900cb0c0480b04a024034a50120040480901202405809012044048010260040080900204c0484f00200404803112024028690160240b80501202c0480b010a5c0480d012021ce = true := by decide +kernel
theorem c392 : R 392 8 0x8070022240280900e00c0080100a0347e80900204c038010f601c0680100201c0488900e3640380301201c0180700a01c038045a201c0281d00e01c032a100e01c0380686e01c002f101201c01801002014062ed00200c002e900e034028065de004032db00e01c0180500e01c0281d00a01c03807004a7c038070049cc0380700cf240380115201c0480702201c0380700a0317580900e014018010122a40380d00a01c038045a201c0281d00a0140380700e01c2a80700e0093980700e019e480500a0147e80502617c1b80d00a00976805006014012eb00a0440281300a0542f95d00613c018050060140180f00a0440681301a17c0181900a17c0a8370060540290900a0440a80d01a00c062c701a14c0688b006009488030be2d93880301e00c07803115974008010021ec008010020bc002e90020040080d00e0040082f002004178010020040080b00e0040087b01a0bc848e10020040a80105e004008805ccb94068810be0040028f01a0bc5b80101a032688005c60040080100200400801002004018050020040081305e0dc0080105e07c00801000a340182f16e0040082f00200400801016004008010060bc008130020016280b00623c0580291e01c0080701201c01801002014062e101200409807000b7c0380d00a001468070160216c80300a01c0380459e0140280500e0196180700e00c0380676621c00889010b716d8a900e01427853012004098010060041784f0020bc2784f006004178005b213c0281111213c0286901a0140e2d301a01c2980d09e0343b84e538a2c278070a60340687722cb5a73 = true := by decide +kernel
theorem c400 : R 400 8 0x80500201404805022014022f900a01402805012014048090020245480500a014028110120140e80500a00c0280900a074068ef00a0140281b00a014023c900a1ec0281311e0dc0280500e014012f700a00c0280300a0140980511e0545d80302600c29803032014348151d600c0a8052160140d81500613c018050060140181900a0740180700601c0385300e00c0129300609c0182700600ad68050020140480500a0240280519e0240081300a0040a80100221c0180900204c0280b010b64028050220140280500a014018030123540280500a011d980902202409809022024048090060240280900a0440481701204c0481301204c048330060cc0481500a054048110120217a805008bcc028090220140880902e0116a8050120140e8085560140180502200c138050220140858100a00402809008bd4028090020040280102a0144b8010020140080900a0696980500a0240280500a014048045520140280d00a01402805036011ce80300200c01805004bcc018050060040083300e0140081500200c00805006039698030060140180c54e00c0280300600c0780300600c0180301e009d98010020140080100202427807006024042a50084d40380100e02403807006004442f115201400801000b7404808546010dc = true := by decide +kernel
theorem c408 : R 408 8 0x10020440081305e0dc00801002004008010020040280900204c0082f0263840081300204c008150020bc0a8eb00205400811012084098010020040080100202c3380906200400801000b2c0580905e0040080505e00402804b020240080901202405809000c0c04801026024008130020240081301221c008090160116c805012014048090120140280b01602164809012021c38090120240480901201c048050120118080902e024048130121a40486900e1a404805012024108130120240280d00a024028110120c40280700a0240281b0120c43487300a01c0281100e15402811008bfa89805012014028030120140287b0120040980100a0040a80110e00c04801026004028090020244380500a0140280500a00c01805008d140280100a014048050120140287b01200409801002004448030020040280900a0140780911200c0280500a014028110120140e80300a0240688700a014028047ea0140080502a0140280f00a00c0180500603c048050020140a80500a0140180f00a014012f90120140080106600c04801026004022dd00a0140480656201402805022014028048c601c0080100200419801010bf4048025f60195780d012018bb8050020240280500a03c0280900a0117b801002014008150020cc0180900a06c008045b60140280900a074028050060140180f0120315680500a0140d80500a01205 = true := by decide +kernel
theorem c416 : R 416 8 0x10020040a801002004008150020040280f01200409801026004098010260040f80102a0040a80102a014078090260040080100204c00801016004008005c60040080b01200400805002054058049a2004008010020040080100204c0080100204c008010260040080100a0040080061a004008090020040030b0020040580b0120bc008006b6004008010260040081300204c008010020040280900200409801026004098010020040080b012004002df002004218130160940480102a0040f81506e0040a80108604c5d80b04a0240e801002014008050094a404809012014058090020440480102600404801026004048870020040480b002014438050120140480901201402809010c0c04801012024048090160240081101200409801002024008130120cc00801012024048090360240480461201404809008c040580902e0140480b01202c042b70120340480889a024008090260240481b0120240280900a06c0580900202409809010c1c04809008c14058010020240081301225c00801010b74048090160240480b010ad4048070120221b3070020040080106621c042db00a224038051120195980d012218d18090020240480902202404305012024048090120240580100a2a4028090120118080b0120c40480900a024058090620240480b01211c0480d012021d9 = true := by decide +kernel
theorem c424 : R 424 8 0x20240a809026024048110120240180501e014048050220240481301204c0481301204c0181103e0dc0481500a0540481500a044078090120140281b00a0240280900a01977805012014042b900600c02811006044028050216040481101202404811006024088050120240480901200c048050120240b81301202182805008be4028090220140880900a2a40280900a0240280300a0440180500a0421080100200400813026004008010020140480100204c09317002004098010020040080b012004008130260dc0080062a00400813016094048210020040f80100210c0482103a004008044ee004028049ce004008010020040f8010020040080100207c008010020043d801000ba4008010021ec0080b00e0040080102a00400815002001898010020018880701a004008010020040280c8c60040080102a004098010020040a8010260040080300a0040980102a0040080102a0040980100202c008010260041780102a0040a80302a03c0081500207c0082f0020040a80b01a0040a80102a00c0a8b64ea0040a80b0056040981302604c0f81502a04c0781102604c0a81502a04c1281303e0bc0a81316c9d40981503e0dc1081904a03960801002004098010260040080100200409801086014048010260040980100204c0080100204c008430160240081300204c0081500205402825012044008005ce0040980108602c048010260014a805002014088050215542184308610c2184262210c0881708610c218431c20444081102e10c2181261e0440b813100b940b83116e15160 = true := by decide +kernel
theorem c432 : R 432 8 0x80700a0140080300e02c0280300e01c018070160140680d01a0340480d00200c0f80701201c0d80700a06c0380665601c0180900e00c0780700202c0080700cfd40580701201c0280701e01c0380701200c0180d00a0340180d00cca40380700207c0380b01202c0380664e01c0380700cc918c80500a0140280700a00c028110060140180500a0140380300603c0280300a00c0280301a00c0281d0060840280300a00c0332300e0140380500603c0780301e03a0580102a004098010020040080102a0040080100606402801026004098010260040980102a0040a80301e0040980100200400813002004058010020041780100202c038010020540180102a02c014d1012004048090120240480b0120040880900204c04801026024008130120040980906600400809012024022fd00a0240480464202c04817012024022fb00a0240480503a02c0483101202c042c101203404808a520240d8090260240480901201c048050120140d80904a0218f8090260240d81262e0240d80712e0218680502a0240d8090120118e8050120118d809062014038050120140d8090420695f80500e0113f8070460140d8050356040380100e024038070060040080501a23c0480102601c0031500e03402800616004038085fa01c0180900e01403807008c640380503a0140380700caf4038070049f40380700d18c0180101200c018050020040090100601c8080100e024018110020098380500603c0280300600c022f1018aec0280300600c1380300601408803006009e4 = true := by decide +kernel
theorem c440 : R 440 8 0x40380300a01c0780100e02c0180300e021a4807016019a180d0060140380f01a0240680700ccc40380900e06c0380300e0140e80300e011a58090060440380503601c0080b00201c0348f006014008030160140180300603c0180300600c038d90160140b80300600c0180a6760244380301200c01801016004018026320140280500a01c0280300a04c078370060140180f00a0140280669200c018050060140b80268200c0281d01cd1c018050060140180668a00c0380700a00c0a80300603c0780301e03a4780b02e02c0b80b01602c0580b0160140480901602c0b80b02e02c0b82107e02c0b80502e03c058170120440581701602c053430160140b80b02e0240581701602c0480904a02405809004cbc0480b00a0128980d00a01c0080d01601401803018d040680b0060340632d0060340480c67e0340281100600c0680d0120340684701a0340480d01a0040580101a031d9809012024048130120240880d0120140480503a0240433d01202404811018cec0280900a02412805018cb40281d02a0240281b01204c0280d00a03c048050360240d80501a0340480503a0725d80700a01c018070060140180f00601c0380300e00c0280d00e0340680d00e00c0780700e01c0d80700a05c0380308a01c0380700603c0380700e01c0380700cfd40180301a01c0380302601c018070060199c80300e00c03336668ccc0180666200c0380300e00997807018cb40380d01a0340680d00e38c0a80700e03c0381300e0199580701e01c07806008c8a68 = true := by decide +kernel
theorem c448 : R 448 8 0x8050060140480300e1bc03a1f01a56c0335f00e6ac038e300e6a8d180700601c0380300e009b280300e00c0380300cd8c0380d01a00c038066c201c038066be01c0280500e01c0380f00e01c0380f00e01c0335c70e00c0180d00e01c018066b600c0380300e00c0b807006019ac80300e00c2080700601c138026ae01c0680d01a0340680d00608c0381f03e01c038066a601c0d81f00e0440381f00e0440335497602c01805012014088050120140380700602c0b80300a10c0280b0120240386f00e0cc0615f00cd4c0382300ccac0382260601c0280300e00c0280301e00c0380700e00c0280d01a0340680700e06c0380700e00c0780700e01c0380700cb040280700601c0180500603c0180700601c0180d01a0340680d00e00c0780700e00c0380700a05c0380308a01c0380700e00c0780700c001b88050060040380b00e00c0180700e02c0180d00cd440680901a01c0480700601c0334f00601c0334d01201c0d80700a06c038010160040380670e0140280500a01c0280300a04c0180500a0140380300603c0280300a00c0780502e00c0680300a074018050060440281d0060199c80300e01c0d80503600c0a8030060940a80301e03a47 = true := by decide +kernel
theorem c456 : R 456 8 0x201c05803006004048050220140480700600c0180901200c0180704601c1980c2da019ad807046019bb807074b04048090160240b8090120240180900a02c04805012024048110060140580901201437804522010b58046ea01c1180466e0147132f00a024028050120140280500a0440280500a01402809012024028030de008b48026ca031b98030460099a803044b5c04809012024088030120140880900a02404809022014028050120140480300e0140481700a0240180500a00c0880f0de038b33706de08c1180e66603c713df00a0140280b01200c0280300602404805008db401931004a3c0189300cd6401893004cc4018924d20240580302e0240280b0120240280900a1bc0236b008a34021650061040282300a0891380b00a01c048030360140180500e0140b80701200c0180701a1b945833018da40620f01a08c0632d01a3895580301600c0480502202c0180901601c048030120240180300e1bc0383301858c0336100e08c0336700e0e955 = true := by decide +kernel
theorem c464 : R 464 8 0x202c0580b01601c0386f064e190a822680e247113500e0340480901a0140080d112021c38030060040080901a0740680d01a00c0080901a0340680500200c0680f01a021c280d00a00c0680f01a00c063b300a0140280501e0340280300a00c0280304e0140b80500a0344480300a00c0280304e0140b80301a00c028030320140281d04e00c0680301a0340d80503a00c0180304a0540182704d23c0580902e0240480900602c048090220140280b01201437804526011c180442600c2d80467a0147127f01202c25381064df90885a6763886e80500a0140281501a0140182700a00c0280300a05c0280502a031bf80300a04c0180500609c0280301a00c0a81f00a00c0f80500a0440a80301a00c0680d00a074018110060540181100609a5d80700600c0380500e01c0180700600c0337d01a0340680301a01c0081f00e01c0280100e01c1080700e01c0381b00e019bc31900e00c0380300e0140380700601c01803006019bd80d01a01c0680300601c0081f00e01c0081f00e01c0280100601c0880700e0840380700e01c0180700cde1fa = true := by decide +kernel
theorem c472 : R 472 8 0x20140280500a09c0380501e00c0281301e00c0282500603c0c80500a01c0180301e0140180500603c028170060340180503a00c0280302207c1680502200c0337700601c0381b00a06c0181500600c088250060940181100603acb8090020040480b0020240180101602c0080502602c0580500200c018046da0141e80452a010b980504601c118046960101c31900e0240480700a01c0080701201c01801012221c08030060240380700e01c0180502201c038a700e0140180700e08c01806632024048090120240480300a014048050220240b809012024048030220240280901205c088090120140281b00a0240281101205c028066d6014048050360241880300600c0781100a044084a501602c0580701602c0380b00a02c0580b006014088010121bc0417101208c04823010d240638b0123894a809012024048030120140880900a024048090060140280902e0140480500e014048050360240280300a00c0786f01e0cc1338f21a18c0734701e881d980b0060240381100a0140480700a0240480300e12c0383242c5bc0338d00e08c0334500e3892980500a0140280700a00c078050060140181900a05c0280500ce2c0180300a04c0180500603c1080271200c0280300a00c0f80502200c0380300e01c0281b00603c0780302200a31 = true := by decide +kernel
theorem c480 : R 480 8 0x80b00a01c04803036014018051e201c0581700602c0180300e0341e84f066031d280c4320341180c09a034112c100e00c0380700601c013a300601c0180300e00c033a100e0340680300e01c2980700e01c0f80700a0140380700e03c0380700e03c0380700ce79ce80300603403807006019ce80300e00c0380302e01c018070a600c0380308201c0139b00e09c0139901a0340380d01a0340680304601c0f81f00e01c0880703e01c0335300e0840f807022019cb4d100e01c0180701201c0180700600c0480703a01c068050060040080700e01c0385300a004038070120040280700e01c4f30300602c0580300602c0180b00e01c0580300600c0480709601c4b80c72a01c318066a20181f8070449fc058030120140480700600c02817006024048070de01c1980c2ee019c98070c6019a780704494c048030020140080300e004028150160140080300e0f4038330185d40382300e18c0334d00c0f134809012024048030120140480501204c048090060140280900a0240280700a0240280900a00c0280300a0140793701e0cc133911b218c0703b01e3f9d9 = true := by decide +kernel
theorem c488 : R 488 8 0x40180301200c048030060240280500a01c0380300e0140380300a00c0280300a00c0384b00c634063b900e08c0382300c16c0382268a01c0180700601c0380b00e00c0380300200c0380b00e0c40680d00e0340480300201c0f80701201c0880700e06c0080703e01c0380700e01c0380b002024038070bd0840380b012014088050120140380300602c0b8050160240180276e01cd7807066030c580673a01c1180676a01c112d70120240580902e024048090060240280b0120140580904a0240481101602c0481701602c0480527e01163804312011d98070460102b805044e1c0280900a0140480500a0140181100a0140280500e024038090120140183d00461c013a3018ec401823004154018225da024048090120440180900a044048050120240481100a0140280900a0240380700a0240b805010ebc0180500a0140880f27e038c23ac75608c1180e0a603c113f501202c018170120140480b0120240580500a0240283d008ea4022c500860c0184100a08c028224d20140080501600c0480328a02c0280b006094048030163c40080b0060f4013a7004b0c6a181004e6c018230041416b = true := by decide +kernel
theorem c496 : R 496 8 0x201c0280500e01c068d10160140685f00601c003c3002004018070160142784f0120040980300601c0480703601c0281b00e0140480900e06c0380701202c0480704201a1b8090120240480b0120240480901202c058090120240480701202c018070120140d80b01205c0180675202404809016024188070120240437101602c2180b01602c0580b01605c0380b01202c0580b08602c0b84301602c1280b00e02c0581508602c0580b014efc0487701202c0480701208405817012019d380904202c1280900d23c048090120240d809012034048050120140e80902e0240480903a0242780900a024028110120bc0480900a034028270120241881d00a0340280901205c0980501a0340780d1160140e81c94a02c0581701602c0580101602c1280b0160241280b0020249f808596021e080843a0241180508202411295002004008010020040080102a0040080102a004008011e20040583d014efc052c9014ef40521b01608c6a8405820240480901204c0480901a0240280900a0240b80901206c0481301213c04805010ef40281d012024098130120140680502a02404825026014068050220240980501a034043bb00a0440281c97601c0680500a0340680b0020146180d0023540380b00a0341380d01a0040080d0060040180d0120340d80d00a074068050120240681b01a03405801012031ef = true := by decide +kernel
theorem c504 : R 504 8 0x100602c0480502202c0180b00e00c0281700601c1e807066030cb80679e01c118060d601c1125301600c0480500a01c0180b02e00c0280b0120240383d00e0cc0619500cf340382300c1a4038224d201c018090020240280100601c0380100a054058050020240180276e00c0383d00e0cc0619300e08c0382300cf2c030666060340380500a0040380701a0140180700e00c0380b00a0340680d0120040e80300200c0f80701201c0d80700a06c0380676a0140480900e06c0380101202c0480704201a1b80b01602c0580b0160140580901602c0580b0160140580901610c0580b0120240480b01200c048050364fc0d95d038f240d82301e1040d82270e02c0580b00e02c0580701602c0580b0060140880101600c0493f0106440482301208c04065018f0c0482255600c048090060240280300a0140480700e0140180301202c0180709601c1980c78e01c8680721a01831807218b040580301201c088050060240280700602c0b80300a02c0480300e12c0383309c63c033c500e08c0306100e08960 = true := by decide +kernel
theorem c512 : R 512 8 0x20340180701a03405803006034008050160341880701a01c0680901a0440680311e0340680901a0040080d0120040680b0020240634500e01c0180700601c0180700601c0180713e034043db0060340680300600c0380700e07c0380672e01c0380700e01c0f80700cd540380700e01c2e3b300600c0680700e00c0380300cf640181700e00c0380300e27c0180700601c138027ae01c0180701a01c0680d02266c1680311e0342e80d00e01c0381100e06c038070be01c0880704201c033789a201c0380300e0240380100e00c0180900e0740380d00a00c0080100e01c0280100e01c038066c20240080500e01c033d46060140280500a01c0280301e0140980300a00c0780502e0140280700600c0780502200c0280301e0140b80301a00c0a80503a00c028030220140880303e019b380300e0840381b00a06c0181500603c0182502a00c0880301d6040280500a0140380500603c028130060140180f00a05c0280500e00c0180f00a0440180500603c028110060340181500a074018050060440281100607c0336700601c108070360140d80302a00c0780302200c0753f01602c0580b01602c0180b01202c2180b01602c1280b00602c0480b01602c0480701202c0480301202c0480303612c0d897038f4c0d85a0de1040d83a79200c0580301202c0180901601c0580301200c0480300e1bc03833018664033d100e18c0306d00e0e93f = true := by decide +kernel
theorem c520 : R 520 8 0x200c013f901a01c0380300e00c0380300e00c0385d00601c0180700601c1380305e1748180701a01c0680d01a0340880d08e01c0380700e01c0d81f00e01c0382103e01c0880713d1e40180301a00c03803006019fb80300e00c0380300600c018070ba00c0280501600c1080900a004008030120040180b0020240132f00600c0680700e00c298067ea00c0380300e1740180700601c3480305e01c018070060bc2990300e0342980701a0340680d0062040381f00e14c03807270fc9f88070aa14c038066b201c1081f00e01c4f51300600c0180300602c06803006019f780300e0040184100a01c1380b004f5c0180300200c04805016009f580900a00400803004e6c0480100602c00809004f7c053ed01605c0582f0160840580b01602c0180b01202c058170160940582f04202c0b80301e02c12809022029eb80b06202c1780b05e0bc8180b05e00c2a80b05e0240e80a7d602c058090ee02405809006024058090055ac0180301a01c0380300cfa40180700601c2e803042034018070a600c0380305e01c0180701a01c0680d01a0340e80310201c1382700e01c0339900e1542980700cd5c0382f05e01c0e80713d2e9f3821062084188207ca0840e8210620bc1790305e1541781c7c60c41881d116074188670aa0741881c6f4aac0680d00e01c063e101a0240680100e00c063df0060240681d01a0340680d00a0340780d0020040680700e0342f8050020340380701a17c0480100a0340685d00a01c0880d00cf723c = true := by decide +kernel
theorem c528 : R 528 8 0x40180300e00c038070a600c0680300e01c2e80b00605c0380701a01c0640b00e01c0580702e01c0080501601c1080700e01c0480702201c0080100e024008070160040480689a00c0180700e02c038070060040380b00e0c40380d00d0340480300201c0380700e0040381f00e01c0380700e06c0380b0020240334500600c0680300601c2980300e00c018070ba02c0181700600c0180300602c018170060040280b006084048050020040180900200c05801012009ce80d00601c0380500e01c0180700600c018067ca01c0680701a01c2980300601c0080700e01c0380500201c0380700e01c0380700e0840180670e00c0180d00d02c0380300e00c0380302e01c018067ea00c0380308201c0180704e009f480701a01c0640901a0340680304601c0f80700e019ce80703607c0380680e01c1081f00e044034a500600c0680300601c0e80300e00c018070ba02c0181700600c0380301600c0b80300a014058030420240280100200c0480100602c00809004e1c0380301201c0480700201c0180680a00c0480703a01c068068060140180100201c0380700e17c0280100e01c038068020240080500e0140381100e019ff3df00600c0180c7fa00c03803006019fd80300601c2f80b00605c038030060240180b0060040280b006084048050020040180900200c05801012009ce = true := by decide +kernel
theorem c536 : R 536 8 0x20340380700e01c0686900601c0180700601c0180708e01c068068360340180700e01c033f700e01c0380300605c0280500e01c0380700e01c038067660340380300e00c0380283200c0380300e00c0341700e0340380d00601c0380500e01c0380f00e01c0380f00e0196b8030060340185f00e00c0341900601c018070a600c0880700614c0380300e00c0380300e03c0188100e14c0680d00623c0380d00e1542990300e03c0780300e019d18070aa14c038066ca01c2a85300e03c03414a7e00c0180d00e01c2380304201c0180682e00c0380301a00c0385510208c0385500601c0186700e00c0383101a22c0380d00e0340680d00e0740384700e0740e80700ce84038066c51e40380700601c0480700601c0180301201c0e80d00e034028030020040380703e01c038070a60140080700cd7c0380700cd840480100a01c0880700e01c4f3df00e00c0380700601c0141500601c0180700601c0680d01504c0180d00e01c0880700e01c2380500a01c0380701e01c0339f00e01c0380f00e019ae3b301a00c0180682200c0180681e00c0380300601c2980b00605c0180300e00c01803006019fc80b0060040180501600c1080900a004008030120040180b0020240140b00e0340680d01601c0180d0020140580d0620340480d00e0340380d00e0340480d022034018230020040680900203405801012031a2 = true := by decide +kernel
theorem c544 : R 544 8 0x40580500d0bc048030360140180500e0240b80700601c0380d078b6c1980c84a0311380d0460321680d074aac04809036024048030120140d80900a0240480902200c028050120940280900a01c0280900a0240280300a00c0d80500a06c1383d0a50ac132250a608c1307b04e0ea1080901601c03805012014058f10dd0a16c4224460883c8222ee2a40380d00d09c068070190940380d00e0342e80702e0340382f01a17c2784f00e0bc0642301a09c2782f0be40c0680d01a0340641d01a0344082f01a0340680c74a0340e84501a031b480d05e0bc0681101a27c2f9025ad6040380701601c0480502202c0380901601c0342100e01c0380900e0240480700e0341e2d50660311080c7c20341180c0ee0345932f00602c0180900a0440580301202c0380283e00c018090060240480300601c1e8070660310f8067be01c118060ea01c5930300e00c0180684200c0380500a01a0f80700e00c0380300e0349a2d312e0320e80d1420303980d266034502ab00e0340480d01a00c0280301e0240680500e00c0480d01a0340680d00a0340380d16e0340481700a0140680701a0340380d01a031a2 = true := by decide +kernel
theorem c552 : R 552 8 0x1012024048090060140280900910c0480901200c2e80500a0240280908e0140394700a0240280900600c0280888224c988b65ca27c498b67e224caf8b6114f7c0480901200c04809016024048050120141e80487e0117180434200c208050460141d22700a0140280500e00c018050060140143d00a0140280711e23c0280311e0140180500a19c4780301a14c018050060140180500e01c0180f00e0740180275200c0780311e00c0143a8f20240480b0120240480902202c0580b0160240580300a02c0481701202401809012014378045c2010cf80487201c118041120141d3450060140280b0060240380301200c0180528a0140393100cb7c0689300cfbc0389300c21c0395e4d20240480b01205c0480901200c048050160240480902202c05803012094048050de0121a80433a0121b80704601042805044c640080701201c038030020140643501201c0280700200c0080885201c0680500e01c0243300e0140e80500a01c033a700e01c0385500e01c0143100e01c033df00a00c038cf00a01c0180300e0140342f0060140180900600c0280500e284039365ba25c0342700e2840307f00e3f976 = true := by decide +kernel
theorem c560 : R 560 8 0x8090120440480902200c048050120240481100a014028090220140480300e0140446b00a0240280500a00c0880500a0440783d01c6a22f44f04608c0746901e0ea0580901202404971006024028110120140480300a0140480501201c0380501205c0280902200c028050060440280502203c1e80e8ce17a2c85321a0384980f2c0fd40580b01605c0580b0165c40280b01202c0580b01602c0b809012024058050120240581700a01c0480b0120140b81107a040d38108ca17a2a88f0460441d3df01202404809022024048090120240880300e0140580902e02c0480b00e021d78090120143780434a012318048a6034118041220141135b00a0140285f00a0542f46101a0140145f00a00c028028ba19a2d8050220140a80502a17a2c80309e00c0280300a00c078668ae0140880d05e0342f8030be0142f8148aa00c0f8048a603406803018eb40685301a22c018026e200c2f89e4e200c0780301e00c4567302a0522881503d13c0a81f0291322581503e0bc0f81503e0541044902a0bc1781e770eac3485f03e079b789e88e07c1085e6320140280501200c0280500a0140244300a00cd78025d200c498067ea00c4980288a00caf23d00a0140480500a024028090060140480300a00c0480900a0140236d0064c4012e700624c033f300624c0108d00624976 = true := by decide +kernel
theorem c568 : R 568 8 0x10120240480b012024048030120140580900a024048090220240180b01205c048090120141e8045da010d98048f201c118048fa0141d35b0120240480900602402811012014048090220240180500a0240b8050120440180700a0240280900a00c028030220140281101e0f40795d04d1ec2990d01c27c079608420142980502a0140280700a00a3c805006014018fd1a25f40281700a0540281500e0bc0185300617c0282f02a00c0f80486e00c1382100613c01805006014018110ce0b40281100e01c0180676601c0d80703600c013750060443480304a00c088030a98c4028050120140580900a0123b8050120140180500a0140880500a014028090120240280500608c011b10051d40647100608c0109d0060e9b880500a0240280900a0140280500a0140380900a0140183d0046bc014190191bc018230051cc0183a4fe004008008e20040a80100200237801002004068670020040a80105e004008010020040080b0ce0040081f0020bc0682f13e3840081502a004003b10160342f801000dcc0689f00202c064a5012024018110120140880900a024048092e2014028050120140480700e0140497100a0240880300a0140181100a0140880f07a038d685e8c217d1280e13203d1140b00602402803006014028028da00c0280700a0240180500a0140180300e12c031ab0191440382300e08c0309700e0e976 = true := by decide +kernel
theorem c576 : R 576 8 0x8030060340349300e00c0980700601c0180608d2440380300d1f23946900601a2280300e00c0380291e01c0642d00e0340680d0192340180702a01c0380f04201c033b500e03c0380700d22a5d80301600c0480b0060240580701600c0480301200c0386f00e0cc061c300d2240386300c1240383a4fe00c058030120140880b0060240580701200c0480900600c0386f00e0cc061c100d0140382300c2bc0383a55600c058030020240281101600c0480b00e0240180901200c018070de01c1980c90e01a0180704601856807074b040180b0060240281101600c0480b00e00c028170060240180901200c018070de01c1980c37e01a0080704601a42807074c0c0380301600c0480502202c0180901601c048030120240180300e0f40383301920c033fd00e08c030ab00e6296080700602c0180901600c0480b00e02c0180300a05c018090060240080300e0f4038330186f40348100e18c030a900e0e98180700602c0180900a0440580301202c038090060240180300e0f4038330186ec033fb00e08c0347f00e0e955 = true := by decide +kernel
theorem c584 : R 584 8 0x200c0180d00e1740380301e01c0181b00e00c0385d0d201c018070ba00c0380300e00c038270052940380d00e0340680d01a0449182d00633c0380700e01c0381100e06c0380700e0440382100e044034a2a2600c058030060123680b0060240580700a0240180901200c0180709601c4b80c94201a0680704601858807074b040680700a01c0180700e0340280301e00c0380700601c0180501a01c0680d00127c0180300e01c0381b00e00c0380700e01c0380700e01c033870160240281100a0240380685e01c0380701201c0380d078bc48080c4560320580d2c60324980d2849fc0480901202c018170120140480b0060240480900a0240283d009274022ef0087240184100a08c0283a52a01c0480900a0440280500e0140480300601c1e8070660324d80681201c5080692e01c7f23d00e02c018030120140880501200c0380300a05c0180901200c013b700e08c0383301871c0340700e08c0349900e0897680d00a01c060c100a00c0780300e00c0380301a01c0680692e0340049500600c0380703601c0380700e01c0380700e01981 = true := by decide +kernel
theorem c592 : R 592 8 0x40180b00600c0480502202c0180901601c018090060240480300601c25807066030ea80682201c1180617a01c1d2d700e00c058030060240281101600c0480b00e00c048030120240180300e0f40383301874c0340f00e08c034b100e0e97680701a0340480d01a0ac0280301e0240680500e00c0480d01a0340680501a01c0682301a0240b80500a0340380d01a01c06807018d140180500600c0247700a00c0280300e00c018030120240180300e4dc038970192bc0341b00e284030b700e3f9608070160240281100a024038030120240180300e0f403833018744033f700e08c034ad00e0e92980d00e00c0381100e01c0380701a01c0147500601c0180700601c0680d0012ac0180700e01c0381100a0140380700e01c0380700e03c0380670e0140280700600c0280300a00c0280300a00c678050060140180500601c0180700e01c0180300600c018031b24dc6c8970b92a46c8621882d45b8fe76601c0180b0060240580301601c058030060140b80300e0f403833018734034a700e18c030b300e0893f = true := by decide +kernel
theorem c600 : R 600 8 0x20240480901200c04805022024028090120240180500a0240b8050120140341f00a0240280300a00c0280502203c9a80f06609a5d8a10c60386580f264f240180301a00c0381f00601c0180700603c0c4bf00e0640180c97a01c0181500e00c0380302a0625d80700601c0680701a01c0681901a00c1380700e07c0381f00e0640381b03e01c0381900e0640c4e7012024048090160240480900202c008090120144480900a0440580904a0240280901602c0480901a024042ab01202c0386f0652d9164b904431c1d0f300a0140280500a00c8580b00a014008010020140580309e00c028090060440480502201401809006044048090120140480b012011a28090120240480b0120240180900a0240480503602c048170120240480b0120140580901202c0180b0120215580300600c0480302200c028090120240180500a0140182700601c028030092dc0380500600c0180500600c0180f00602412803004d140180700602c0181701200c0580900a0440580301200c058070052d40180b02e00c0180502e00c048030120240180300e08c0383301875c034b300e08c030bf00e0ea10 = true := by decide +kernel
theorem c608 : R 608 8 0x20140280b00a05c0280900a02c0281701602a6780b0120140880500a02c0180500a0140b80900a0140183d0060cc0122f04618c014d5004364018b276600c0180300a00a6980300e89c048010020040180500603c0180a99a00c0280300a01c0780500601c0180f00a0140180300600c07805016014018050060440180301d0840580b0160840580b01601c0580901602c0580b04202a6880b01202c048068420240582101201c0480b04a0240381d094bd44b81c996074110d7082074593df0113440480300d33c258969920886a4cd1660889a80b01602c0580b01600c0580901602c0580b04a02c0180b01202c0480683e024058090060240582501200c0d84b03625c0e4c7036088698410362c9d980500a0140280d00a00c0280300a06c134cb00609c0280504e012648050060140180502609a6380300a00c0680300a0540181500a09c0281102a00c0680301a09c0680498a00c0182700609c134d10120240481b01201c0480502202402809012024034c300a0240b8050120140342100a0240d80500e0140380500a044139345e60cc134bf14218c130cf04e4c9fa4c300a0149a4c10652f4310cd26628079 = true := by decide +kernel
theorem c616 : R 616 8 0x1186012714e111202c0280700601c018c30060342980b00a05c008070060040180b0020025e8050020243b37f016004048db22d379a280500a0140280500a02c0280504e014068c30060040281300a00c1380b00a05c0080502a0040280900a02c00801006024008d50120240280b002024028049b8fd4048090120240d80903a0240b80d00e0140e80900a024048091020242a80902e0343b80501219c0280900a0940481100a0340c8050120141380900a06c0481700a0440481d00a0341380501a0140281c9fa0140280500a03c068050060140182700a05c0182700a0140280d1b600c0280304e0140b8030093740180d00601401811032014088030320140e80301a0340d80503a00c1380d0060440182500600c134fd01602c0580b0160140580901602c0580a98602c0484b01136c048330108d40485a1be104048b24d20140280900936c0280900a0040280900a06c048010093040480500a0240280900a06c0480500a01c0281b00a0340280500a174028050220140281a766014028050160140b80b01602a688050120240281b00a0226c8050120140183d0060cc0123304618c010dd00534c018b26053640280300e0240480300600c2583246135c110db166088bb = true := by decide +kernel
theorem c624 : R 624 8 0x8050120141e4ed0653811b85a9e20e8798890113ba768a901200c0480301a00401807002024278051120140281101a00c408030093040280d0ee139c080501a012759169bcd1400805012014028050120140480500205404805002024008088520140281100a014028110120140e80500a00c0280900a0743b80d1de01402805036014028047ea0140280500a014058010020140580500a0140780318600c0480503600c0280500609c0580505e004008030120040480900a02c00809008dc40280502a01c0280302a07c028030320140180f00a0540280501e01c0280302a062728050060140780301e014078069c600c028130060140180500601c0180700e0140d8030060540182502a00c0180e9fa01c0280301a0340580101a00a7480100e02c0180d01939c0080101a00c0080901a00c0680301a0240681b01a0140e80d0160040480c6b60140280500a054134e501a014018050060d40281700a0140a80c9c200c028130060140182700a00c0680302a0141380303e0140281102a00c0680301a0340281d00600c1380304a054018110053440280504e0140280f01a0140183500a00c0280500a0344480300a00c0280304e0140b80301a00c028030320140281d04e00c0680301a0340d80d08e00c0180304a0540181100609a3c = true := by decide +kernel
theorem c632 : R 632 8 0x40480b00a0240284a9fa0ca7423d0b43ac1d11f00e02c0180701202c0280700a02c0380701205c0380900e01c0686e5fa0cc064fb0188ec0685b0183a40683a5820240380b00e0140180b0060240580904a01c0280900a02c0380900e01c0684a5f60cc064f901939c0685b01839c0683a6060240480901200c048050120240480300a0140481700a0240280685e014048050060140180500a044079e101e404134e53be634074f701e771c38090120240481303a024048110393dc0680900a0240281d0520227a8090120240880c9e2014048050120940280c85a0140a80900a06c1280501a0140780900a06c1382d0120140680d0120140281c9ce02c048090120240180b012094048090220140580904a0240480900a0f4022f70093cc0223900616c024f500a0e96b80500a0140280700a00a79805006014018fd3b65f40281700a0140a81500e0bc0180300a04c0a80300a00c1382100613c01805006014018110420140880300e00c038070360142a803004e0c0181104a00c1280302200c2a58100a014509369de0ca718621c63f86e = true := by decide +kernel
theorem c640 : R 640 8 0x20240481d0120240d809012034048050120240480903a0242780900a024028110120bc0480900a034028270120241881d00a0340280901205c0980501a0340780d116014088050391e28650b2320242781d09e0140084f0121a40480900600c0482f0020040280d09e17a648030020142784f00a001c38030ee024178052ca00c0680f0ee02418802a0245a844370120240480901202c0480903a0240480903a024548090120140e80b0113fc008090360240480901202c0080100a02c0080b010ef40580100a02c0480879202a8380b02e02c0580b01602c058030160240580b02e02c1280b05e0840581700603c0582f012044054ff01602c1080b05e02c1780305e02c0480b01602c0480701202c0480301202c0480297602c0580b0154140580b01540c0581701a01c0480b01602c1780b05e02c058250160bc3b82f0160240580b0160240880b04a024068550113140580903602c0b80901a2040480a7760240880a70a034064fd012024048090360240480d0120140e80902e014048090120240e808a02024028110113fc0281d0120240480501a01408827012094028270120c40280d00a0440481700a0241880d01e021c280503a0327e80100a0140480500a01401805012014048050160245480500a014028690120140e80500a00c0280304e0240680900a0140285d00a0140237100a0140280501e09c068050060140880300a00c1383500a014068890060140180500609c028170060340180500606402803022064028110060340180d01a06c0281d00600c018110060940181100609a7e = true := by decide +kernel
theorem c648 : R 648 8 0x40180aa3e02c0580304612c4b50d0443d28c83a26947c0580b01201c0380b07a0ca852410454728b83a29546c02518a2e224a087b0160140082f00600c2780105e0040080d0160040180f09e00c278091b60740680502200c014cd01236c0e80d09e0243b38901202c0487722d4221b80b01602c0580b01602c0580b01602c0480b0120940480b00202c0486f010c0c045150108fc0482300a104048b25ae0040480901202405809012024008130120240080b0020121480501202402513016024188090120140480b0120c40580877e0240580908e02406809010f240480901202405801012024058090120240d8090124640380501202402811016024178010020140580101202c008050160240432f0120240980902604c048070120141380900a06c048130120240d80901201a8880900a0240d8050360240d8090360228680900a0240280900a01c028090260240b81300a01c03808a0a0140281a9a201c06511012034068050020328591901200c018010020340280d01a174068030020340280d01a014008050060340780d00a0340180d01e0340450f006031ef = true := by decide +kernel
theorem c656 : R 656 8 0x200404809012024048050120240480901202c028a900a024048050d202c048170120240280900a0740580901202c5480d0120219780701600c0380901601c0280b00e02c0380900e01c0380d0dcc241980ca5a0312280d0b60307e80d074a54048090120240d81d0120240e80d0120140480503a0a4048090120740452101201404805022022958090120140680504e0240281104e0241280501a014048050220240b80501a03407808a520140880503944c0580b01602c0580b00602c0480b01602c0582501600c0580901602c0580900e024058090060240580900606c2581b12e0729381b0b43ec2081b074ecc0380301601a8f80b00e01a1780900e01c0380301201c069e260e4040651101a58c060f90194940694252a034028070194940080d01a0ac028030060328e88901600c0680c85a00c0680901948c0680502200c0180d01a0240681d01a0340680901a0040480b012031ef8090120240480901200c048050120140890b2fa0240b80901206c09809012044018690120140480503a0940480900a0140280900a0443380904a01403805010f040281b01205c0280300603c338370120940281100a042b580b01600c0480900e01c11832a4090c2d0f6a360e8a5 = true := by decide +kernel
theorem c664 : R 664 8 0x80b01602c0581701602c0580b01602c0280901212c045350120cc041db01216c018410120e92980b01602c0580b0160940580901602c0580b00a0240484b0114c40430d0114cc0485b0061040483a4fe0240580302e024028090160240480501201437804a5e011858043b200c208050b60141d23d0120240480b012024048090660240480b01202404808a6201c0480b0060240580906201401806a5e0140480900a06c0580902e01c04809010e1c04809012024048090060140280901202404809006044048050120240b81101202402805036014048050220240b80500d0f40280900a06c0483100600c0180f0220140880502118c04809012024048090060140281101205c0280901202404809006044048050220240b80501205c0480900a0140d8050220240b8050120140343b00a06c0481700a0240181100603c0180301d2ec0280500a0140380500603c0280300a00c0780502e0140280700600c028130060140180f00a05c018a9006014018050060440281100601c0180700e06c0281b00600c078030220940181100603a688090120240480901200c028050120140880902e0240480901200c0880900a0240481702a0240480500a06c0280900a044048170220fc0280686201404805022024238112ce00c018050220425d = true := by decide +kernel
theorem c672 : R 672 8 0x10120240480902200c04805022024028090120240880500a0140480501200c0380501205c02809006014028030220140281101e0f4071dd0bd51c2982301c1140783a84200c01544a8601c01806a8200c0380300e3640181700e00c0385305e00c0380301e01c0180704e00c1282f00e13c0384e9ad2e46d8110062040381f00e01c033c500e06c0f80700ce340381100e0840381100e2d92355500a0140280500642c0580500a0040080100a02c018090060440480309e00c0280300a02401811012014088090120140480b012011a280500a01c0280500603c0280300a014018fd0160140b80500a01402802a76014028031fa02c008010020140551900a014048030220240480900a02405809008fd40280300e01c068d101601c0053900600c0080100e02c0153f00d4f40480102600c0480700601c0180701201c0d80700a06c038090160240338700a01402804a7601c0280300a00c0c80502e01402806a6e00c018050260540180500603c10802a2e00c0280f0060140181f00a0440180700601c0380503600c0180f00609402817006044014bb002004005390020040082f0014dc0080100203433807002004178010020bc008010020040586700e0040082f002001e180b0d20342a8010020bc0a8010021540582101a154008007160341786901a0327e809012044048090220240480300a03c0280900a04407809012024048030220240280900a0440481701202402805036014048050220240b80500d0fc0280900a06c0481700600c0181100603c0281100a04289 = true := by decide +kernel
theorem c680 : R 680 8 0x101602c0380b01556c0580701602c0180701602c01801016024258083ce024118093ca0208980ca720241d2ab01602c0580701602c058070160140580b01602aac80300a044008070160241e8083ca02411809046022ab80ca6e0241d3030120140180300a0140280500e00aaa8050060140180300e12c038330195440386300e4340310f00e5814a8090120240481b006024028090120240180500a0240b805012014038050120440280900a00c0280300a0140880f07a03c19826a9e4343180eaa603cb03c902a052a881503d53c0a81f02a0640782f05e07c0a83703e0540c81503e0bc0f3c70d209c0f81e71e0840c819030b5c0480b00e0f41924ea995141110b0743cc0180b00552c0480304612c1924ca860888483a26952c0580900e04402805012014038030060240180300e0f40383249478c0354100e08c0354900e0e93f = true := by decide +kernel
theorem c688 : R 688 8 0x15a40480700e0140380100e01c04806ace00c004ed00a224038d900600c0380500e01c0380500601c0382300a01c0180502201c038a7006019c38090120240480901201c048050360240b805012024048090360240380900a0440482500a0241280901201275805022024128050ba0240280700a0440481700a0241080502201c5380500d2940180300600c0480302200c038090120240180500a0140182700e00c03804a9a01c0280300600c0280300600c078030120940180268a02c0580901201c048070960cab22570b44629f83a29600c0180b0060940180aab602c0580901201c0155501200c0180900601c2580712d58ab08070c60188b806a7a01c1d2ed00602c0181701200c0480b00600c0480b01601c0155501600c0280301200c0180709601c192543d601aaf8070c60188a807074cbc0580501602c0551f00a0240281100952c0280502e0140480307a00c808024a658cc6802aba00a9d803284aac0280500a012ae80700a00c0281301e00c0280301e0640280500d55c0180300a00c0780502e00a8e80300a074075530060140181f00a00c0354900601c038050060540180304a0140b80300603a68 = true := by decide +kernel
theorem c696 : R 696 8 0x10160040080b01611c0080b00202c0180100200c058090060222080907a021878083e6022b780904601c1180823cb5c048090360240480901206c0380900a0240281b04e024048090360240380900a024028110120940480900a2a40280900a0440482500a01c0280900a0440481700a01c0281100e29c0281100a06a688090120240480900a024048030120140480900a06c0580902e024048090160140480501202c0180b012021558050160141e56920096cc611aada5087980b0160140580b02e02c0280b01602c058050120241e808ace024198083e20242d8030820241d269006012b680100600c0380500600c0180f00600c0180300e3640580502e00c0180300601c6c80a9e20240056b00a00c0480300202405809004e1c0480901202c048090120040580100a0240580901201427805012024028110160241280b01202406809010aac048090120240380900a0240480503602c04817012024045690120240580900202c008089de0240480b016024048070120218c = true := by decide +kernel
theorem c704 : R 704 8 0x40580b01602c0580b04a00c0580901602c05802ab602c0480b01602c1280900e024058090060440480b02a0240181b3d20698b81caf206c2d12b08206cf33df00600c0280501602c0480700600c018030060140393100cc540689300d5dc0386300c4a40395e4d20240480b01205c0480b0120240580901202aac80b0120240880b01600c0280b01205c048090060240480507a011898043f2012ba80704601093805074f24068070060140380f00201c0380d00600c03808aae01c0580d0060140380f01a0240057300601c0344500e0240381b00e00c0380503a00c03804ae20240181100e0140d80101202c0480694a04c0981302607c0981502609c0d81302607c0a81502609c1781505e054093c904a0740a81f042064138265560140280500a01c0280304e0140980300a00c1380502e0140280700600c2981b00a06c0180500609c0281704e00c0680302a0140e80300a00c0880502201c0f8070a600c0382700e06c0381b006054018270060940a80302200c135ad012024048090120740481300e0240280900a07404817012024048530211940481b00e00c0280900a074048670383fc048130120740280d00a024028110120c40381f00e14c028150120740280703a01c078070aa0140880503965c048010120240480100602c0580b01242c0580b01600c0244301600c028a700a0f4023110087d40283b00e08c021230095c18c = true := by decide +kernel
theorem c712 : R 712 8 0x204c0981302607c098150266b40781102604c0f81502a04c0781502921c0a81304a0440a81f04206c0780e5560140280500a01c0280301e0140980300a00c0780502e0140280700600c0780502600c0280301e0140b80301a00c0a80503a00c028030220140880303e01a4280300e01c0d80503600c0a80301e00c128150060440180ead600c058030120140880b0060240580701200c0480900600c0386f00e0cc061ff00d6040382300d5fc0383a5560140280500a01c0280301e0140980300a00c0780502e0140280700600c0780502600c0280301e0140b80301a00c0a80503a00c028030220140880303e01abf80300e01c0d80503600c0a80301e00c0880301d4a40981302604c0f81302a04c0785102204c0981f02a0540980f02a052418150260940881503e0840d80f01caac0280500a0141380700a00c0780502600c0280301e0140b80500a01c0180301e0140980300a00c0780502e00c0680302a0140e80300a00c0880502200c0f8068fe00c038070360140d80302a00c078030220940181100603ac080700602c018030120140880b0060240580701200c0480900600c0383d00e0cc061fd00d5f40382300d5ec0383a5ae0140280500a09c0380500603c028130060140180f00a05c0280500e00c0180f00a04c0180500603c028170060340181500a074018050060440281100607c0357b00601c0381b00a06c0181500603c0181100603a9f = true := by decide +kernel
theorem c720 : R 720 8 0x20140280d00a00c0281301e00c0280304e0d4028050195b40155d00a00c0280300a05c0180ca4a00c0281d04d3dc0180504e00c0881905a0140180c92600c0680d00a00c0a8030060441280300609a7380d00a00c0080700e0340380300601c0380b0060340358701a0240081d00601c0480703601c0180700d6140180701201c0d80700a06c00809016024033c900600c0680700e0640180700601c0180f00e00c0382b00e00c1480700601c2280300e00c148070192440380d01a00c0680300e064038070320640180f01e01c0380700d0dc0581702e02c0580b01605c0580b00a0240880901602c0b8170e602c0b80b02e0841f80b02e0140b80f01205c0883f01605c0580b01602c028170160240580b0160240482501202c0480291e0240580500944c008010020040080102a07c0080100207c228070060640080100207c008010020040f80102a02c008010012340080101560c008150160340081f00202c1082101600c1380b0420040f80700d2ec0a81503a0540f81503e054078110595cab581f02a07c0a80f02a07a4f81f03a03c0e81f03e0841382d01e0396080d00e02c0380701a01c0280700e01c048030060340280ab0600c0180d00201c0380700207c0580501200c0380695a0140380300cd140280500a0141380700a00c0281700603c0c80300a0140280700600c0780500603c028170060140180d0060140e8030220841680502200c0280300d22c0381b00a06c018070060440880302200a68 = true := by decide +kernel
theorem c728 : R 728 8 0x8010020040080102a07c0080100e194018010020040f80100207c00815002004058010020024d80103e0041780100202c0180103e0040582100e0040f80103e01c078190f201c0347902a0543d81503e0540f81503203c3d87b03e0540f8150320540f82f03e19c7e82703e07c108190320614a80d00e00c0380700a01c0380700600c0180d00e0340385d00600c0080700e0040a80700e0140080700601c0880700e01c0380704200c0337100600c0680700e0d40180700601c018070ba00c0b80700601c2e80300e00c0380300e09c0182f00e0340380d01a0340681100633c0381500e01c033cd00e06c0f80700e01c0880704201c08806b1139c0280500a0141380700a00c0281300603c0280301e0140b80500a01c0180301e0140180f00a00c0780502e00c0680300a074018050060440281d00601a4c80300cf2c0381b00a06c0180f02a00c018110060940a80301e03ac080500a0140282700e0140180502203c0180500603c0c80500a01c0180301e0140180500603c028110060340180503a00c0280304e07c1680300d25c0180700e3640281b00603c0180301e03c0180f00603a898010020040080102a07c0080100e00c0c8010020040f80100207c00815002004058010020024a80103e0042e80100202c0680103e0040580304e0040f80103e00c0782717601c0347901a01c0280700601c0380d00a00c0380700e00c0280d01a0340085d00600c0380695a00c0380700e06c0180700e01c0380301e01c0380700e019ce = true := by decide +kernel
theorem c736 : R 736 8 0x204c098130256340981502609c0d812af204ab053302a04c135990292840a81304a0740a394b2d6541382655600c0580300602c0180901601c0280b0060240180900601c2580712e032c9806b2201c3180627201c1d29500600c0380701601c0380300201c0580701a01ac88090060040480700201c0a80700e01c0380703601c058010120197680700601c0380300e00c0380300e00c0380d01a00c0380700e01c0280700e01c0380701e01c0326900600c0680700e00c0358b00601c018070ba00c0b80700601abb80300e00c2080700601c13802b1e01c0680701a0340680d02200c1180702a01c0380700e0440381b00e019c980704207c0381100e27a7e80700a02c0180300600c0580701201c018cf0060240180901200c0382300e25c0658d00e18c0313500d61c0383a5ae01c0580900a024038030060240480300e8a4038330188040358b00e18c0358500e0e913809022024048090220240480300a03c0280900a044048170120240480906600c088190120140481101205c088090120140281b00a0240281101205c0280693a01404805036024188030060140880301e0440281100a042b5 = true := by decide +kernel
theorem c744 : R 744 8 0x100602c0180901600c0480b00e02c01809006024018070de01c1980c4ba01ad78070c6018a08070749fc0481b0120240480901206c0380900a0240281b01205c0480901206c0980900e0229a80501206c04825026024048049fa014048050220241880500e014048050220241081b00a01c0281100e08c0281100a06a948090120240e8090360240480d0120140480503a0240b80903a0240d80903a022b280900a024028110116b404813012074028270193e40282701207404825026014068050120140880902e0140680d01e022d58050220140e5810020040081302600400801002014048010260040081300204c0080100200405801002004008010160240081500164c0081500204c0482103a1cc008010160240280484202c0580b04a02c0580b01602c0480500a03c0480b01212c0431f01168c045a901216c038410120e93f809016024048090160140480501202c0480b00a12c0289700967c0285b00e104025a700a0e92980701600c038050160140380501601c0380904a01c0280900e01c0684a63a25c065a50196740685b0184f40683a5ae0240480903a0240d809012034048050120140e809042022d18090360240e808ac60240280900a074045a101204c0481d00967c0659d00a09c0481d00a0340280900a06c0483100a0340682301166c0281d00a0729f = true := by decide +kernel
theorem c752 : R 752 8 0x80b01602c0580b01600c0580901602c0580b04a02c0180b01202c0582501602403809016024018090160940480303612c0d8970396fc0d8222921040d83a7be00c058030120140880b0060240580700602c0b80301200c0480900600c0386f00e0cc0620b00d6f40382300c51c0383a60602c0580b01602c0582500602c0480b01602c0582501600c0580901602403809016024018090160940480303612c0d8970396ec0d82228a1040d83a76600c058030060240281101600c0480b00e00c048030120240180300e12c03833018824035b900e08c0314300e0e96b80500a0140282700e0140180f00a04c0780300a00c0781900a05c0280500e00c0180f00a04c0180500603c028170060340181500a074018050060440f82d00a0440181f00d2c40180700e06c0281b0060540180f0060441280302200c075d90120240480903600c04805022024088050120240480300a0140481700a0240280700a0240280300a00c0280502203c1e80f06609adb8a10c603ad980f1fcf7c0380301600c0180900a0440580301202c0380301200c0480900600c0383d00e0cc0620700d6d40382300d6c40383a5da0140280500a09c0380500603c0281301e0dc0180500603c0c13300a05c0280500e00c0180f00a04c0180500603c028170060340181500a074075b30060140181103e0b40281100607c035b100601c0381b00a06c0181500603c0181100603af7 = true := by decide +kernel
theorem c760 : R 760 2 0x20240481b0120240481b01201c048050120140d80902e024048090360240380900a024028110120940480900a2a40280900a0440482500a01c028090360240b81300a01c0281100e29c0281100a06a7380500a03c0280500e0140180f00a00c028030220140b80500a01c0180301e01401805006044028170060340180503a00c028030220141880300e14c0180700e06c0283100600c0780301e03c0181100604289 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c192) (appendSafe (cs c200) (cs c208))) (appendSafe (cs c216) (appendSafe (cs c224) (cs c232)))) (appendSafe (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))) (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))))) (appendSafe (appendSafe (appendSafe (cs c288) (appendSafe (cs c296) (cs c304))) (appendSafe (cs c312) (appendSafe (cs c320) (cs c328)))) (appendSafe (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))) (appendSafe (cs c360) (appendSafe (cs c368) (cs c376))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c384) (appendSafe (cs c392) (cs c400))) (appendSafe (cs c408) (appendSafe (cs c416) (cs c424)))) (appendSafe (appendSafe (cs c432) (appendSafe (cs c440) (cs c448))) (appendSafe (cs c456) (appendSafe (cs c464) (cs c472))))) (appendSafe (appendSafe (appendSafe (cs c480) (appendSafe (cs c488) (cs c496))) (appendSafe (cs c504) (appendSafe (cs c512) (cs c520)))) (appendSafe (appendSafe (cs c528) (appendSafe (cs c536) (cs c544))) (appendSafe (cs c552) (appendSafe (cs c560) (cs c568)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c576) (appendSafe (cs c584) (cs c592))) (appendSafe (cs c600) (appendSafe (cs c608) (cs c616)))) (appendSafe (appendSafe (cs c624) (appendSafe (cs c632) (cs c640))) (appendSafe (cs c648) (appendSafe (cs c656) (cs c664))))) (appendSafe (appendSafe (appendSafe (cs c672) (appendSafe (cs c680) (cs c688))) (appendSafe (cs c696) (appendSafe (cs c704) (cs c712)))) (appendSafe (appendSafe (cs c720) (appendSafe (cs c728) (cs c736))) (appendSafe (cs c744) (appendSafe (cs c752) (cs c760))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 8 0x201c0382b01a0340380c0ae01c1080d00e0302a8070360302980701e0340380d12a01c0689500e1840680701a2540386101a0d40386d01a0ac068610563341582b0564540386d01a0d41586b01a0c4228a301a2540680c0a2034268450ea0341880c05a0342689409e0341380c0420340c80c099ce40d81b0720740e8e10360f82581b04c1240d8270360e40d81d14606c3889b17a09c0d89104e06c1c87d03631c148d304e0e41483904e28c5182705a0745182714626c4c82608e09c1302a94a00c018030060340180703200c0a80700601c0c80301e01c0c80302200c0180d00e01c0c80301e01c0180703200c0780703200c0780705601c0f80305201c0180703200c1480701e00c0780708a0302280701a01c0c80d09a0644680d04e00c138070320601f80701e0641680703201c0c818085ce40180300600c0680300e0640180f00e0640180f00e00c0381900603c0180301a01c0381900603c0381900603c0380300e0640180f00e0ac038350060a4038190060a40380300e0d40180f00e0640686b00e0640604100e0340682300609c038190320b4038190300fc0381900e0640c000e1a03c0782904c0f40781807603c1b81901e0640783f0520381c0370323940784103203c0c82301e0d01a8351f20a0198350520d407823032100188b90300b816826056064168790320b40c01e97600c018030060340180703200c1280700601c0c80302201c0c80301e00c0180d00e01c0c80301e01c0180703200c0780703200c0780705601c1080305201c0180701e00c0780703200c148070620301480701a0341380304e01c0c80d0d601c0c8210f201c0c807032060138070320648e70d00600c0180301a00c0381900603c0381900603c0380300e0640180f00600c0680700e0640180f00e0640180f00e00c0381900603c0382b00e0640182900e0d40e02500603c0380300e0d40180f00e0640602301a1340182700e0340602100609c0381903215c0381900e0640c01f00e0640c91ce7203c0782904c0740781901e0fc0c01b01e0fc0c80f0520380c017030054078191320380981901e0d00881905003c1a84801802c078c706a0a40c00800c014518271460600181905a0b40c82d03000273 = true := by decide +kernel
theorem c8 : R 8 8 0x84f01a0a86c80d01e0ac060d7056034150d501a1141580d05434c068310561b40686d0560343682b0d6214420d101a164150cf0561ac428590561640c88d0561ac3507b0560641586b056184660cd05634c078c70560d41a82b20a0ac3582a1660ac1583905634c159050561ac1582a0c20ac1c82b1a60ac8282a06a0ac1c82a0220506581d0703240e837072070630c503a0a40e828186074300c103a3ac1c81d13a1a85f82817a0a4308910521d43507b05215c1c03305235c628290d60a05883905235c1c87f05017c668390520a0074e700600c018350060ac0180706a00c0a80700601c0c80304e0d05d80706a00c088030060a85c80616e00c0a80700601c0c80301e0d05a80706a00c088070542cc0381f0060a41a0b10060a41a80701e1942880305201c8282a0f201c158070320ac3583525a0ac1480305201c0f80706a01c0c81f0ae01c0c83525a01c0780706a01c0781905a01c1a81815e2bc0280500a0a40280f00a0141382b00a00c1480502600c028030520140b8050520140780500a0a8568021560140980300a00c1480502e00c1a82b0d600c0a8191f20141c82806600c088350920141c80f18e00c1580302a0141c8030520d40181100a0e4019050541dc0182b0560e4028390060540182900604401828f7a01c0382b01a0305480701e0340380c14e0185280d00e030518070460340380d09a1b0508070da0342680701a1340386d01a01c0684d00e2f4068290561ac0682b01a1341586b0560ac1586b00e2f40681901a1ac0684d12a1fc0684d0322340680c0b60342680d1360644c80c08a0302080d046030047650d82784e09a13025c2f8361282484808e1182284484d0da130430841061b43a84c1021b44a07f12a1b03e84d2261a83d84d0d41e03b8cd0d81d42b86b1722544687e0e41702c89511a1344602804401a7e80300600c0180d00601c0c80302a01c0180703200c0780703200c088030060340380703200c0780700601c0c80301e01c0c80301e01c1580703e00c1480700601c0c80305201c0780301e01c2280c0e60341381d01a09c0182700e07c0381900e0640f85700e0640c07100e03c0381900e03c0c82d00e0640c898f4e01c0382b01a0303780701e0340380f0181b40381f01a01c0606b00e0840680701a1340386d0181a40380c0ce01c2080d00c1940682300c18c158290561ac0682a0c20348282a0be0ac1582b07201c1180d08a0644680d1a61ac5c80d03a3341180d0d609c5180d08a0302e05a0b20341381d01a0702882301811c068450180bc0681d01800c2b = true := by decide +kernel
theorem c16 : R 16 8 0x40780e23a0a41311b01e0608c80f06e0640782901c410798181d603c0c80f0325640711706834c0c8281860d4148350920a41181814422c0c06a22a08c1311303215c0c80f07e0dc0c82d0304426880501e014078050520140780709a0140780301e060878030320140780500a0140282700e0140180f00a04c078370060140180f0304340280500e00c0180f00a0440180500603c028110060340181500a074018050060440281100607c0308900601c0381b00a06c0181500603c0181100603b9180700e0ac0680c21601c0686d00e03c2610901841c0381f01a01c0610500e0840680700e0640c80d09a180748070b20340380d09a01c2c84c1b60341586b01a0d41582909840c068590561ac1582b056184038bd01a1140684d0982040680c0d20340e8950fe0344d80d08a0642b80d09a0a08080d032035060fe1fa0340e8350920344d8271460342280c0720340e80c032474010fb00603c018021f03dc0380300c3d40181500e00c030f3006094038290061b40386d032234018590da1d4038190061b40386d12a08c0185901e1c40380300e0640c8070da00c2c80700601c368030b201c428070b22105f0b815a45c3080324201c0f8070da01c0380703601c5e80703e0181b8070360180b7a701e038780ee1da03c0c8e501e0dc4695703203c0c0eb01e2940784c1d21b40c80f032474078710d83440c85714a324460e616c2acbf80f03215c260e503019c4a82703215c0c89901e1c4388190300527e80300600c0180d00601c0c80302a01c0180703200c0780703200c088030060340380703200c0a80301e06c038190060440382b00e07c0182900e00c038190060a40380f00603c0384501a2540380d00e0640684d01a09c0182700e07c0381900e0640f85700e0640c88d00e03c0381900e03c0c82d00e0640c898f4e0140780501e0140280f00a0140380500603c028130060140180f00a05c0282900a03c030e30061b40180f0303840281301e1040180f03208c0281701c04c0280501e01c0180301e0140980301e06c0180f00a05c010cf006054020bd0060140181100a0440181f00c1fc018060ca01c0d80503600c0a80301e00c0880301dfa40b0df02e0fc0b81702e0586e81101e0440881702e1f40b83f0b21c43a95702e1c4078711320441681602605c0b8581b61640787102e1c40881704a164088ad1220440b80f1781f40706301e03a68 = true := by decide +kernel
theorem c24 : R 24 8 0x100e01c1580d00e03c0c80c27601c0f80d00e0308d8070420340380c21601c0686d00c544060ed00e1040680701a08c030dd01a0ac06835054538a614b01a414150c50560ac1583900e08c068450182540680d01a0740604b01a1140c875018520a314501a0640614301a07029823018504138a301a1140603d01a0740601cfd20140780501e0141480501e00c0781911a0140980f06e00c0c80501e00c0781827e0140b80f07e0140280f00a0140380f03200c0780502600c0280301e0140b80500a01c0180301e0140880300a00c0780502200c0680302a0140e80300a00c0880502200c0f80612600c0380f00e06c0281b0060540180f0060440180efa600c018030060d40680300603c0c8e500e00c038190c84640180f00600c0680700e0640180f00e0640180f00e00c0381900603c0382b00e0640182900e064018290322340380300e0d40180f00e064060a700e0640684d00e0340682300609c0381900e0640381900e0640180f01e0fc0381900e063a780f01e0a41313c27603c0c80f03047c0783f052038830f50323940784103203c0c82301e0d06a8191f20a45c13826e0d41483501e08c0c8742684cc0c06c0ae098248190ae0609880f07e0dc0c82d0313f40280f00a03c0282900a03c0312f00a03c0181900a03c0180f0304b40280501e0140280700a00c078191ca00c0280301e0140b80f07e0140280700600c0780502200c0280301e0140880301a00c0a80503a00c028030220140880303e0185280300e01c0d80503600c0a80301e00c0880301dc8c0180300600c0680300e0640181500603c0d80703200c088030060340380703200c0a80700601c0c80301e0609580703200c0880705601c0f80305201c0180703200c1481825201c0780301e01c2280c12201c068070320343581925a0341380304e01c0f80703201c0c81f0ae01c0c81824e01c0780703201c0781905a01c0c8191320ac0280f00a03c0280f0504940280f00e1340280f00603c0c12300a04c0783700603c0c12100a05c0783f00a0140280504e01c0280301e0140980301e06c0180f00a05c0280500e00c0180f00a04c0180500603c028170060340181500a074018050060440281100607c0308f00601c0381b00a06c0181500603c0181100603bf48030060640180301a00c038190c847c0180f00e00c0180f0304340180301a01c0381900603c0380300e0640180f00e0640180f00e0ac038190060a40380300e0d40180f00e0d40182900e0640608d00e0340605500609c0605300609c0381900e0640180f01e0dc0381900e0640381900e06391 = true := by decide +kernel
theorem c32 : R 32 8 0x40f81e32a07c2219303e0dc2281f06e1140f865030640c78452ce078c684431607c2281f0ca07c2218830e32422184306110c017f06a190be8651ae114ad8570605cc328650c918c108202f6084181790420c4108650320744e82106e1843083104231c188210ca0840e87f0420dc188610605dc8a83503a274301750620c0b98651ae83c3286503a1e41817089a03c0782901e1940781901e0642880f0321e40782d0505b8b680f03203c0c80f0321e4078370685ac0c82906a03c248190f20a0b48190ca194138d70321e4321670321442844d01e03c1480f0ca03c0c85101e0dc0c80f03203c168282c858c078190a203c1681901e064078342c20d46380f0920641483501e190af8271ae0643286504e064288508420140780f00a0140380500603c028130060140180f00a05c0280500e00c0180f00a04c0180500603c0281700a0a4028270061b40186d00603c0c8e500a044078410060640280f00603c0c95900a044078c700613c0181500832c018050060440281100607c0386d00601c0381b00a06c0181500603c0181100603bd38050520140780701c570ad80501e00c078182b20140980f06e00c0c80501e00c078182ae0140b80f07e0140780f00a0141380700a03c0180f00a04c078370060140180f0304740281700a0140380300603c028130060140780301e0140b80301a00c0a80503a00c028030220140880303e0184f80300e01c0d80503600c0a80301e00c0880301e1b40280500a09c1482b00a00c1480502600c028030520140b80500a0141480501e0a87c8021e20140980300a00c1480502e00c1580302a0141c80306a0140181100a0e4018350561ac018150323e4028390523240181900a0a40181106a1240283901e08c019050542740182b0560e4028390060540182900604401828f7a0140780501e030aa80501e00c1381911a0140980f06e00c1a80501e00c138182a60140b80f07e0140282700a09c1480d00a00c1383427a0140980300a09c0182700a05c1387300a014060f70043bc028130060140182700a05c0180c1ae00c0a80503a0986380300a09c018110320b40281d0061140609b0060340681d00a0740181500609c0181100609c57 = true := by decide +kernel
theorem c40 : R 40 8 0x20540a81502a1140a81f02a07c2b81506e0640781502a1140f81506e3ac0c81f03e2b40f81503e15c0a1ed04203c0f84503e15c2287506209c0c8190421e40c85081604c1b81306e04c0983702604c0f81302a04c078110247ac0987103c7a40a18d01e1440a82d02604c0f81502a0dc7580f0a20540a1c502a048d68250220540f82103603c0744d02a0540a81508a0540f89102a0dc0f81506a09c0a81508a07c0f85702a0dc0f8150c207c2c8750ea07c0a82105207c228310ca07c2b8143ce0844e8350a20d41a40b0b0790f11e10be0d8ef1dc3b4760eb1d43a4740e7858398728e48590fe164498590b2160e38ac38a1842c1c30ae1ac648603821ac248590ea1d0df1a834e1843519a30860c3086a2d45825281502a0540a84502a07c0a81f0ae0541b81901e0540a84503e07c0a81f0ae0541b81901e078df81506e0dc1080f03e1140f8570886f42b1bb06209c0c8190421e40c85086e04c0981237204c1b8130260d8db81302a04c1481d0246d4098710246cc091b035e054091ad0520740a87519a324141ab0721240a1a834e0541b8370486841c8143005dc1c8290511e41282504a090d28250420941a82703468c1283704a274128610c20841283504e06c4e8250e208430821048684148491f2080bf91505206c4e86033e0d41a81b0f2080ce43702a0540a81508a15c0a81f02a07c2b81506e0640781502a1140f81f02a07c2b81506e0640f81e33607c0a81f0ae050cc85632e084078452b615c188270320641087903214226 = true := by decide +kernel
theorem c48 : R 48 8 0x81502a0540a84502a0541b83703203c0a81508a07c0f81503e15c0a8370ac8940c81f03c7540f81503e15c0a8c90ae6941080f03e1140f85708888c2b22106209c0c8190421e40c82d0a26f25d81306e04c1b8130e204c1b81f06c8790e81306e03c1b85043604c1b81302604c0981f0260541b83701e1440881302607c0a81502603c0a8143a6054098250220540f82103603c0747901e03c2882901e1910c80f03203c2880f05a144142003f203c0c80f03203c0c85101e0b41a1d10320a41a80f06868c07849032194328270ca274138d70321440c8190f2064284630220dc0883703a1c4088370320b10b2150220dc078510220dc0881103a0440c81101e0440782d0a2070ff1f702203c0880f022098e780f03a09c0887301e0640c81b0f203c0782c8f204c0981242604c098710260dc3821041e04c0a813052074098eb1d6160fa85902a04c3085902a164498150246cc1289d0720542b8590e8831058150ae04c3a20840e0944e8390ea124bc814322184308290514a4092050260dc098130260490181302a049001ff0b21d42c87f02a15c098710c260c2c82d0263ac758590b2054098610b20542c8150260943081431e1843016e2c902c0f81e3fa07c221fb03e1147281f06e1d4ab84503c7e0fb8583ea1640f8570ae1140f86103e1142c8450ae160f98443621843684508862c1884d08a15c228a30621fc268991ae558b616294a050f881506e0540a1ef02a07c0a81f02a03c088590e21643f81f0ae050c680f0a2054168590b207c2b85703e0540781503e160e381e35e1840881f03e0846381b01e03a1b = true := by decide +kernel
theorem c56 : R 56 8 0x80300600c1a8030320ac0180706a00c088070060440380300e0d4018270060d40181f054974038d90060440325b00601c0180706a00c078070ca0a92c8070361946b8030520d12b80708a00c148344aa01c3280306a01c1c82b0d201c1525300e0ac158230060a40383506a08c038350363140383501e01c0c83504601c1a80706a01c1a8410220440881105a0e40883502203c2481107e03c088110220e12824f02203c248110e603c0881b07203c1480f092144078510221f41424d0521fc0887d01e0e41a823036314078348f204c1b83702604c0f81302a04c0781102604c0f81502a04c078150261c40924b03e3940a24902a15c0983704a1440882d02a1640a81304a0440a81f04206c0780e81604c1b24648a04c1b81f06c9092081306e0542b81306e03c2881306e04c1b83702604c1b81f0260dc0a81301e1440881302607c0a8150260dc078150287940a81304a0440a81f04206c0780e97604c0981306e6991a81302a04c1481d02484c098130e20491f1fc3de0540982903a050ef8150260941c8151208f11d8150ae0491c8243460e11b8492f2050ca17b0720a41444d0260dc0983703e1d40983702a15c0983701e1440983702604c1b81306e69c0f81302a04c0781102604c0f81502a04c078110287740a81306e0940881503e0840d80f01d0dc0f81e46a07c0f8371ca1140f864432061072030887ec0f8451ca0791984503e1940f8443b4764228904608bc221b634a0d42285708a0c0bc86508a15c2222d0622743222b1ac8a43286494a04c1b81306e0491381306e0542b81306e03c2881306e04c0983702604c0f8371ca0540980f02204c0981f02a0540980f02a050eb8150260940881503e0dc1081b01e03a1b = true := by decide +kernel
theorem c64 : R 64 8 0x401803004ab4012aa55200c032a700601cd48030221b4248070060195280304600c2c80303e214308850060440d80700601c3680301e01c2c88453201c228030da01c078450ae00c1486d25a019418024fa01c4280701e2115180710a45c2680324201c0325b00e064038bd00e03c038b700e0641a88d00e2f40d8c500e08c0324f02a0240880902202404811012044048110120240180900a0240281101205c04811022124048150220b404839012174018530120440281101e124048170221cc048110120540882d0120240180900a0440d80502203c2480902e0240980852e0140f804512014078090220113780501099c0281b01205c0280300603c0482500a04402811054a840e83853e0741b839038a740e82903a0a40e8230c0a6c0e87f072324302990c20a14b82903a1d4528750d49b4148570709941487f13a0a43582907098c1487f07235c1425919a0e4148230513414a827050a4c1383652209c1a28f04e0d41383504e2845228d04e0b43528b0da09c4e8345120d4138c706a1c43526d06a15c1425706a2343f8350d60d1308cd0520d41a25506a2341a85106a2841a4e701e03c1480f0ca03c0c80f03215c0782d0a0a1c0c85101e0a14228301e064078190ae03c1b850502064078344d6064148190ae0a46485134a0d4078490321940c8570ca844289a50ca09c6b8190a2064288190a2142aa8110220442481106e0e40883502203c0880f0221cc088490220b41c27e4fa0440781101e0440d8d70709940785105095c078490a20a13480f0720a40880f06a0d40d80f09203c2447909e0341527b0189e41586901a0441580d0549dc0682b01a0a93a80d0460ac2c80d0b22113986c4e20340e82b0d62144280d14a0a93782b09a0345e82b0221642482b0d61a93682b0b20ac3582b0b20ac3582a4d60a93482b01e0ac3482b09a3341182b1a60443e82b0520a41582a4be0ac2682b1a60ac15253056134158d305608c1524d082024048090720240e809072024088090120441580900a024028390120c40483901207404811012174048390122140480501099c028390120c40481107212404839070994048130120e41c26300a0a41526100a0a40483900a0a41586900a0e41482301220c0887d00a0a92f8050220440281d05208c0488300a0ac1582301220c0283900a0e42b = true := by decide +kernel
theorem c72 : R 72 8 0x40881107e0440881d0220640880f05a0441f80f0220440883f03a06c0c81101e0b41680f05a0441f81a58e0396280f0920443e80f02209c4d8270fe0416180f03a064468191ca03c0c48f012044088090220240880901200c048050120140880902e0240880902a02404803012014048050220240b80902604424809022044168090360242e8033520141380501e0240880502203c2480902e044398090260215080503e0114a80501e0240880509e014048050360240b80500600c0780904a01408805021e9c088110720441a81101e044078b50221cc088490220b41c2b455a0440781101e0440d8d7072324078510524b4078570221240887305a0a13d80f0720a40880f06a0d40d80f09203a3c81106e0441b81c5820441b8190ea0441b80f0a20441b80f05a1440881105a074088185720440781105a03c1681105a071592ab02203c0880f0220993c80f03a09c0887301e0640c81b0f203c0782c9ce024048090720240e8090220e41580900a024028390120c404839012074048390120240d80857caa4048050120141c809062024098090720240d8131ae0241c83857a0141482a52201414809072014158050120140e8091060141482a576014078090720140e829046024418110fa0141582b046024418050720141c7bd00600c018350060641a2b905600c0181106a01c0180706a6115b80304e00c1a80303e0a95880654e00c039a90060440380300e0d40180f00e1941529d00e11401829068a3c0380f08a1440182906a324038650060d40382a4ee01c1482b0d201c1582b04600c1480701e01c0381906a08c0383500e03c0383500e0641a87f00e0d40d8c500e0d4038351320440884902239c0882d0720441a2b702203c088490220441c2ae54a0440781101e124088730360e40782901e144088110e60b41427501e0e4148230221f40783506a1fc0d8c501e0b4078489760242e8090220240480856a02159809010ac404805012011578090460242c8110920242c81d0fe2143680903a014078090ba014308291920242c8110e60242c8090b20240e81b10a0240280900a1840485901204c0486100a1644228b008a140427f00a2140280900a06c048590089748b86d01216402823008943d3 = true := by decide +kernel
theorem c80 : R 80 8 0x8046720140a80466e01408805008cd199805004cc40280300a0099780503a014528a465a0140881506e0140a80501e054488850b2214198030da0140d8150e200c0f80465600c0e88462200c078045c200c5280f13a0141c8a529200c4280304e0640132500a00c1481911a0141c80310a00c429170d621178803004b7c018a504e1fc018290060a4012c515e0140780502a0140780500a014038050060140180f00a0440732900603c0281100a0540281500a0540283300e0cc0281f00607c0280f00603c0f85700a0440782d00a01193803004c940281101e00c078050220098780300a00c0780503a03c168030520117780300e00c0780703203c1680301e01c1a80301e00c0780301e03c1680301e03c1686d01204404813012044048110120240880901200c048050120140880902e0240881306e0240881306e024098090260240980906600c1980902a0140a8090220240d808602014078045c20140880f0920240b8110fa0240480500a0140880f00a04404817008c340280900a0e4042ed00a00c028110060a40281100a043de80709a01c193226420318f8070220340380c63a01c06807018c6c0385501a1640385901a1343531900e1842c87101a1342c31700e1340686b00e2942c31501a3340331301a0444231101a2140688461cc340684d00e2f40680f01a1840684d228c2c0689b09a08c06819032034062fd01a1340689b098bac0680c5ba0342697e5a20344d80d0460344d899012074048130120240481d01204404809022034048050120140e80904202409809026024088386120240d81d0fe0240e81260e0240e80d0660218280502a0241081c60602408808602024042ff00a2140280900a0e40488300a09c0686100a0741387f0120c4082c300a0317e8050220440281d0120c40e2e900a034022cf01a08c0281d03a08c0281d132084102fa5f20c47082107e0c17b8205ea0840e8210b2164188750ea0c43a82112226c2c81d042164628591720c42c2f3158bc1772ed15a2644d82303a0b4182c303a2697581d060ba40e2da97600c0c80303e00c0180d00601c0c80302201c0181100e00c0381900603c0181f00607c062e700e0cc038190ca7340181103cb94038190ca0cc0181f00e1140181900cb8c0381b004b84038025be01c0180703200c1480703a03430807018b740380d01a08c062db00e064072d900e0640c8e500e0640780703201c0c81904601c0c807032104088110220416b80f03203c0781101cb540883f022044302d30c20644e81112203c088110e22440d86101e2943f80f02203c248110fa064262d1030b3c0782d0c0b344e2cb0320640782d01cb2268 = true := by decide +kernel
theorem c88 : R 88 8 0x4048110220b4048130220dc0481d012044018190120440280f0120440281101e0b4048170220fc0481101204c0883701204408809012009b080900a02408805022039ae80902e024098090260240980906600c1980902a0140a8090220240434500a0119a8050120440281101205c0232100a0240281d010be40280300a0440182700a044028110da0240e809026024048090220740680900a0240281d0120840481301204c0481d024d6c0481d01206c0987101206c0e83301a0cc0434d00a0540481d0120240481b010d9c0e365008ccc0280900a0e40488300a0340280900a07404831038bdc02827018d8c0280f0120740281d04e08c048310221c40280d008b5c0682300a0740281d05600c0c80303e00c0136101a00c0181103201c0180703200c0780303e00c0f80c6b201c198070321941980303e01c0c8651ca00c088186be01c22803032019a1807004cc40380f0061840c87f00e00c038190060a40380c63a01c1380d0c201c0680d0460317a80701e01c0381900e0640c82300e03c0381900e064072d500e0640c8e500e064038191060441681106e0440835d03a044168190220b4078110220440e81b032044078110220fc1b81a6820399780f02203c248110fa0998d80f03a09c1181d0ea03c0c80e5aa0641180f05a03c164a502604c0935b02604c3881306e1c4ec3590260540982903a04c098710263ac098710e25742c85902a04c3086102a1618b815024c1c1289d0721d40a8570b21d1ab35502a15c098746a4d441c875192051739145a616414828b02051a781506e0540a34d01e07c0a81f02a03c0881506e0541b8590e21643881f0ae0517280f1224740f85903e0543881f02a0840a8190b0c540f3050c21840f81f01e2440f89104203a4781105a0441b8110220740881902203c0880f0220fc088370220dc0e34b0361fc0c833020b940782d0f20699e80e65603c0880f0221f41331301e0718182703a03c0c80f03203c1680f0592940434901204c043470120440480868a0240434301201404804682024188090c21619f8090c204c38809026024308130e2024308130e2024308850660242c80502a0219e8050322118880501e021808050c24519d8091061845c80903a07402885008c9c048050724546480910601442805010bfc02839012164302f3008b8c0286110a34c02839008b1c4c = true := by decide +kernel
theorem c96 : R 96 8 0x80700a01c018070060140180f00601c0380300e00c0280d01a0340380d00e00c0780700e11c0380301e01c0380306201c0380303a01c0380701a0f406833054614063a101a08c06373018104068229ce00c0180d00e01c0181700e00c0339f00601c01807006019ce39a73200c0339700601c0139500e00c0380c72601c0680d01a0340680672203c1f80700ce3c0880700e0740e80700e019c48230dcb7419252304e31c5823044e11b88230457640380500a01c0580b0060140180700e02c0380300a0340680b01a0340680b0060840380708e0240181b00e02c0181f00e01c0338900e00c0380901a12c068330546040682301a08c0636f0180bc068229fa0140280500a01c0280300a00c0280300a0140280700600c0280300a00c0280301a00c0280300a00c0280300e00c0380300e03c0c83d0320cc1a95b19a18c0c8e30300fc0c9aa8c600c018030060340180703200c0780700603c0380300e0640180f00600c0680700e0640180f00e0640180700601c0c80301e01c1580706a00c148070060a40380300e0d40182900e0640638700e031c280701a0341180304e01c0c81900e0640c82d00e0640c000ce603c0782904ce0c0781901e0dc0c80f030e040783f052039bf37d030dec0781901e064ac80e6f20d1bb819050dd41a82906a12414823030dc9b88186dcdb411827172064718570320643c857030109b54fd0220440e8110320440781101e1440883f0220dc088370361c40d8330323940736901e15c0882d0220fc1b81a6920399c80f02203c0882709a03c0e82703a03c0c80f03203c07463012044048130120440880901200c048050120140880902e024098090260240881306e0240881306e0240980906600c1980902a0140a8090220240480500a0140780900a0440481701206c0486100a03c028a500a03c0481100a0440784901205c0887d008c8c0280900a0e4042fb00a00c028110060a40281100a043de = true := by decide +kernel
theorem c104 : R 104 8 0x40180500602c0580500600c0180f01600c1080300603c0180300600c0180301600c0588674e02c018030060240384b00ceec038324b863c0386300cdf40303700e08a1080b02e02c0b80b01602c0580b0160140480901602c0b80b02e02c1080b04202c0580b0160140b80b01202c0580b012024128090160240139501202c028050220f4083b9020b940818d04616c0784102208a8980500a0140280700a00c078050060140b80f07e00c0280500a019db8030060140b80300a009d780300a00c0281d01ced40180500601c0180676600c0380302200c0c86f0320c92d18b04618c0c37b030ec40c8e2a7e0340280701a02c0580500600c06887014ebc0580301e0340684700603406393006034018030160341880d01a0340580d01a034068090560f171833054eb41525905608c153770540d4158229760240480903a0240b80901206c0680900a024028090121ec048170120240688700a0240280900a0840684700a0340280900a09c0480501a0140680500a0a41e2e10660a1d58284ae1a42d8280660a41d4fd0120240480902e0240481101a0240281d0120140480875202404809022031d38050120940280900a031c980503a03c1f80900a0740880900a0340281b01e0240280f0120140680501a0a41e2df0660a1d28284aa08c2d8286ea0a4715c301602c0580b01602c0582101605c0180b01202c0580b01602c0582101605c0180b01202c0580b016094058310120140480b01201c0e83101202c0f80903600c0d80f07e0240880b0420240181d096074198383120742d81d0460642081d0757bc0380500e00c0180500603c0180700e00c0380501a0340680d00e00c2180700e01c0683d01a0cc15187018e8c06823018e1c0603101a089b8 = true := by decide +kernel
theorem c112 : R 112 8 0x100e02c0380300e00c03807004f7c0580700601c0180500602c0680d01a01c068070160840380708e01c0482100e00c0381d00e00c0381d00e01c0380d0960341982a352031ee80d0460341180c0ba0341151300600c0680700e00c0b807006019ed80300e00c0380300cf61eb3d500601c2a80300e009e9807004f440380c79e0340680701a034068070aa0841f80700e03c1080700e0740e80700e019c4823078bf41925e34cf31e58230441682c8230457bc0380900e01c0180500603c0480700601c0180901a01c0680500e0140280700e01c0385500e01c0683d01a0cc1519b018f24068230181140683b01a089e480b01602c0580b04202c0b80b04202c0b80704202c0480b01602c05821016094058210160940380301202c058170160c4058250160c40480d01202c0481b00e154048110160840481b00e15404811016084048070420742581d0660e0cc81d0460741184d0820741d68902e05c0b81704205c0783f02e0440b81702e0841280f0220440b8250620440e81102e06c2a8110420440783f05a0f41683309065c1185b11a1041683a7920140180701602c0380300601c05807006034033c70160340680b00e01c0580304201c0384700601c033c500601c033c300e0240684b01a0cc1519501a18c06823018e0c0603d01a08a4780500a0140282700e0140780300a05c0780300a0540280500e00c0180f00a05c0180f00a00c0280301a00c1280503a039e080300a0740180500608403847006019cf80300e00c0780301e03c1f80302200c0780302200c0c8230320cc1a19304618c0c3bf0300ec0c83ad3e01c0180500e03c0380b01600c018070121ec05807014edc0680300a01c0780b01a0340580700e11c0380672e01c0580304201c0281d00601c0281d00601c023bd00e0240683d018b9c1519101a08c06823018dfc0603901a08acb = true := by decide +kernel
theorem c120 : R 120 8 0x40581701602c0580b02e02c0b80b0160140580901602c0580b01605c0288b0160240584302e02c0b80b02e02c058210120240480b0160840582101206c0481d0120440584302e47c048070aa0240580900a0441e810612040da8110460741184d0820441d64701602c0580b0160840580b01605c1083f00e02c0480b01602c0580b04a019fa80b01202c0980b0160c40580b062081fb80901a0240580900e11c0480701e0743980902e02c0f80900e0749f81c60e0e0d981d04607411069082074115c300e0140280700e02c0382100a0344580300e029fa80b01600c028770ee024068067e600c0380900606c0380708e01c0480700cfc40280b00e024038070aa0342580d066210d880d0460341180c0ce031f780d0454fc0580b01602c0580b01602c0582101602c1080b0160840580901602c0580b01602c0080b01602c01805006014013d301602c0483d010fb4043050106bc0482301208c0384101208a3c8010020040081500200400801002004218030020040080108607c8f80100204c0f8010060040080103e0042181f0020040980100600400801002001f280b1aa02c0180b004f441084b040fac103024cc6b41082304208832840b2e02c0580b06202c0b80b0160840580b01a02c0480b01605c0582101602c058310161dc058090160340780d08e02c0580901a0240e80b0120340480b0120341c83c6020cc1c3e90709941c8230d61041c83aa2602c0580b01605c0580b04a02c0580d0160240580a7ce02c0580b04202c1080b0ee02c0480a7ca02c1882107e02c0480c79e0241081701602c108210160240680903602c0480d0120341c83c5fe0cc1c3e307098c1c8220c21041c822b860340580701a0240480d00602c0180925e034018d501202c1080d01a11c0580d018f3c0480d0120340e80d01a00c0480d00a034068090160341583d10a0cc153e10549841582305608c1505f05608a73 = true := by decide +kernel
theorem c128 : R 128 8 0x40380900e01c0180500603c0480700601c0180901a0340380d00e01c0b80500a01c0380f00e01c0385500e019c780700e019c880d0de0341982a3860321b80d0460303a80d0760341148f00e01c1580d0190fc0385f01a01c0643d00e0340380d0d601c1180d00e0342686c87601c3680d09a01c068070da0340380d09a01c5e84c8720342682b0d60341580d0560ac1582b0d601c5e80c86e0343580d0520a40680c79a0344d84d1320340638d01a26c2689901a1ac06434dc21b21943085d0b21542884d0921142119907a0e83f09a1b42641b0da134368411290644a8230d905a0a41309a1ac2686a82103c668490da08c268750ea132043dc79613451874790e81c584d0ea1d46682c81902a9f80701201c0380300a00c0780900e014038030120340380d00a01c0280500e01c0380700e019c880d0de0341982a37e0320480d0460303980d076034113c900a0140280500e0140180f00a05c0180f00a05c0180500a0140380300603c0281700603c028110060140180d0060940281d0060440281d0060140182100e1540181b00ce440180703e00c0880301e00c0880301e0641e8190660d0de8230c6062038180e20641d67302e05c0b81704205c0781702205c0b8170420940781102205c1283102207408817034e44088212da0440782d0de0b41984837608c2d4050820b41d3b301602c0580b01602c0b82100e02c0480b08602c0580b02e02c1280b04202c0380b01202c058170160c41040301602c0480d01202c058210160841083f01206c034010120440582101201c0480b01201c0e84b03a0cc1c1b903a08c0e85a0de1040e83ac620340380500a02c0380500601c0380701600c0280d01a0340480d00e14c0480303601c0480303601c033ff00e019ed80900e019fe8050160240480700cfec0683d01a0cc151b701a08c068230181b4063f901a08a9f = true := by decide +kernel
theorem c136 : R 136 8 0x4028050091e40281101a0144580300a00a3b8050060140181b00a2040180510200c0280300a00c0280301e01440803102034068050ce00c06803022044018027ae00c0139b0460f4361cb0d90ec354750da08c360850460eac081102222c084728e20440746f02203c0881b0211b40788101e044078110aa22c458108d603a34855102039ef3d501e039cc8230789c0e44668ca08c110a010608c1d42100600c0680700e11c018070061540346300601c0180700601c4080304201c178030ce01c0180701a22c0380d0aa01c0680d01a01c0384700e0740385500e01c5b4608be01c033971264c4263170d624c2641b09a24c2608112657ad68088ba024048090120240180500a02402809012024018210aa1cc048050ce03c04805010e540480900619c3380900a19c048050120140388100a0240280900600c028047a608c1e8a48b62918a8a438e1b4208a504608c1d58100600c0180301600c0680301201a2c80b006084018068ae00c03809004e540180900d1540580301200c0580a8960240180901200c013d100601c378068a60198926e38a01a0c8070460183f80704539c7780701a11c0381701a01a2880d00e0322780701a01c3b8810a91340382101a01c4080d1161dc3b8071020322580d1160441f80d08e0340680d01a0322180d01a0340680c79e034063930460f1888330d51243526d0d608c3507b0460eaec80d01a0240680700e0322380500603c0480d00a01c0180c88a0240680c8860340680d01a0340281101a01c0281100e0344580500a0340380701a22c0680700e0344582b078c3c1982a4d60aa0882b0460a83c82b1660ac1158101a00c0380d016034018030120140880b01a0240580702e0340684700e0340380d0160340680d0120340480901a0341586e61a0cc154410549a41540f05608c150770560ea26 = true := by decide +kernel
theorem c144 : R 144 8 0x40380b006014038070051c40580700e00c0280b01a01c0680693a0240380300e01c0180703a01c0380700e0342580d0660a8ef80c85a0341180d0460304a80d07502c0180301a00c0180708e02c0181700601c2a80300e00c0180300e06c0580300a00c0480502202c0180901601c048030120240180300e08c0383d00e0cc061dd00d0ac0382300c24c0383a94a0340380500601c0280301e00c0380700601c0180501a01c0680701a01c2a80300e01c0180700e01c0380700e01c0683d01a0cc151db0190a40682301829c0649b01a0ea1b8030060340349900e00c0b80700601c0180700601a3f4768de00c0346300601c0149700e00c0380c89e01c068070192540680d00e0440380703a01c038067b601c034930460f18e8324ec7621e42704608a4848f0460eab58030060340180300d2340580302e00c0383100601c0180300601c1080b00601c0480502202c0180501601c048030120240180300e08c0386f00e0cc061d700d0940382300c2940383a91e01c0480700602c0280301e0240380500e00c0348b0120340380d00d2240280700e0140880700e22c0280500e01c0380711601c0380700d21c0686f01a0cc151d501908c068230182440683b01a08a7380300600c0648500600c0348301600c0b80700600c0348100601c0180b00600c0580900a0440580301202c038090060240480300601c1180707a01c1980c3a601a108070460184780731529404855012044048090121ec048170aa0fc038090091fc048050120240880902201c2a8030aa014458090ce0440280f011154048170120742a47d00a1dc0280900a0240382100e1540280f0121540e87300a0440486900e01c028067b20140239d0460f4263184e47342647b09a08c260870460eb9c = true := by decide +kernel
theorem c152 : R 152 8 0x80500a014028050160140b80500a02c0580b0061dc0180501200c0880900a0740480900a074028030112e40280900a00c3780306600a598024fa08c2d80215600a5b80307513408811022044168390220d40880f02203c2481107e044088389692cc0880f02203c248110e606c1c80f05203c248510220443e8490511040783905208c0887d01e0d41a88d036314078490912ec0580b01602c0580b0160840581700602c0480b02a02c0580b01602c1280b02e00c058090160540580b016094058310120140483101602c1080b0420240381d0620241080b01206c0180f0120840181d096074198383ce0742d81d0460642081d04586c0680300601a5880b00605c0180695e00c0180695a00c0380300600c0380301600c0b80300600c0480502202c0180900602c038090060240480300601c1180704601c1980c3ca01a198070460184f80707544c0380d01a02c06807006024028110160340480b01a0340580702e0340688b00e0340380d00e0340480d0120240680d0560f1918330549ec154ab0550c4158230542741583a89a00c0180700e11c0580302e01c0180700e1540180d00601c0380d00e0342380b00e0324c8070120140880b00e0240580700d1440380700e0240380901201c0380d046034253210660313c80c85e0341180c1360341d55501a00c0381700e01c038070091e40180700601c0180701a01c0680695201c0380700e01c034a700e01c0380901201c0380d0460341982a3c60321f80c94a0341180c1320341d46300600c0680708e01c0181b00e00c1080700601c018070f600c1080708e00c0380300e00c0381701a11c234a300e0340380d01a0340382100e11c0380f00d2340381100d2840380700e01c038070d20898f8330d07843449f0d2188540970460eb02 = true := by decide +kernel
theorem c160 : R 160 8 0x27482705209a734e504e0d27182706a09c1a4e104e0fc148271221aa6f86d04e1c41a4dd06a4b45287106a1ac1a8f90ea0a41a4bd0520a46389106a1ac1a3e119a1fc144db06a0d1d283518a3e41a82d0693629481702e05c3981706205c1381702205c0b81706135a6981702205c128309960440e4c302205c3981c88e0441881104e1241e329066121438230b42ec20849164fd404809012024058089ae024048030120240281101202402811016024128090120240580904a0226080b0120240580904a0240180904a014258049aa0141980450a0142d0b9082014598050452ec0180300602401811006014014d30120240480300a00c074c90060140280304e014018049a200c0380301e00c0180300603c028030060140880300533c0383d00e0cc0328304618c030b700d334038b300e08a9481702e05c0b82102e03c0b81102e05c0b82104a03c0b81102e094184c70220725f81102e06a228110420440782d07a0b41984850208c2d0b50820b4593c90120240481d0120240480d012014048050120840e4cb0120240481d011324048050120140482503931c0280c8860140481d00a034028090360140d80903a0140680501a0741484a64e25c144c5052088598410522cc14822b020140280504e0140680500603c0280300a00c0281b04d30c028050193040180502200c0280300a044134bf0060322180300a09c0180d0060340180d04e00c0180f0060740182706a4d1928330692f4508630682c41a93306a282cb80b01602c0580b01602c0b80b0160840580b00a02c0480b01602c0580b01602c048870160240486f0112ec048330112d40427f012168568410120e9d9 = true := by decide +kernel
theorem c168 : R 168 8 0x20240480901602404809016024058090121ec0580904202404809036014978050160241080501202c77809012024048050120141e804672012818049d20114a84f0b6010658050751e4048090120240d81d01a0240280902e014048090f60240b809012034438050120140480902e0240e81d1760141080d08e0140780903a0140880903a014068050120141380900a0340280d00a0141483c66e0cc14501050a4c3485b0503241483ac0a0240481101206c0e8bb01201c0480502203c0480504e024048090360240d81d01201c0480502209a7c80900a0240d80901201a7880501205c0280900a01a2880501206c0280700a01c0280502209c5082726ccd4198269ce2843182618e09c7f60501a02c0380900a0340180b006034024ff00602c068050160840680c9fa0240680501a0327d8030120340280d00a0340682b094ccc1982a9ca0a94882b0b60ac1182a18a0ac1d4630120240480902e074048090220727c80d012014048089ea02404809022032778050120940280900a032278050220240280d00a06c0481d00a03c0480501a0140680500a0741483c6620cc144e3050a3c1185b0513dc1483ab02024048090f60240b86707e024048030120127a80900a024048090220440185500a014048250360140480902e0243381d23e014128051020140780905e0743c8050220242e8050ee0140480501201401805006014023a90460f45232d1493cc5228d0da16c520c10460eb4f92f01221c054f09de0140486701601c1080900e0140380525e0140580500e0140280b0ee02443805011301d382307a212768850662126f8845162142d88417e08c1d42101202404809016024048090123440580902e0240481d0120349780501602412809016024048110160240580a89602404817012024048051aa0240283d0093ac0232b0093740228904616c020bd00a08a7e = true := by decide +kernel
theorem c176 : R 176 8 0x202c0580b01602c0580b01602c0580b02e02c0582101602c0582101602ca080701202c048ef01202c0580b01202c0483d010d240452f011454042a101208c278410120ea1b80b01602c0582106202c0583101a02c0480b01605c0582101602c058310154840580901602c0b80b0620c29480b04202c1880901e0329680902202c1880b0160240680903a02c0480d01202c0480d072089a38330714ac1c29f0721686c8410720eb0d80b016094058210614a40580b04a084058070160240e80b01602c1080b0420c40580b01601a9380b01202c1080b01602c1080aa3e02c0480b01201a288090160840480701202c1280900e0741181d094d144b81ca26074110d70820741d5d901a0140380ca4e02c0680500600c0651d28202c0180d01913c0480301e034068470060340180301a0240680d08e0340680901a0340480901a0ac1e3430660aa8882a53a0ac1182a1aa0aa9282b07539c0580b01605c0581705e0fc0580b01602c0280b01202c0580b0420940580b02e0141780b01202c058170160bc188bb016084058310120440486703a1e40481101605c0580b0120240480b01200c0480a7ce0240282307a1819f860a461814d8610461b4208230759ca90804a3d474a080b0ee0c40280b05e00c018770160bc0580b01200c0787701200c0880d0ee22c0187700600c0480d0ee22a648090ee1d9d780915208c1e88506621286884532214118841a22128d82307544c0580b01602c0580b01602a8c80b0160840580b06202c0580b06202c7780b01602c0580b04202c0580b01112c0480b01602c04801014f940486f01145c0433d01142c042970120886784101208a6851503a0e40e5130720728881d0520741450f03a0fc1c81d0fe0e464860a1a1841450b0523243050907244c388390521ac144c50720e4488710521ac148387c60e43e913050eb46688d0c141c1482d05141289 = true := by decide +kernel
theorem c184 : R 184 8 0x80f01d52aa454701e062a280f03203c0c95942a84c0783f14a03c265430da0640782d05a0640781911a1fc3651b032292664b72fe1245195701e31c0c84d030fbc4a87f04e28c0c8187620644e89d0320b40c898a7e02c0581701602c0b80b0160140481101202c0581701605c0581701605c058210160840280f0120440481101605c0580b01602c028170160240580b0160240482501202c048028ba0240580500a0441e810a82041a78103e208c2d80f0820441d60501602c0580b01602c0580b04202c0580b04202c0582101202c0580b01602a9f80b01602c0580aa7a00c0280900a00a9d80901602425808a72021a68083de0242d80904601c2080907523c088110220429c80f03203c0781101d4dc0883f022044308610321442881101e0440887113a06c3080f0521fc0781101e1240887d0321322d8187da4543f8611720640c8191322740782d01d4d26880b01602c0580b04202c0b80b01605c0380b01202c0580b01605c05825016084058070160240581501605c0583101602c1880901a0240580903601c2380902202c1080900e154048170160240381d096074198383da0741181d0461342081d0758140580b01602c0582101602c1280b02e01c0580901602c0580b0160940582101605c0380b01202c0580b06202c1280b062024068090160240345701202c0f8210120440380f03a1cc0481101607c0b91f01201c0e86f038d2c1c1eb03a08c0e8221c61040e83acba0140280500a01c0280301e0140180f00a05c0180500a014038030060140b80301e0140b80300a00c7780300a00c0880503a00c0280300e00c088070aa00c0380300603c0181100603c0c83d0320cc291e904618c0c0e10314cc0c83ab86044088370220440e8110320440781101e0b40883f0220441b81d0360640880f05a15c0881107e0dc0d51701d3ac0781101e1240887d04d14c0781c7d609c1181d0ea03c0c80ea620641180f05a0b273 = true := by decide +kernel
theorem c192 : R 192 8 0x103606ab957103a06ab781b04e06c1387f0360fc3086103a35c6b81b09a1841381b0362443881d0c2292764d49764542486117209c2682703a0743a87f04ceec8a89d09a08c1382d04d5b25280500a0140280b00a05c0280501602c058090120140e8030061dc0180501200c0880900a074018050115540280900a00c1e80306600956802ad608c2d8021e200aa58030751340280500e0140280301e0140280301e02c028170060140280500a0140156300a02c0281700a02c0580aa3e0140480900a06c02808aa60140480500608c0184b0060cc012ab04618c010ef0055240183a9fa0140180700e02c0382100e02aaf80300602c05802ad201ab380901a01aad80900e00c0380900604403806aca00c0380701201c0684b01a0c9541fd01a18c068230183b40654701a0ea4780500a0140256300e0140180502e03c0180500a0140355d00600c0281704a00c02802a3a00c0280f0060140e80eab200c0280300e00c0355100601c0180301e03c1f80300603c018110060641e819064a98fd8230c6062b0818a8a0641d5d901602c0555f01602c0582f0155740580d00e22c0480b01602c1780b0160bc0480b0121dc458090160240582f0120344082f012029fa8090160bc1280901a1544554f01202c2a809014edc0680d0460f4301f50c208c308230c03a4355430460eb028110220740d55b02203aac81101e044338110aa2040781107e03c0882711603c0e82703a03c2a80e7e603c073b521a0f44683325955c8686311839c869607be00c01554aa601c5380302e01c01806aa200c0380300e00c0385511553c0182500e1544080300e00c0780700601c0b87711601c3b8070ed3425c80701e01c2a80702201c2380701e01c038067e201c033b304612c268325447cc2654d09a08c260e50460eb23 = true := by decide +kernel
theorem c200 : R 200 8 0x4048090120240481d01205c0380900a0740481700a024048090121540854f01205c0380300a154128090420140480902e0240e80501a014088090620140480704201c2a8050220240e80701e01c2a80500e0740281100a0741483d098d5c1420d051614268230504041483ad6a05c0b81702e0c40b80f02e0440b81702e1523582101e0440881704a0c40881d02205c078550220c40880f0e61241e88c6aa1210558308223411849074f240580b01602c0581701605c0580b00a02c0481701610c0580b01605c0581701602c0280b01205c0584301605c0581701602c108090120240b80b08602c1080b0420240d80903a0240346101205c0581f012084023bd0221bc083530208240882303a0887f84102208b4484308610c2184308607c0a58102a10c2184308607c0a9390ce10c2181308a40c0b89f03e07c1057f0422da2f82307a231a892c40e08c1d88d0443f4203c901602c1280b01602c0582500602c0480b01605c0582501605c058210160840582500603c058210120440582501602c0582501600c0580901602c0580925e024058090060240580900606c2581aafa06c1985c40a06c2d0fb08206c1d5c301602c0580b01602c0580b02e02c0582100a02c0480b01602c0580b01202c058090ee0240580907a022b98090660215a808af60242d0f90820241d3b301602c1280b01605c0580b01602c0180b01202c0580b01602c0557901602c058050160240580b01602a7880b01208c0484b0115c404833010acc0485a1ee1040483a84200c0257901600c0280300600c0780300600c0780b0060840180300600c0180301600abb4ef01221c018cf0060240180901200c0383d00d5bc0383256080c0386300c3d40357500e0ea47 = true := by decide +kernel
theorem c208 : R 208 8 0x81702e05c0b82102e03c0b81102e05c0b82104a03c0b81102e0941881103a0440b81ab360441081101e0b43782d066121108230b56642082d074e740b81702e05c3982102e03c0b81102e05c0b82104a03c0b81102e0941881103a0440b81a90a0441081101e0b41e82d066122cb8230b44942082d314ecc0280500a0141380700a00c0780502e00c0780502e00c0280500a01c0180301e0140b80301e0140b80300a00c068030220140e8030220140e80300a00c0d80690200c0d8070aa00c0380302200c0780302200c0781907a0641983443e08c31818246062ca8190759cc0b81702e05c3982102e03c0b81102e05c0b82104a03c0b81102e0941881103a0440b81ab260441081101e0b41e82d0661210e8230b56442082d074ecc0580b01602c0580b02e0840380b01202c0580b01602c1282500d57c0580901602c0583104163c0580b0420240680901602c058210420fc04806b1a0240582101201c0780901607c0480703a12c0e35b07084c0e82303a1688584103a0eaec81702e05c0b82107e05c0781702205c0b8170420940781102205c12831022074088170361540882107e0440782d07a0b4ec8484221fc111090820b41d3c901a01c0180500e03c0580700600c0380aaba01c0580d0060140380f01a0240680714e01c0346301201c0384700e00c0380503a0240181100e012c580300e012c080901201c0683d018d641520f01a08c0682301841c0658901a0ead682504a0c41082104a03c1281b04a0bc1082104a03c0881b04a0841880f03a0741881b0aa06c103f703603c1183d0fe574645870fe088818410460e9d9 = true := by decide +kernel
theorem c216 : R 216 8 0x100600c0680700e11c0181700e0d40180700601c0180700601c5380304201c2380300e00c0380300e05c0684700e0340380d01a0340380f00e1540381100cffc0381100e01c033fd00e01c3483d0c20cc3422f0d16e4348230984cc1183abb20140280500a09c0380500603c028170060140b80301e0140280500e00c0180f00a05c0180f00a00c078050060340182500a0740180503a00c02803042019ff80300d24c018067f600c0780f07e00c0780301e0440181907a0641983445a08c31818b6e06098819045a240180300600c1a80d00600c0781900e00c038190c84640180301a01c0381900601c0c80301e01c0180703200c0780705601c0182900e064018290316d40380300e0d4225b300603c0380c92201c0c80cb6201c0680d04600c1380703201c038190320b40381900e0640381900e0637080f01e0a4135aeb5a03c0c80f06e5640c80f0304b2d582901d622ba818ac203c0c80f032564075a90694940c8289ee0d41483509169ad280f1220624d48f030fe2d187f04e3840c857032064168790320b40c5a0a7e02c0580b01602c058170160840581700e02c0480b01602c0582101602c1280b04a01c0580901602c0580b04a02c1880901a0240580900e0c40480b01206c0348d0120440582101201c0e84b03a0cc1c22703a16c0e82225e1040e83ab8605c0b81702e0840b80f02e0440b81702e0841280f02e0440b8250620440e81102e06a458110420440782d0de0b41984844a08c2d12b0820b41d39d02e05c0b81704205c0781702205cd681702e0841280f02e0440b8250620440e81102e06a448110420440782d0de0b419848b3e08c2d1290820b41d3b300a0140280500e0140180f00a05c0180f00a05c0180500a0140380300603c0281700603c028170060140180d0060940281d0060440281d0060140182100e22c0181b00d21c018070060440180f0060440180f0321bc0c83306888c118630316740c1270320eb2e = true := by decide +kernel
theorem c224 : R 224 8 0x101602c0580b0160840581701602c0b8070160241080b01602c058170160940582101601c05809016054058170160c40580b0120340480b0160840582101206c0384701201c04821016024033c303a12c0e8330708e40e82303a168a184103a08b0280b01602c058030160240580b01602c0580b0160940180b01202c0580b01602c1080900a0240580900a0240580900a024058090060742581d43a0e4d381d0460750d8194320750b47900a014068050060140b80f006014028050195e40156300a00c028170060140180ca4e00c0281d04d3e40181100a09c0180504e00c064990060340180d0060440180300609c1a83c6c24041a2b92c66341a13d0696bc1a942b020340280301601c0380300601c0380b006034035c501a0240680714e01c0480700e0d40180700d70c0480303601c0384700601c0480900e0341180d0660a91a80d0c60341180c276032d680d0753440581701605c0581701602c0581701602c028090220240580b02e02c0b80b04202c1080502e03c1f80b02e0240880b02e02c0580b0155dc0281701e02c0480b02e02c058090120940480b01200a4b8090160140281107a042e08106be041198230b603c208110759cc0280500a0141380700a0140880f0060140280500e00c0180f00a00c0780502200c0280301a00c0281d0060140180692a00c0780708e00c0380301e00c0180f00603c0c83d0320cc1a5bf14218c0c1390316d40c8feaaa0440881d03629c0880f02203c0882f02229c6780f02203c0882708e03c0e82703a03c2a80f0a603c078a107a1fc198c8b7a1fc3188c26e2847f39d01a01c0280700601c0280300e01c0380300a0340680701a01c2380300e01a5380300e00c038070060440380700e01c0683d01a0cc152310196ec068230184d4065b101a0ea26 = true := by decide +kernel
theorem c232 : R 232 8 0x2044088110220b4248390220d40880f02203c248b50220441c57aad60440781101e124088730360e40782901e1440880f092144144ab01e0e41487f0221f40783506a08c0d8c501e0b40784897602c0580b01602c058170160840581700e02c0480b01602c0582101602c1280b04a01c0580901602c0583104202c1280b0620829480901a0240580900e0240580903601aef80902202c1080900e0742581d0660e16081d0b6074111550820741d605016094058170160940580b01602c0582500602c0480b01605c058210160941083f0160940180f016084048110160940580b0160941280b00602a9f8090160940580b0113fc0480b01200c0480b01200c0d84b0357740d83257c8fc0d85a2a21040d83ac6202c0580b06202c0b80b06202c1080b0160340580901602c0b80b04202c1880b04202c1880aad202c0480b0160840583101203c064fd0120440583101608405831012074064fb012074058310120340480b0120341c84a6ce0cc1c5db070af41c85a29e1041c83ace602c0580b01602c1282100e02c0480b01602c0582101602c1080b04a01c0580901602c0580901a0240580900e0240580903601ae680903602c1080900e0742581d12e0e2ec81d0b60741114d0820741d4fd04a09418821042092e2825036092eb82104163c12566a7a06c12821061752e981d06206a4e81b042069e3823094d944b5d0b9e08c2d14b08208c1d3b300e02c0180500e01c0580700e00c0280b01a01c06806b9a02c0380900e00c0180702201c0380701a12c068330548f4065cb01a18c068230185240683a79200c0180d00e01c2380302e01c01806b8600c0380300e00c038670060840358d00601c0153b00e00c038170193f40380d00e0340680d00e0840385500e0440384700e0440380700e01c033c50461b9b18325748eae45c7046188a31450460eaf7 = true := by decide +kernel
theorem c240 : R 240 7 0x10160940581701602c1280b01602c1280b00602c0480b01605c0582501605c0582100603c058210120440582501602c0582501600c0580901602c0580925e024058090060240582501200c0d84b0357cc0d8330b892c0d8230da1040d83abb20240b80902e024048110120240180900a044048050120240b80902e0240b809042014108050420140880902e0240480300a0140880900a0240280700a024108050120140188100a00c0280502203c1e80ebe2039b48264921b42d80f08203c1d6050220441b82d0220440e8110320440781101e0b4288110220740d81902203c0880f05a1e40d52f01d40c0781101e1240887d04e1340781d04e1fc088e101e0640c88d0323940782d01e0b25280b01602c0580b04202c0b821016084058170420fc0380b01202c0580b016084058250160840582500e02c0480b01609405831016094058310417bc0480d01202c0481b00d2bc048110160840481b00d7b4048110160840480703a12c0e83307091c0e82303a088ae84103a0eb6581702e05c0b82102e0fc0781702205c0b8170420940781702205c12830bd60440e81102e06af48110420440782d0960b41984848a08c2d15b0820b41d3c900a0140280504e01c0280301e0140b80f00603c0281701e0fc0180500a0140380300603c0281700603c028170060140180d0060440281d0060440281d01e47c0180500606c034ad00606c0385500601c0181100603c0181100603c0c83d0320cc1a24304618c0c15903179c0c83adc205c0b81702e1cc1081701e05c1f81102e05c0b82104a03c0b81102e094188110397940881703578c0882102203c1683d05a0cc2424104616af084105a0e9ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (cs c144))) (appendSafe (appendSafe (cs c152) (cs c160)) (appendSafe (cs c168) (cs c176)))) (appendSafe (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (cs c208))) (appendSafe (appendSafe (cs c216) (cs c224)) (appendSafe (cs c232) (cs c240))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 8 0x8110220440881d0220640880f02203c1681107e0440881d0360640780f02203c1681107e06c1c80f05203c0880f05a0443e8262120743987301e0640782d03041c161050a21bc2883316815c1185a0261042883b0a208ab582104220c188302060841f8310420f88082103a084418310603fc108910603f4100fa1f2074100f71061f4410f5062208798381e20e44181d1321ac5c81c1dc3b40e8730e60706582309429c190800aa08c11823044044208230456b4088110220440e8110320b40880f02203c1681107e0440881d0360640780f02203c1681107e06c1c80f05203c0880f05a0443e8261d603c0e80f05a0707482c1ce0606482d0a20f4288331681441185a0161042883b0a208ac080f01e0a4130e501e0607180f07e0640783f03203c1480e1c037c0c8e501c3740c0db01e064078341b20d4628281ae064140d506a0a40c0d21a22e40c0ce19a060658181920b41183c1460c83f04f046188630c401001c11822b2e0b06182d0643005f0bd0582ec1685105a1405c82d0464aceb92b3ae5d05b9770664941992a16a1441982c1665d85895215c2b0559d52224acd1972152140539b90465d052850146750509250461441185013d4a04e8491cc26c2409812e1204a84916a1245a09309208c7391109249caa09011e4ac5a08d16a444249d132674caa08b16a8249408916821c7308525020c5a08136e08c739a31681fcc88233266845a8231681f29407a0f01d83a0720e01b83606a0d0198320620c01782ea0724c1682c0560a814c8805009c134e904a090a50230440841001f03c0740e01b8400680c81802e05a08c949520540a4920272a61001202336a08ca902140807c929a12500700d019322444a982324a1000b014024040078232e4030058400100180282200400294 = true := by decide +kernel
theorem c8 : R 8 8 0x4088110220440e8110320440781101e0b40883f0220440e81b0320440883f0f206c1c80f05203c0880f05a0443e82709a03c0e80f05a070bb80f03203c168191321441e8510662d02f8230b4094208510761441153f02e0fc0b83f02e05c1f81702e0840b80f02e0440b8170fa05c398202ea0944880e2e60586e81702e1cc1082501e05c0883f0f2090b18102a20440b81a22e044100f702203c1686f0585c4160b21181741185a04610416822b005bc188822da0c41f8830605ac418302d20c41c8310b059c188751060c43a883172160b285907058c568991a44541c82d1043d4419810ea0e46983828a20c1c8d3072208798381b208c1e0b1066550b09541165541101f08208c1d5ac2be0741c15d03a0fc1c81c2b45640e8282ae0741481d1585540e873072074638d22a64840e891050544148751a44541482d07035c148d305235ca48282860e4148d30503c4148281aa08c1e0af0664a0a792811208c2d92803a08c1d5c3022044088490220e40883502203c0880f05a0443984829a044088382945240880f02203c1681107e120a381b070514078282860443e84905044c0783901e0b41c8b90925e40783501e0b41aa0b0925e45a83c15a0cc5a0870461680d84116a2cc5a822c6205c0b8170fa05c1f81702e1cc4181705205c0881702e1f40b87302e05c4114027e05c0881704a314410f50221241c0d704a20c088390221f4248382220444181105239c370ab0663989e8e610a08c2d01908239c1d55503606c1c81d03a06c0c81b04e28c0d83f04e06c1480f03a06c0c80f04e0b40d83f04e06c0e8390320a41382d0722e4148391362644c82703a09c0c82705a0709d82307a5cc199280b65cc2d9250825cc118230754fc5e13826c4d0991311160f89712c2544a09312424626c5e89a2404788e8bd0ea2688d8bd1362f08c84c22e26c3e8d222a26c6989b1a44488810f05a34c5c89b132260840ee1d83a8670cd0460f0548321041608610b0460880b0150460eaec = true := by decide +kernel
theorem c16 : R 16 8 0x80f01e0a4131ca39203c0783f2f60640782901c688c881830e03c0c97b01c71c0c80f0685a40c8282ae06424829170710e183505206095129032288e01bf0304040c82d0320641681837a08c1e0bb064250398230c40e81c1ba37208c1d5d902e0fc0b83f02e1f40b83f0406dc0b83f0220b40b83f02e05c1f81702e0840b80f07e5ec0881702e05c1082501e0440881704a0c40881d02205c0d1270220840880f07e0b41182d0de0b4198480e208c2d0370820b41d56b0220440881103a0440c8110220fc1f8110220740d81902203c0880f05a0441f82c36a06c1c80f05203c0880f05a0443e82c3660989280f03a03c1681d1720b4bc80f03203c168183620b0d78510de144198b40de08c2d0350821441d8510457bc0b83f02e0fc0b83f0f86b40b83f0421d40b83f01e0f8d51a902e0fc0b81702e05c3982102e03c0b81107e0fc0b8170420940781702205c128310220740881703448c0882102203c1682305a0f4168330901b41185a0661041698ab5a084108830620c0d38210622441083f0e8690d182103a0842c8590421e43c89a30a1640e82106220c5c83118a20c5c8743422b4698391060744d11b03a0c07e81d05a26c4c19e33a07416831130668cc81c1c208c1e97416e550339750465d41102b08208c1d65d04865c1283f04a090ca193042090c88250360942c87d0b21d45e8990b21d40d82d04a2442c8590421e43c8bd0b206c128210b22b0a914a28206c5e81b0420686f8230965d8c7977064240329770b40a4208230754fc0780e318628c480f03061c078192f603c1f8992ae0640792101e268c28bd01e0b41681901e2f0b281924206416921292260c114827e0644d81905a268c08181f60640c0db0320b40c88d0460f49283211c18c1186324809c9217f0460eaec8162fa05c1f81702e05c0b17b02203c0881102e05c3e8170e61643a8590ea044168161ba05c0b8590b203c1682d02205c128590220744881102e03c5e11901c3e40780f0460f4951792542d49506104616ca98410460eab5 = true := by decide +kernel
theorem c24 : R 24 6 0x81707e0fc0b81704205c0781702205c0b8170420940781702205c0b87d02e1cc128910487b40797b0207ac0882d02e0fc1216f02057c088170362f40882102203c1683d05830c161e81381ec1185a08e1041683aa7e05c3e81707e0841f1e63ca05c1f80f07c788f081707e0441681707e05c1f83f02e05c3982102e0fc0781707e0440b81702e0841280f02e0440b83f04a0c40881d02205c0d1390220840880f05a08c1682305a0cc240790461682284105a0eaf781702e05c3987d10605c1481702205c0b81702e1f40b873104650c681702205c128830220e40884902e0946288317204424839292044168170fa0e09b811106044148e7078304198e6136398ef8230b410c208e70755540b83f02e0fc181dd02e0fc1389902e0fc0884902e0fc0b8170e605c3987d06205c131cb02e0440b87302e05c1819231605c0881704a0c0b581103856c088170e60709a81106204413849046124250bf0661204c8230b41042084907570c108211060c41083e3987241081d04220c1883034e08418891040768c417b03a08418883062314411d83ac7541c15907220c0e12f03a0c40e8a23a47440e82d06073c0e0e50461285e83212c1dc1185b0460881f8410460eac081707e05c1f8170fa05c1f80f13205c1f81105a05c1f81702e0fc0b8170420f8e680f02e0440b81702e0841280f0220440b8250620440e81102e068968110420fc0880f05a08c1683d05a0cc240750460881e84105a0eab5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0x740e01b0340640c01702c0540a4d19d004c0901102003c074d001b4040600b0140240400700c0140241183c00e0c802003046168008410460e9ce = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085311443111553536 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_128707__k13

open PEqualNP.Outside.V_meta_128707__k13 in
theorem PEqualNP.Outside.V_meta_128707__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085311443111553536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085311443111553536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  · apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
