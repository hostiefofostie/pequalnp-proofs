import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127352__k13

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
def target : Nat := 6274454373958614954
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
def rows (w : Nat) := grid 128 * clip w
def diagonal (w : Nat) := (grid 127 * clip w) &&& grid 128
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 128 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/128
  let p:=j % 128
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have pos : 128*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 128 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 128 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 128*q+0 = 127*q+q := by omega
      rw [align,tileBit 127 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 128 (fun _=>clip w) 64 := by simp [rows,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 128 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<128) :
    (rows w).testBit (128*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 128 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (128*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 128 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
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
  let q:=j/128
  let p:=j % 128
  have hp0 : p<128 := Nat.mod_lt _ (by decide)
  have eq : 128*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 128 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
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
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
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
  have atBit (v : Nat) : (rows v).testBit (128*q+r)=v.testBit r ∧ (cols v).testBit (128*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 128 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 128 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (128*q+r) = true ∧ (except w (difTable ws)).testBit (128*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (128*q+r) <;> cases b : (except w (difTable ws)).testBit (128*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (128*q+r) = true := by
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
def rootClique : List Nat := [12297829382473034410,17361641481138401520,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 7 u).words rootClique (rootState 7 u).bin = true := by
      change Matrix.binateClique roots rootClique 7 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [4, 20, 22, 30, 31, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [4, 20, 22, 30, 31, 63] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 8 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩

theorem lower10 (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 10 ≤ s := by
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
  let u := code % 8
  let xs := wordsFor roots ((code/8) % 64) ++ extras dict 6 (code/512)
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
def book : Codebook := ⟨[], #[0x23,0x7,0x13,0x43,0xb,0x83,0x103,0x2b,0x17,0x123,0x203,0x113,0x87,0x8b,0x27,0x1779650,0x183,0x1f79650,0x53,0x107,0x243,0x93,0x4b,0x223,0x10b,0xf,0x303,0x47,0x12b,0x33eb2c0,0x143,0x258630c,0x33,0x1650004,0x3beb2c0,0x1b,0x1650020,0x117,0x130e384,0x1345050,0x2586328,0x127,0x97,0x403,0x16510c0,0x1304020,0x20b,0x187,0x18b,0x207,0xab,0x213,0x1b69250,0xc3,0x1369250,0x2386514,0xd,0x230d344,0x63,0xa3,0x153,0x355530c,0x1250020,0x283,0x1250004,0x13450c0,0x3555328,0x32c2020,0x1050430,0x32c2004,0x451060,0x32c1050,0x22b,0xb3,0x23860c0,0x14b,0x36d2504,0x11b,0x10f,0x30b,0x109,0x69,0x32c20a0,0x133,0x4510c0,0x355571c,0x211,0x111,0x17575d0,0x24b,0x1b2eba8,0x2b2db68,0x230d368,0x23865b0,0x130c228,0x12510c0,0x193,0x253,0x57,0x130e3a8,0x2f,0x25863a8,0x1050414,0x10c20a0,0x32c0004,0x130e3a0,0x104530c,0x23860a0,0x1269304,0x1b692c0,0x119,0x32c0020,0x12c0004,0x2da6ba8,0x3f79650,0x8f,0x20d344,0x32c2084,0x3555738,0x19,0x13692c0,0x3d75b68,0x20e384,0x1269b24,0x1651004,0xc7,0x354530c,0x3555368,0xa7,0x20c1050,0x2ba6db0,0x313,0x1650430,0x221,0x12c0020,0x3545328,0x29,0x1345060,0x10d,0x1651044,0x1716584,0x1650420,0x1316584,0x9b,0x254530c,0x2da6b28,0x2386020,0x33eb2d0,0x1650404,0x3b69250,0x25860c0,0x4f,0x2514450,0xcb,0x2386530,0x12c1050,0x451044,0x416584,0x1b2e384,0x13575d0,0x2504020,0x1651020,0x1650414,0x2304020,0x36d2450,0x219,0x1b79650,0x1beb2c0,0x2beb2c0,0x1361050,0x2545328,0x55,0x4510e0,0x1651060,0x1d,0x15,0x1345020,0x3555304,0x1769650,0x2d,0x208630c,0x1b2eba0,0x147,0x209,0x3b79650,0x3555320,0x136b2c0,0x67,0x37,0x25860a0,0x2b2db60,0x230d360,0x130c220,0x2da6328,0x8d,0x1b6b2c0,0x336b2c0,0x3369304,0x121,0x1304050,0x1269b2c,0x24b2d34,0x61d754,0x1269b64,0x1b2eba4,0x22aaba4,0x17575c4,0x2da6b2c,0x171c638,0x1f3efb8,0x163,0x1345070,0x1f,0x126930c,0x1269344,0x22aa384,0x1050638,0x171e7b8,0x35c73e8,0x20c1070,0x25b24d0,0x10c2084,0x2086514,0x32c1004,0x22aa304,0x130eba0,0x3b692c0,0x3b6b2c0,0x191,0xe9,0xb9,0x3269304,0x3779650,0x1379650,0x3d65b68,0x37f9650,0x1369650,0x13eb2c0,0x39,0x258530c,0x1386514,0x5b,0x24b2d24,0x2ba6d30,0x13450d0,0x32c1044,0x10c0004,0x24b2504,0x232db68,0x1b2e3a8,0x17fb6d0,0x177b6d0,0x32c1060,0x130eba8,0x2da630c,0xcd,0x1f69250,0x1f69650,0x35c530c,0x2586020,0x1b69650,0x1feb2c0,0xc9,0x2bab2c0,0x1756584,0x1769250,0x33692c0,0x32d2504,0x1771650,0x1739650,0x32c2504,0x115,0x35c5328,0x13165a0,0x1356584,0x1716384,0x1779250,0x33e92c0,0x17eb2c0,0x13610c0,0x177b2c0,0x25d2450,0x4d,0x3545368,0x2d25b68,0x13065b0,0x13465b0,0x2505368,0x1a3,0x33c75d0,0x2da6b0c,0x1650024,0x105,0x37fb6d0,0xc1044,0xc1050,0xc1060,0x10c0020,0x1f38650,0x1f71650,0x1f39650,0x1f79250,0x130e584,0x2baa20c,0x2004020,0x2386004,0x2baa2c0,0x171e384,0x3ffb6d0,0x1738650,0x3369250,0x3feb2c0,0x2586304,0x1379250,0x13c1050,0x33e9250,0x1778650,0x33e9328,0x33e9304,0x23eb2c0,0x23aa2c0,0x17165a0,0x23aa228,0x23ab2c0,0x1b2e3a0,0x2d65b68,0xd1,0xa9,0x2586320,0x130c250,0x13860c0,0x130e3c0,0x2d36ba8,0x89,0x2b25b68,0x2585328,0x1386530,0x25163a8,0x23165b0,0x13040c0,0x2305368,0x13063a8]⟩
def extraWords : Array Nat := #[0xffaaffaaffaaffaa,0x5555555555555555,0xfffffffff0f0f0f0,0xfcfcfcfcfcfcfcfc,0xaaaaaaaa00000000,0x5500550055005500,0x3333333333333333,0xffffffff,0xcccc0000cccc0000,0xffff0000f0f00000,0xfcfcfcfc00000000,0x55005500550055,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xff00ff00ff00ff,0xffff000000000000,0xf0f0f0f0f0f0f0f,0xffff0000ffff,0xf0f0f0f000000000,0xffffffffff00ff00,0xffff0000fcfc0000,0xffaaffaa00000000,0x5555555500000000,0xffffffff55555555,0xffffffffcccc0000,0xffffffffffff0000,0xffffffffffaaffaa,0xa8a8a8a8a8a8a8a8,0x5757575757575757,0xfffffffffcfcfcfc,0xf5f5f5f5f0f0f0f0,0xcccccccccccc0000,0x5555555544444444,0xffffaaaaaaaaaaaa,0x5555555555005500,0x5555000055550000,0xfcfc0000fcfc0000,0xfffffffffcfc0000,0xa0a0a0a0a0a0a0a0,0xffffaaaaffffaaaa,0xaaaa0000aaaa0000,0xffffaaaaffff0000,0xaaaaaaaaaaaa0000,0xffffffff55005500,0xaaaaaaaa88880000,0x555555555555ffff,0x555555557777ffff,0x3030303030303030,0x3333333300000000,0xaaffaaffaaffaaff,0xeeeeeeeeeeeeeeee,0x8888888888888888,0xffffccccffffcccc,0xf0f00000f0f00000,0xffffff00ffffff00,0xffffaaaa00000000,0xffffffff0000ffff,0xccccccccffffffff,0xfafafafafafafafa,0x4444444444444444,0x5454545454545454,0xfffffffffcfcf0f0,0x5555555554545454,0xff00ff00000000,0xaaaaaaaaffffffff,0xffff0000,0x55555555ffffffff,0x5555ffff5555ffff,0xf0f00000f0f0000,0xf0f0f0f00000000,0xf0f0fffff0f0ffff,0xaaaaaaaa,0xf0f0f0f0ffffffff,0xff00ff00ffffffff,0x55005500000000,0xeeeeeeee00000000,0xffffff00ff00ff00,0xffffffff44444444,0xffffffff50505050,0xddccddccddccddcc,0xf5f0f5f0f5f0f5f0,0xffff5500ffff5500,0x5555555550505050,0xffffffff00550055,0xf0f5f0f5f0f0f0f0,0xaa00aa00aa00aa00,0xffccffccffccffcc,0xfffff0f0fffff0f0,0x3333000033330000,0xff000000ff0000,0xffffffffaaaa0000,0x3333ffff3333ffff,0xffff0000aaaa0000,0xffaaffaaff00ff00,0xffff0000cccc0000,0xffffffaaffaaffaa,0xff55ff55ff55ff55,0xcfcfcfcfcfcfcfcf,0xaa00aa00aa00aa,0x303030303030303,0x55555555,0x33333333,0xf0f0f0f,0xff00ff,0xffffffffffff,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xfff0fff0fff0fff0,0xf000f000f000f000,0xff000000ff000000,0xcccccccc00000000,0xff00ff0000000000,0xf5f5f5f5f5f5f5f5,0xffff5555ffff5555,0xbbbbbbbbbbbbbbbb,0xffffffffeeeeeeee,0x7777777777777777,0xf8f8f8f8f8f8f8f8,0xffffffff88888888,0xfafa0000fafa0000,0xfffffffffafafafa,0xfafafafa00000000,0xffffffffa0a0a0a0,0xffffffffc0c0c0c0,0xf0a0f0a0f0a0f0a0,0xffffffaaffffffaa,0xffaa0000ffaa0000,0xffffffffaa00aa00,0xffffffffffccffcc,0xfcf0fcf0fcf0fcf0,0xffffffffcc00cc00,0xfffffffffff0fff0,0xfffffffff000f000,0xcccc8888cccc8888,0xf0f0a0a0f0f0a0a0,0xffffcccc00000000,0xfcfcf0f0fcfcf0f0,0xfffff0f000000000,0xfffffffff0f00000,0xffffff0000000000,0xffffffffff000000,0xaaaaaaaa88888888,0xfcfcfcfcf0f0f0f0,0xffffccccffff0000,0xffff0000ff000000,0xffffff00ffff0000,0xf0f0f0f0f0f00000,0xffffcccccccccccc,0xfffff0f0f0f0f0f0,0xf0f0f0f050505050,0xbbbb0000bbbb0000,0x88cc88cc88cc88cc,0xaaff0000aaff0000,0xfffffffffafa0000,0xffff0000fafa0000,0xffffffaa00000000,0xffffffaaffff0000,0xffffaaaaf0f0a0a0,0xffffccccf0f0c0c0,0x5555555577777777,0xffffccccfcfccccc,0xffff000050500000,0xf5f5f5f5f4f4f4f4,0xffaaffaaffffffff,0xffaaffaa,0xaaaaaaaabbbbbbbb,0xdddddddddddddddd,0x5050505050505050,0x1111111111111111,0xffa0ffa0ffa0ffa0,0xffeeffeeffeeffee,0xcc88cc88cc88cc88,0xdddd0000dddd0000,0xdddddddd00000000,0x5555000000000000,0xddddddddcccccccc,0xffffaaaafafaaaaa,0xffaaffaa55005500,0x5555555544440000,0xf5f5f5f5f5f0f5f0,0xafafaaaaafafaaaa,0xafafafafaaaaaaaa,0xff00ff00ffaaffaa,0xaaaaaaaaffffaaaa,0x550055,0x550055ffffffff,0xff33ff33ff33ff33,0xcc00cc00cc00cc,0xff88ff88ff88ff88,0xfffafffafffafffa,0x55ff55ff55ff55ff,0x33003300330033,0x33ff33ff33ff33ff,0xeeaaeeaaeeaaeeaa,0xfaaafaaafaaafaaa,0xffaaff00ffaaff00,0xeeeeaaaaeeeeaaaa,0xffffff00ffffff,0xffaaaaaaffaaaaaa,0xeeeeeeeeaaaaaaaa,0xaaaaaaaaaa00aa00,0xffaaffaaaaaaaaaa,0xf4f4f4f4f4f4f4f4,0xffff4444ffff4444,0xf5f5f5f500000000,0xff55ff5500000000,0xffff555500000000,0xf5f5f0f0f5f5f0f0,0xffffffff55550000,0x5555550055555500,0xff00ff0055005500,0xff55ff55ff00ff00,0x5555555555550000,0x3333333330303030,0xaaeeaaeeaaeeaaee,0xff00ff00cc00cc,0xff00ff00f000f0,0x7700770077007700,0x55000000550000,0xffffffffffeeffee,0xffeeffee00000000,0xfcf8fcf8fcf8fcf8,0xffffffffcc88cc88,0xfffa0000fffa0000,0xfffffffffffafffa,0xfffafffa00000000,0xfffffffff0a0f0a0,0xcccccc88cccccc88,0xf0f0f0a0f0f0f0a0,0x55ffff0055ffff,0xffffffffffaa0000,0xffff0000ffaa0000,0x5500ff005500ff00,0xcccc8888cccc0000,0x5555555555ff55ff,0xfdfdfdfdf0f0f0f0,0xfcfcfcfc54545454,0xfdfdfdfdfcfcfcfc,0x5555555555445544,0xf5f5f0f0f0f0f0f0,0x3333000030300000,0xfffffffffffa0000,0xffff0000fffa0000,0xffffffaaf0f0f0a0,0x5555555554545050,0xaaaaaaaaaaffaaff,0x555555555555,0xaaa0aaa0aaa0aaa0,0xaaaaa0a0aaaaa0a0,0xfafaaaaafafaaaaa,0xaaaaaa00aaaaaa00,0xaaaaaaaaa0a0a0a0,0xfafafafaaaaaaaaa,0xdd00dd00dd00dd00,0xf500f500f500f500,0x5550555055505550,0xff005500ff005500,0x5555505055555050,0xffbbffbbffbbffbb,0xfafafafafafa0000,0x44004400440044,0x11001100110011,0x3377337733773377,0x1155115511551155,0x555f555f555f555f,0x555055505550555,0xffffeeeeaaaaaaaa,0x1111555511115555,0xeeeeaaaacccc0000,0x55555f5f55555f5f,0xfffffafaaaaaaaaa,0x555555ff555555ff,0xffffffaaaaaaaaaa,0x55555500555555,0xffffaaaaeeeeaaaa,0x1111111155555555,0x555555555f5f5f5f,0xffffaaaaffaaaaaa,0x55005555555555,0xffaaffaaffaaff00,0x5555555544004400,0x5555555555505550,0x5555555555000000,0x5555550055005500,0xffbb0000ffbb0000,0x7722772277227722,0xaaffaaffaaaaaaaa,0xaaffaaff00550055,0x55005500440044,0x55005500500050,0x111155553333ffff,0x5757575754545454]
def p8u4d0 := pageBank extraWords 12 1 9 #[0x1fc]
def p8u4d1 := pageBank extraWords 11 9 14 #[0x3bc47ed0fb95edfbb8f6cfeb17ec5f3]
def p8u4d2 := pageBank extraWords 10 36 23 #[0x3847941016cc408fd0810fa104af4207ee8411ed080fea1023e42043c8412b9081fb21047a4203f88002fd0001fa,0x84a772045ea4083d3c11ba782174f094e8211cdc411da8821b510956a20fcd040fab3823d47043a8e12b51c1faa,0x33761046ec2085d8011fa]
def p8u4d3 := pageBank extraWords 9 31 30 #[0xe110472480811b2202042c88082532412045e400019ba20208e4904411d920203e8901c11e9407043a400819b2001016c800811f900000ee800005f9,0x3011ba00c042e800411ba00c094e8848113a212040e8044199a21104668844109a2110946801c19aa207046a881c10aa207094a881c238a]
def p8u4d4 := pageBank extraWords 8 7 37 #[0x40e11046260209022630104411918080e08d0c0407042840101023620000405b1]
def p9u3d0 := pageBank extraWords 12 1 9 #[0x1fb]
def p9u3d1 := pageBank extraWords 11 21 14 #[0x6fec3fb0eec9db47e90fa97ea57a7fe9fba8fea3da3fe8fea17e85f2,0x21fba7ec7fb77ecbfb]
def p9u3d2 := pageBank extraWords 10 141 25 #[0x408fc82097e4103ff20823f90407fc90017c8a00be40c05f21c02f9020bfc8c00be4080db2c202f90401748101fe20005f9,0x1c02fd05017e8280be43405fa1a02f9020bfe8005ff46005fa0018fd01017c8080b740405b20406dd00036e80187f41005da,0x30ed07047e43847b2400fea2807f50303fa8281fd4340fea0e31f50103fa8081f541c61ca0007fc90017e8a00bf40c05fa,0x45fd0108ee88047b45023da1c11ed0508f686847b4448dda2245ed0108f6808473400c5da1c07f50018fe8081f74100fca,0x40fd0107ee8018ff43c11f9200fdd0307ee8703f74141fba1a0fdd0f206e8203f343cc7ba0032dd0007fe41847b4008dfa,0x612fd05097e800e7f40425ba0047fd14095e8184af438257a0a12bd0d095e9c84af404257a02129d040956a384af4501fba,0x4afd04047680127f40075fa0048fd0020fe84109f40410fa02085d4a043e82021b52410fa74087d08243ea0821f440257a,0x1c01dd8102eec6807760419ba000cdd010266c0193b44010fa28087d03043e87021f41410fa1a087d00217e80823f40411ba,0x45fb0069fd00347e8019ff400cdfa0043fd0032fe8a007760019fa2001dd810b6ecd807760c03bb]
def p9u3d3 := pageBank extraWords 9 198 35 #[0x20b81b64000231fc4002002fc8005005f9000180bf2000e017e4000a02fc8003405f9000105ff20018017e4000202f88000405b9000080b620002036e4000006dc8001005d9,0x30104bf20039017e4040412d88011c05f90001103f2020207ec400000cfc800088df90001117f2020208ec4000431fc808080fb100010c3b2000211fc8000421f90007c05d2,0x10200b24000232764000442fc8080811f10101023720202046c4080c08dc8001811b9002500bf2080204764009202fc800e805f90001123f20041017e4000465fc8010c05f9,0xd0080b6400010bee8003001dd0800405b2010b00b643601016c80c0202d90700405b2010105f643001016c804040cd8828080db2000b81b740001016c8000a06dd0000003ba,0xd0081f54020718ea8040e30c5001880fc9000081f720022017c8000469fc8000047fa00011a3f2000233fe4000021fd00008cdf9000f80bb400000ff68500202d90081405b2,0x383372020403e28000230cd0081c11b90403823921c0708f24040e11cc800880fea002181fd2003a03fa4500207d5080040faa010b01f54360103ea80c0207d5008140faa,0x91774002208f68016c11ed002d423da140084734200108e68042c11cd0d804239a0e0084734020508e68340211cd008448d9a010891734000131668380207d50000463ba,0x30084a741c01094e8040a129d06804253a390084a74020409468048e129d0000481ba010782372002207ee8006405dd000041fb900002dbf400005afe80c0211cd000048dba,0x102021340249042e80474085d0082090ba005b821740241042e8004412bd000e40afa100084a740601096e8007201dd000048fba3902848f42801094e8042c129d0d804253a,0x90b74000152ee8014801dd0083011b9000092b74020404668000249dd0000475ba00009237400005bee8000241dd002e010fa010410974020852aea9002085d0092810ba,0x2a033740001066e400080ccd00004c99a0011021f40005213e80000b8fd0a00410ba0006023f22001042e8042c085d0d80410ba0300821741c01042e8040a085d0680410ba,0xaeb7400015cee8000267dd00004cdba000090f74000132ee8002c0cdd0006c19ba000092f74005400ee800200cdd0000c19ba0007033740005066e8001a0cdd0003097ba,0xf7fd00001edfa000029bf40001346e800280cdd00004d3ba]
def p9u3d4 := pageBank extraWords 8 60 40 #[0x43f900007c05d900a00405b100081405b100680405b100800405b100085805b100d80405b100180405b100700405b10008082fb100c00405b100005c0db900000405b10000140db90008100591,0x80891b100090405b10001040db9000808cbb100090c05b100010c0db930080825b101c80405b100091c05b100080881b10008088db10008088bb100080863b1000808619100029805f100000047f9,0x80973b1000808cfb100000443b2000808cdb100087c059200080897b102a00405b1000808c99100080885b10008094bb105200405b100080811b100092805b1102008119100092405b10008e805b1,0x54db2000004ab9a000154199a10201c1189e0081c238900090c0fa90008e80fa90009880f89000808d1b10000043f9a000808d3b100080975b1]
def p9u3d5 := pageBank extraWords 7 3 28 #[0x954059100443b187c0591]
def p10u2d0 := pageBank extraWords 12 1 9 #[0x1fa]
def p10u2d1 := pageBank extraWords 11 35 16 #[0xd9fad7faaffaadfa03fa03bad5fa09fa09da4ffa77fa69fa67fa1ff90ff905f9,0x29fa27fa07fadffa1dfa0bfa1bfaddfa6ffa6dfab1fa13fa6bfa53fa51fadbfa,0x21fa35fae1fa]
def p10u2d2 := pageBank extraWords 10 261 26 #[0x2036e4000db961017e5a805f904017e41005d927017e4ec05f902547e5c405f934017e4cc05f933017c40879f9001e7e69c05f9,0x29017e4a005f902127e40049f972017e5b405f96c017e5ac05f957017e55805f901017e40405f101016e40405b102037e4000df9,0x70017e45005f913017e40c05f96f017e43805f905017e43405f9020bfe46005f96e017e4dc05f936017e56005f909017e4d405f9,0x1403fe40c0ff90e03fe4140ff90d03fe41c63f9002cfe4040ff90103ee40177f90403f641c61d93403fa400e7f910017e46805f9,0x54fe4401ff91407fe40c1ff90e07fe4141ff90d07fe43c81f9002d7e4041ff90107ee4101fd9005e7e43cc7f900197e4400ff9,0x3cfe8ec27da0d1dfe800f1fa281dfe80477ba051a7e800effa011a6e8017bba003b76800ebf900267e800e9fa0d19fe80467ba,0x402f683409da0412f681013ca010276804099a040e768684ffa0313f68344ffa003dfe8a04ffa0113ee80155ba1a1dfe800f5fa,0xab00ee80419b9003e7e804d5ba0005fe8003dfa0302768004bfa0404fa80409ba000e7e84009da14027681017da1e027683809da,0x300ee804dfba0e00ee8040bba0d00ee804ffba7e00ee8046dba5800ee80413ba3500ee80453ba2800ee804fbbabe00ee80559ba,0x102fe83403fa01376e8dc03ba0136ee9b003ba0135ee95c03ba012b6e80419f900067e44003ba1a00ee8042dba1b00ee80427ba,0x60fe40103fa00607e414adfa00407e8017ff91000fe8042dfa000b7e86c03fa000dfe804e1ba1400fe85003ba0300fe83803fa,0x227e40071fa001c3e8a027fa03147e8a00bfa0d147e8010fda00437a8010bfa0061fe80109fa007c7e80107fa00417680185fa,0xd2c7e801f3fa0304fe80033fa000cbe8240bfa0044f68018bfa002e7e40111fa031afe8d40bfa0314fe81453fa002dfe80189ba,0x2efe8340bfa0d02fc8340afa0046fe8018ffa00637e40119fa031bfe8dc0bfa007dfe8406dfa0045fe8346dfa007d7e80115fa,0x485e8011fda00647e800bffa0e477e8011dfa1002be8680bfa1402be80c0afa0e02be8a80bfa2a02de800557a5e02ee800bdba,0x49f680041ea0015fe868217a00495e80195fa0048fe85193fa0064fe86827fa007efe80c15fa00057e801f9fa1a01fe80c27da,0x9bfa004afe80129fa22087e80045fa]
def p10u2d3 := pageBank extraWords 9 568 35 #[0x1981b723033017c4cc0406d88005c79f9002700bf2004e013e4019802bc8080879b1006580bb200051e7e400023cdc802b805f9005680af200fe016e4054e02d88029c0db9,0x2780bf2004f013e40404a8d88001951b9006680bf206710176401fe02dc809c405b1003b80bf20234016c4017a02dc801d805d9002600bf20074017e4346602f8808cc05b1,0x40480b92020401744040802cc808100591040101b3200040366400083dec8189c05d9003d80bf20227016c4015402dc8009c0db9003d00bf20079017e400f002fc808ec05b1,0xf00bf2060401764004a02fc8202405e9010200b6200001efe4400802ec8a01005d9040580bb23c0401764380802ec8201405d90d0200bb208020bf64600802ec8209405d9,0x701b720005036e4001a06dc800b00db90016019720029036e400a4069c801440d99002801b520001036e4000206d88033805f9013080b62007c017e404d402d88002c05f9,0xd0101b720417036e4002e06dc8c0080db9000c01b725802036e4b004065c800900db9520101a72a20203665400406d48000405b9010101b620001016c4002006dc8000c0db9,0x15600b635601016c4500406dc8005c0df9001600bf2002c013e400a402bc8014405d9002800bd20001017c4002806dc800140df9100101b720602036e4380406dc828080db9,0x10980b620601016c404de02d88700405b1010105f623001016c404fe02d8bf00405b1011b00b62b001016c4041202d89a80405b1010109362e401016c404fa02d8df00405b1,0xe0080b720205016e4040a02d88680405b90d0080b6202020bee4600202dc808a405b1280080b620001126e4000406dc800000db9100080b623401016c4042c02d88d80405b1,0x140080be22801016c40c0202f88700405f1010105fe23001017c404dc02d89b80405b1013680b62d801016c404d602d8ab80405b1100080b720216016e46c0202dc8180405b9,0x403f20083017e4010402ec8030805f1004080bf20080017e4002c02fc8006c05f9140080b720205017c4340202f88095805b1100080be20216017c46c0202f8809c005b1,0x4380bb20086017a40c0424fc8005c49f900012bff200d1017e401a002fc8006849790001893f20005127e4019e02fc819c805f9008080b720085017e4018602f88021005f9,0x4580bf2008a017e4000102fc8182405f9000c80bf20019013e4011202ec8031405f1004400bf20635017e40c5202fc8016c05f9006200b720038017e40070027c818a005f9,0x6980b72309601764012c02ec8001405f91808009f22818013e40c30027c8706004f90d0c009f230020bbe4011a02fc8031c05f1004600bf20637017e40000d2fc880d805f9,0x2a0280af2002a015e5780a02dc8017805b9000c00bf2005d017e4000417fc8681404f9050105df200d4017e4003e02fc8f8082fd9000f80bb200b0017e4001a02fc8c34c05b9,0x500bf2000229fe4000053fc8d00c05f9030980bb20090015e4011e02ec8032005f1002f80bf2000e10fe4000421fc8000043f91002809f22805013e40c0a027c8701404f9,0x9cf72004d017e4012a02fc8025005f9001100bf2009301764004002f480001abf9004900af200ca017c4012202fc8005047f9000108ff2000011fe4682602fc8182805f9,0xe0081f72020503ee4340207dc8081c63b900009677202ac03ea4020601dc8000577b90e0201f92020403e64006230ec8081c6199051a01fd2023403ea400e605fc800012f79,0x83f72003202fe4000099bc8000465b900008cb6200004c7a4004407fc800280ff9000035bf200032cfe4000a59fc8a0040fb9100081f72021603ee46c0207dc818040fb9,0x363f200032d7e4000a5afc8a0041fb9100083f72021607ee46c020fdc818041fb90e0083f72020507ee434020fdc8083c81b9000096b72020407e640002bcdc80001aff9,0x9e37402051a6c800ee01dd0000003ba00009db3400053afe4000275dc80001b5b90006931f40001266e800e801dd0003553f90000aa772004d07ee400440ffc80001b3f9,0x10202714020406664003c1ced0009439da04048739402040e64800081dec800804fea030089f34007b00ee8001aaadd0000209fa000026ef400004d7e800027add001e403ba,0x5897b4002602768101609e50f01013ca04048179428010266800080cec88004099a010b0133436010266804080bcd0f004099a0e0081334020402e68340204cd008104b9a,0x9bf4000b04fa80c0809e50000417ba000f00774060102668000225dd0081013aa0001873b400090e7a800021cd9000003bf90011013b4001502768002a04ad0007816da,0x10b033723601066e40c020cdc8700419b90102833721a01066e404184bdcaa00419b90000b6f7200ab066e4000305dc808c819b1003e0077400000ade8001404ed0000c16da,0x1c00574062800ee8000287cd000050daa03009f73400e300ee801c401dd0038403ba00700077400df00ee80002decd000060fb9006e8077400dc00ee8000306dc8800419b9,0xb935420011b6e8011601dd0022803ba030082774001900ee80032015d00005139a000097372008800ee80c6a01dd0180453ba01028a764005b00ee8000244dc800e003ba,0x300815741c0102ae8a802059d000a8033a002e80774001b00ee83402165d068040bb20d008157400e700ee80c027fdd00005cdb9004e00774009c00ae80cfc01dd00005cb9a,0xd85b7436010b2e8680213dd0182803ba000500774340300ee80c02165d01804279a004800674000147e6800be01dd070051db20000a3b641c010b2e84002055d0d8040aba,0x2a033f20057066e400020cdc8018003ba004a80774009400ee8004401dd00005279a000088354000115ec86820019d080042cba9d0085a74009d00ce8000205dd003a003ba,0x41807740001416680002c1dc8020403ba0000b0372008000ee8002c0cfc8006c19f91400833720010067e400280cfc8000c19f90007033f20005067e4001a0cfc8003097f9,0x427f20000847e4000abffc80000c1fa00268077400010b6e80124019d0024403ba140085974280102ae8011a01dd000058db9004600774063700ee8010a01dd0021003ba,0xc815f4000086fe800010cfc8000cb9f90002973f2000085fe800009ffd0181452fa002d815f40003227e4000a44fc80001d3b900110e1f400004f7e8000022fd0000215f9,0x2f815f400ea02fa8a9d405b500034557a000697b74005d02be8000112fc8000223fa0000443f2000087fe800010efc80028137a00000b7f400030cbe8007c197d000645afa,0x98aff4000050fe80000b1fd000022bf90001883d4000315fe800340abd0002827da1a0184db400008a7e4000113fd0003941f90000283f2002202be8004005f5000280afa,0x463740000177e4003422bd000022ff9000045bf4001475fe40000ebfc8004c41ea]
def p10u2d4 := pageBank extraWords 8 400 44 #[0x3a00405b100001300db9000000043f9000013842f9000085c79b1002700405b1002700404b1006600405310000b2c0591000081479b100003b005d9000000405b10000ab805b10000ab4053100002b80db900002b40d39,0x189c0d99000026c0579000026805f900009e805b1003c80405b100009e005b1000028805f90027a8804f9002780405b1002780404b1000007c05d90000b3405b103009c40591003b80405b100009d80591000093005b1,0x1b008100591010202c05911e0081005910e00810059101020082f91180081005910102094059101020240581000205c0d990000810059100020140d99000002c7bd900020247bc900008107b91030089c0591003d80405b1,0xa81005d9000a810055900000107fd9000f02c04d9000001043d900003b805d900003b405d9000589405d9001301005d9040582405c91e0202405c914008100591010201405910d00810059110008100591010b0100591,0xb3805b1003e00405b10000054057900000007ff9000501005d9000182c04d9000009805f9000582405e9030202405c9000082c05b1000f00405b103008100591000089405b1010202405a100000047bb1000001047d9,0x880db900080140cb900018140cb900070140cb900150140d3900002c80db900068140cb900000140db900160140cb900018a40db900290140d3900288140d9900280140da900000580db900008140db100008580db1,0x2805c0da9000081405b1000680405b1000085c0db1001600405b1001600404b10029004053100009440591000094005a1000800405b1000085805b1000d80405b1000180405b1000700405b100008082fb1000c00405b1,0x14c0db900000840db900002c805b9000005c0db9000f8080d99000285c0cb9000f85c0d99000007c0d9900002c00db9000008c0db9001605c0cb9001608c0cb900018900db900002bc0db9002905c0d39002885c0d99,0xb4005b1006780405b1033900405b103009f40591007180405b1007100405b1007080405b1007000405b1006f80405b10000b780591006e80405b1006e00405b1000000047f900000b046f9000a00405b1000a0140cb9,0x33f00405b10000b9405910000b9005a110008d805b1004580405b1004500405b1030082405b1000c80405b1000c80404b10000a240591004400405b1031a80405b1030080849b1000085c49b100008095fb1006880405b1,0x87c05b1010f8082f91000087c05910000ac005b10000ac805b11800a5805910000a580591180800404b11b0c00404b1030c00404b10e0c00404b118008082eb1007380405b103009fc05b1004e00405b1004e00404b1,0x1b0085804b11a0084c05b1030500405b1000500405b10000808a7b11a0180405b1030085804b1030084c0591004800405310000a3c0591002f80405b1000700443b1000080843b1000000443b10e0085804b1010b0082eb1,0xa1805a1000180449b9000081449b1003000405b1004a80405b1004a00405b10000a4c0591000088005a10000005abb1100085804b19d008580531004e8040531007400405b1000d80447b1000080847b1000000447b1,0x30081404b10e0081404b12a008140531001500405310d0081404b1002e80405b10d0085804b101028082eb1000087c05990d0c00404b103008a405b1002d80405b1001c00405b1001c00404b1031400405b10000a1c0591,0x87c05d1140c00404b1004680405b1004600405b1031b80405b1004280405b1004200405b1004180405b10000a080591004080405b1001100405b1000000447b90000004a7b9000000443b9100081404b11b0081404b1,0x27805f9000007c49d900003c005d9000181448f9000000235f9000000233f90000001dff9140081404b1004000405b1002680405b100490040531000000447f1004880405b1140085804b1000000443f10000b5005b1,0x28c05d9000028c43d9001101404f1000001446f9000001442f9000f81404d90000060a6f9000c07c04d9000000237f9000000da5f900050240579000000167f9000186404f9001f06404f9000006566f9000027c05f9,0x47403390e008100f8900008c4619901028d00fa1000025c0b7900009cc0bb100000052f39000000239f900002d005d900002d047d9000988005e9000028405f9000188005e9000d0280579000504c05d91a0184c04d9,0x1801fb90000005b3b90000005b1b90001804b5b90000005afb100002640b7900008c80bb100000053339000085865b1000001531e9000000531a900002c40ff90000001e3f900050040fb90000005adb90001804b3b9,0x5439da0000054395a000009839da000f02439ca000f0043992000089439920102024398200000783bd900000943bd900020243bc900008103b91000026c033a000026803ba0000814ebb100000023db90000015b5b9,0x82439a2000000c3bd900000243be900000043bb1000005416da0000054165a000009816da000a810134a000f02c12ca000a804099a000a804091a000f004169a000082c4b9a0013004099a010202c138a1e00810138a,0x95419990000c7c19b10001805b7b900008c897b1000002816da0005010134a000182c12ca0000054033a0005004099a0001804169a000009803ba000082c13aa0300810138a000002839da000182439ca00018043992,0x5004133a00000045bb2000186402ba001f06402ba000c8045ab20001804b9b9000027c03ba000180489b9000081489b1000027803ba00003cc033a00003c803ba000018019b9000000645b9000000643b9000000641b9,0x15d3b9000013419b9000015419d900000045db1000084c41aa000084c57b2000028403ba000180441aa000180457b2000d028033a0005004279a1a01804269a000700541b1000000541b10001805cdb900003d003ba,0x4c5df9000000c5df90000028416a0000028577a000184c40ca000184c56da000d028265a00002c4137a00000005ff90000064147a000000c5afa00000642a7a00000f85afa00000645ef9000000247f9000181488f9]
def p10u2d5 := pageBank extraWords 7 125 50 #[0x2ee0164400000bb4059100041625016440260081005910810160901607c01020240581000016091ef24001020247b8100013601014c40004d00405b100014401016c404f5100404b10000021f016440000000443b100009c0110ac400000bb00591,0x4c01016c40010582405a118040809016040000a82c04d900002a0b011640000002c7ed900004c0b01364015020240549000008091ff2401e0582404c90000020411e440150081005910054020401444000008107f910078020b01244000008104391,0xf83201012c40000c80566b100013e01016c400000bc005910001e601014c40007900405b10000000177ec40000f8140c9900004405032c40000502c04d900280809015240030582404c900002a01014c4000000047fb100280204016440030082c0491,0x43e05012440004f00405b1000002b4016440010988005a100014201016c40030088005a100681401014c400a0084c0591d00c02130124400000a8c0591000002a310e440010b07c04910060021f012440007a00405b100280209014c40030c80404b1,0x92764000000983bd900003c090ef240000f0043b91000002250ee44001020243b810000029902cc40000081531a10000000178ee400000a5c0b3100001420015a40030988004c900681413011640000c828047900003215011e400000065eaf9,0x6090ef24000018043b91000002090ee840000a82c124a00002a0105a680000a804161a00004c0105a6801500810130a0078020b04a280000a824394a00002a010e6480000a804391200004c010e64801e008243982000000150ef64000000543b59,0xc021315a4801a05004261a0000000117ec40000c828023a0000060116ac80000c854023a00007c0116ac80000c8045eb10000140b0492800005004169a0028020404c280030082c128a000014090e528000050043992000c02090e608000000283bd9,0x285d7900000613173640000504c404a0000141315968000000285a7a0000000317be4000000545a7a0000003e17be40000084c5db100000601176c400005004412a0000140115cc80030084c408a]
def p10u2d6 := pageBank extraWords 6 42 50 #[0xd02802130104401905004043100642a01010c40000c805eab1002816090112400a0082c049150040809014046010582404810054160901124000058247ec90054020b012440150082c04110098020b01246a01020240501000408091fe07c01058240481,0x7c0117ac400a0082c120a002802090e408000050243b49000014010ee44003008243b810054020b0482801500824390200002a090ed240000a8043b9100002a010ec44000130043b91007802090ee0400a0988004490028022001484601098800481,0x141317164000000285e7900000015179e4000050045d31000c02131724400a0084c400a0028021315848000050045a320000060117ac40000a8045a32]
def p10u2d7 := pageBank extraWords 5 8 50 #[0x28021317044000050045e3100002a01178c400a008243b01005402090ec054010988004015004160901006a01058240401]
namespace Cp8u4d4
def R := chunk book p8u4d4 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe noNext ok
theorem c0 : R 0 4 0x20040180100200c0580700201c0180100a0040080100a0240580b002004008003f600c0180300600c0180300601c0180300600c0e81d00600c0380100600c018330060240680300601c03807004b04008030020040180b00600403801002014008050020140080b016004008010007ec0280500a014058070020140080500a014058050020140080501602c00805002104078010160ac0580b00200160 = true := by decide +kernel
theorem c4 : R 4 3 0x20240180901202404809006034018090060240180900602404803016028e780901200c048030120240480300e024048090060240480301200c0480300e008fd809006024048030120240480d006024018090120240180101200c04803016028fd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c4))
end Cp8u4d4
namespace Cp8u4d3
def R := chunk book p8u4d3 p8u4d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem c0 : R 0 4 0x100a0140280501601c0080500201402805016014008050020140580b0020140084101e0040582b01602c00800006134098730263641086f0260fc0981e79201c0180300e00c0680300e0240583101201c0780501605c0480701e0240480501201c00809002018018050160940080700201c0480900a0240680d0120240280900e01c0380501e01c0481900e0140780700a06a9f80500a0140280b00e0040280100a0140280b00a0040280100a02c0580100a0040582b01602c008010761640981f0261241081f0261440900070e004008010020340580700201c0c80102201c0d8010220040080d00201c0080703a0040880701e0040880701a01c0080703a0040b81200201c0783d0ca0040b80701a04c0681901a0640681b01a0640381d00e0640380f00e062cb = true := by decide +kernel
theorem c4 : R 4 4 0x100a0140280501601c0080500201402805016014008050020140580b0021042080100a02c0580b0320140080000c0140983f0266ac108ab0261440900079201c0180300e00c0680501605c028070820040581300a01c2080b0060140280100a01c00805002018038010161d4008070020140280100a0240680d0020140380108201c0281b0020040380108201c0082b00e01a9f80300600c0180302200c0880303a00c0880300602c0180300600c0880303a0d80280303a064bb80303a00c0180900e00c0880302200c0e80302200c198030120540181d0060440587501605c0181d0060740587501604c05802b2e0040080b00e01c0080700201c0080b00201c0080700201c008070161dc0580b01602c0380700e01cd784d07a6b41086f07a6ac1e849024001c3 = true := by decide +kernel
theorem c8 : R 8 4 0x200c0480301200c0480901211c0480908e0240480f01202423803016024048080160240480f012024018090120240480901200c04809012024048030020140480508e00c048330020040480508e00c0481101600a9f80100202c0380700201c0080700202c0080700201c0080700201c0587701602c0580b00e01c0380700e0740e8a519e0f4468211120f42883d1b204c0f3c900600c0180300600c0180301601c0180300600c0180301600c018030060740880b01600c018090160ac0580a012134189030621bc138ab04e07c100007920240180301200c0480901205c0480908e024048130120242381500602404809012024018090120200480901203c048090060240480901201c048030020140480508e00c0481b0020040480508e00c0482b01a0329f = true := by decide +kernel
theorem c12 : R 12 4 0x101203c048330120cc0480f0120f40480f0120b40483300e0f40081d012024048090120240380900a03c04811012020068090120140080501e0240880901201c0080501e0241580701e0240280f0120740387700e1daaa8010060040080301600c008070020040280100a0040280101602c008010020040300b00e6bc0600900c01c0383a5ae00c0180300600c0180300601c0180300600c0180303a0440380100600c0e803006024068030060240380700e0dc5483709a09c2683600a0dc2c002000f240180300600c0180300600c0480100600c018030060dc0880700200c0181900600c0480300600c0380700e018058a904e6b41390304e0fc1381f024001e4 = true := by decide +kernel
theorem c16 : R 16 4 0x20040180100200c0580700201c0180100a0040280901602c00801002004039b500e32c0600d00c01c0383a55600c0180300600c0180300601c0180300600c0180700200c0180306600c0480d00600c0380700e00c1b8a906e31c139b306c0141b859196141c380300600c0180300600c0180900200c0180300601c0080300600c0c80301200c0180300e01c0380736a2a4138b904e40c1383f04e07c0985070e00c0180300600c0180300602c0380300600c0180300602c0180300602c0580300602c0580b032008069b306240c189b104e2ac1381f042141c3 = true := by decide +kernel
theorem c20 : R 20 4 0x404803012024018090120240680301200c048030020240180900602c0580503e0144480801a0200480d074aac0180300600c0180300600c0280300600c0180300a0240180300600c0e80901200c01805012034018113720445d8333660cc268270b207c0f38700600c0180300600c018030120240180300600c0280900600c01803032014048030060140480900607cdc82736e09c8182720609c0f83103ce1c0080101601c0380100e004038010160040380100e0040380101602c0581b00202c0580700e01c0781d00e01c658c707a2e4109b107a6ac1e849026141e4 = true := by decide +kernel
theorem c24 : R 24 4 0x80300600c0180300600c0180900e00c0181900600c0180301200c0180300600c0580b0060cc1980b01602c0588d2b209cdb82717209cd682703e0f4243c9012024018090060240480900601c0480301202401809006024018070060244680903e024da80801601c1d2ab00600c0180300600c0280900600c1980300600c0180901200c0180300602404803006014048090120ccac8333720cc548331520dc2c83b03ce1c048090120240480901601c0280901202404809016024028090120240280b0ee0140480b0160241983301602c448bb02e6dc189b10621bc10849062079e4 = true := by decide +kernel
theorem c28 : R 28 3 0x100e00c0180b00601c0580701601c0380100e02c0580700e0240480700e01c0380b11a0344480b19602cd7807074b5c0180300600c0180300600c0580300600c1b80300600c0180901a00c01803006024058030660cc0580b01602c0c95904e2ec0c8c70321341b85914a121e48010060040080301600c008070020040280100a0040580b0020040080100e0ec038a501a07c038cb00c00955 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (cs c28))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk book p8u4d2 p8u4d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem c0 : R 0 4 0x10660cc198330660cc158330560b4198330660cc088330560cc1983302215413847036044138470361541581b19a3d44d99513664c258ab0de13c3084279211c2384708e06c1682b08e1042384708e06c2384108e1042380f0361044981708211c1581b0561542382b01e3549d8a727229cc88c11560fc1f839084f24008010020040680b00e004038190020440381b0020440080101a0040380100e0740081100e03c0081100e0340380100e0740081702401c0380f07a1940081700e0340980d0320340c80d0360340c80703a01c0c80701e01c0c00509a0a4398290920d43782907d9cc088110220440c83703a0440d8110220440c81103a0440781103a0640e81101e0580181d0321540d81901e0642284d07208c1c85b0c213c1c83e002109e4 = true := by decide +kernel
theorem c4 : R 4 4 0x80901e02419809066024078090660240d8090660240780502e02407809012024048090120140480501e024088090120240480504a0040280f0120440480901e014048050360240c8050120140780903a014078090320947482533605c668251a8014226310660cc198330660cc0883304a0cc198330660cc088c503a11c078330663240883308e0c40883308e0b41283118a674629990963d46293b09a134758427920cc198330660cc1981106611c078330660cc198110aa09c2380f0660cc7381106611c198110660941682505a3a4ce84b32e12cca84b2721cc11839084f240780f0360b41680f05603c1280f03603c1680f04a03c1280f05a06c3282b0360ac078250360941683c0120b4cd9990f265c609930f26442485b072109e4 = true := by decide +kernel
theorem c8 : R 8 4 0x80300600c0180300600c1980306600c088030660240380300600c0180306600c1382603200c088270aa00c1380900e00c018270060cc018330060440183301200c018330060cc018110060cc0580b0160940582d0160940582402e2a43188d0c640c3183f0500033980700e0340580b00e02c0d80701e02c1580701e02c0380d00e02c0380b05a01c0780b04a01c0780b00e02c0683d01a06c0681b01a0ac0681b01a01c0582d01606c0582501606c0580b0160f40583d05a4040583d0780540582514a33c3f88d06a2243f99f0500033980300600c0180300600c0d80306600c158030660340580300600c0180306600c1980302200c1980d00600c0180306600c1382602600c088270aa00c1380901a00c1980304e00c0880304e0240681301a0ac0681b01a0ac0682a0221342e9030ba224318ab068003398010020040080d01601c0d80108e01c1580108e01c008010020340080701e004238070820042380700201c0680701e0040b81201e01c2083d1260040b8070020340d80d0360341580d0360341380100e0ac0380f00e0ac0384001802c1483f05267c1a8ab05000339 = true := by decide +kernel
theorem c12 : R 12 4 0x811022044088770220740887704a0440881d022074088770220741302103a0440782b04e0443b82b0ee1540e01f3460e4818393422ac5584b09e3041f3c900a0140280501601c0080500201402805016014008050020140580b0020140084101e0040582b01602c0080003806c090190240241001302403c0900279201c0180300e00c0680300e0240583101201c0780501605c0480701e0240480501201c008090020180e8050160940080700201c0480900a0240680d0120240280900e01c0380501e01c0481900e0140780700a06c050170162940a011014032f780300600c0180300600c1980306600c0880306602c0180300600c0180306600c0e83603600c0881918a00c0e80900e00c018370060cc0183300604401833012054018330060cc018110060cc0480b01609405831016094058170322a40c8cf0c61340c00a00800339 = true := by decide +kernel
theorem c16 : R 16 4 0x805082014088050220142080502201415801026014208010ea0140880500a0140280100a004028010820142380500a004000270020140084100a11c0080500203c028010560140d80100a00420805036004208010821d49687517a0480f00d1aa094226310220440881103a0440e8110ea0440881103a0701281d02203c2081d0220746481101e05c0e8110ea05c3a81d2ee2a4bb8b50a66880593b18a1347183e792044088110220740881d02203c208110220741302303a0440784103a0440e90102203c0881d0221d4128750ea4b45485316e14c8183f27212c118a707cf24208410560943b8410ea1043a8410561043a8410ea1043a8410ee0ac3b8650821dc2087704a0f4128650ea1d45e8b534a2dd209a133e6443c85b14e0f9e4 = true := by decide +kernel
theorem c20 : R 20 4 0x4198330660cc1983303a0cc208330660cc1983205a0440884708e0cc198110223242384703a04420817026074bc8b12f2414649a309a3d42584d09e139e48110220440881d0220740880f08e0440881d04c0ac0e81101e11c0e81103a0447384108e0740884108e03c0e84f16214cd385320640cca84b04626c273c908e11c238470ee11c3b82508211c2384701e11c3b84708211c078310820ac3284108e1dc1581708e39c3b80f112414539a70726844499318216c4d84e7920140280500a02c0380100a0040280500a02c0280100a0040280b0160040280b01602c0c8050020001302502408c090290400840900f024009c3 = true := by decide +kernel
theorem c24 : R 24 4 0x4088110220440e81103a0443b8110220446281d0220740880f02e0740881d02203c158190224bc3b8170ee074809590a6414808b519e6646284d1ae169e48110220440881d0220740880f04a0440885503a0440e81101e0440e81103a0443b82b04e044738770561dc0e88d2b214cd385316e234cb84b0461e42d3c900600c0180300600c0180301601c0180300600c0180301600c0180301602c0180301202c1580b0140b8168300560c01882604209809820004e1c048470120cc0483301211c0483301211c0481301211c0081300a0440480901202404809002024028470120cc048090120201780500a014238090660240480500a03c028470120cc0080500a11c0481b0020ac0082b08213c2088901c078088cd02e11318 = true := by decide +kernel
theorem c28 : R 28 4 0x40180300600c0180300600c0480100600c0180300e0040180303200c0180900600c0180700e01c030340660981b82605609811826032048013870120cc048470120cc048470120440484701203c0484700a07402825012024048090120201a80500a01423809066024048470120240280900a11c048330120240080500a11c04833002014028470120cc008250120440788d01e13c0792c02e3a412844c620cc198330660cc19033022044238470660ccd48330660440884708e0cc1981d02203c2381d0221042380f01e324ac8c9162324548a933a31426895044f240282500a0440281100a0ac0281100a0940081300a0940087700a0440280500a014008050020140082500a03c0280504a0040280100a004158050360040280100a0041280505a02c0282d0020940281b002094008250ee234098890ee2f45299b04a11318 = true := by decide +kernel
theorem c32 : R 32 4 0x80100202c0380700201c0080700202c0080700201c0080700201c0587701602c0580b00e01c0380700e0740e03c0760f01b8200620f01483c012048013c900200c0080100602c0180100e004008050020140080b016004008010020181a80607a0301780604e0180e2ab00600c0180300600c0180300e00c0180300600c0380100600c0e803006024068030060240380700e0d8198360760981683604a0d80d038004e1c0480f0120cc0483301203c0483301206c0483301203c0281701203c048090120240480900a0240280f0120440480901202402800072014078090220240480f00a0240281b0120640280900a03c0481d00a03c0481904a254128d702e13c128e200a3ab18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (appendSafe (cs c28) (cs c32)))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk book p8u4d1 p8u4d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem c0 : R 0 4 0x10660cc198330660cc158330560b4198330660cc088330560cc1983302209819847036044138470361541581a0600bc4d02d1340ac2501e02401c3000079211c2384708e06c1682b08e1042384708e06c2384108e1042380f0361040b02908211c1581b0561542382b01c098128a6046298108c003c04002838000f24008010020040680b00e004038190020440381b0020440080101a0040380100e0740081100e03c0081100e0340380100e074008170240740380f07a1940081700e0340980d0320340c80d0360340c80703a01c0c80701e01c0c01a0320a00b82802a0d0098280219cc088110220440c83703a0440d8110220440c81103a0440781103a0640e81101e1940b81d0321540d81901e0600700d07002c1c0090c001c1c004004001e4 = true := by decide +kernel
theorem c4 : R 4 4 0x80901e02419809066024078090660240d8090660240780502e02407809012024048090120140480501e02408809012024048050001140280f0120440480901e014048050360240c8050120140780903a014078090320901e8240720581882404c068076310660cc198330660cc0883304a0cc198330660cc0881c08611c078330663240883308e0c40883308e0b4128311880ec620370940bc62024030030200007920cc198330660cc1981106611c078330660cc1981104c0fc2380f0660cc7381106611c19811066094168250580f01d84a06a1281684a04405805838000f240780f0360b41680f05603c1280f03603c1680f04a03c1280f05a06c3282b0360ac078250360941683d05a4001c0370f00d46002b0f00800a009070001e4 = true := by decide +kernel
theorem c8 : R 8 1 0x20140280500a02c0380100a0040280500a02c0280100a0040280b016004028010160ac0580b002000220430240fc090470400cc09029024071c3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c4) (cs c8)))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk book p8u4d0 p8u4d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem c0 : R 0 1 0x4088110220440c83703a0440d8110220440c81103a0440781103a0640e81101e0580881d0321540d81901e0600700d07002c1c0090c001c1c004004001e4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d5
def R := chunk book p9u3d5 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe noNext ok
theorem c0 : R 0 3 0x2014028050120103780500a014028040de0140280501201037 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 4 0x10160240380701201c0380701201c0780700a01c038090120040080500c73c0280500a014058070020140080500a014058050020140080501602c00805002104078010160ac0580b0020016080701601c0480700e01c0480701e01c0380b01201c0280700e00400801002040fd80500a0140280b00e0040280100a0140280d00a004158050020140580b0020140084101e02c3580b00200155 = true := by decide +kernel
theorem c4 : R 4 4 0x45080500a01c008070160140580701601c0380101201c0317700a0140280501601c028000060140280500a01402805012010c680100a0040080100a0040380100a0040080b000004008010006340280500a014088050161ac0280100a0140280700a01400805012010dc = true := by decide +kernel
theorem c8 : R 8 4 0x40280500a014058070020140280100a01402805012010b080500a0140280500a0040380100a00402805012010a580500a01405805002014028050560140080b0160040280100a010d180500a02c0380100a014008a300a01402805012010a5 = true := by decide +kernel
theorem c12 : R 12 4 0x40380301200c0081101200c028000060240180101200c00811006024018030047ec01807032014048050020440180301200c018050000040480701e01400803006024018030060240127f00a0140180502201405807002014028011460140180500a014048043720040080b00201c0280100a0041580100201c0080b0160040080100a010e7 = true := by decide +kernel
theorem c16 : R 16 4 0x40180100601400801002014008050020140080b0160140280100068c0180300600c0180300600c0580700600c0180300600c0580300600c0181d02202c0580300602c1586b0160296080300e00c0180300600c0180300e014008030120cc0180300600c0480839e0040380301200c0081101200c028011460240380f006004048030020440480300600913 = true := by decide +kernel
theorem c20 : R 20 4 0x20140380b0160140280500202c058070120040580b00a02c0518d0020240080100a0040280100a0240080101600400801002000c680d00601c0580b0020140580700a02c0280b01601c03801016004051b90160040380300602c0380500202c0580b00a00c0080b016000c6 = true := by decide +kernel
theorem c24 : R 24 4 0x80100202c0080100e01c028010060640280100201c0780100e0040580b0020040021100e02c0380900e01c0580700e0240d80900e01c0580900e0140380700a014008004222bc0180100c1640280500a014058070020140080500a0140280500a01400805012010dc = true := by decide +kernel
theorem c28 : R 28 4 0x80100202c0080100e0140080100a0040280100202c0082b0020040080039e0040080700a004008050020040280100e0040580903601400801002004001e500e02c0580900e01c0480700e02c0481b01201c0280700e0140080100073c008010020140080100a0040280100a0040580b002000b0 = true := by decide +kernel
theorem c32 : R 32 4 0x40280300a0140280500a0140181100a0140480b00a00402805002104028043ca004018010020340580300201c00801002014008050020140580b016004008010008440680b00e01c0380b0020140580b00a02c0380900202c0080b016028dc8050020040080100a004008050020040280101202c05801002000d1 = true := by decide +kernel
theorem c36 : R 36 4 0x100600c0080100a00c0080100e0040280100a0040580b0020040080037200400801016004038050020040280100a0040080b0020ac00801002000e780500a0140280500a0140280b0560140080500a00420805002010d18010060040080301600c008070020040280100a0040280101602c00801002000fd = true := by decide +kernel
theorem c40 : R 40 4 0x80500a01404805002134008730023640586f0020fc0081e2ee004008010020140080700a00400801016000028010005840280500a0140280b0d6014008050020140280500a01c0280100a024021cf00600c0180300600c0180301601c018030060640180300602c0180300600c0e81101602c018030160ac3580b0161a976 = true := by decide +kernel
theorem c44 : R 44 4 0x801002004028010020140080500a0040080b0160040016101a02c0180b00e00c0580501601c0280101602c0580b0160040580b00073c0280500a0140280109a004398011b202c2780107e0041d177006004008030020140180100a0040280100a0040580b002004008010021a8f2 = true := by decide +kernel
theorem c48 : R 48 4 0x4048010020140180100a0040280100a0240080b01600400801002000dc8050020140084d00207c0084901607c00851000000a5801006004008010120040180100a0040280101601400801002000d18010020040580100e004038010060640280100e0040380101602c00801002000fd = true := by decide +kernel
theorem c52 : R 52 4 0x200c0180300600c0186b00600c0180b00e00c0180300600c0118d00200405805002004038070020040481b00a0040384101602c01801002004008004220140080100201c028050020140080100a02c05803002004008003460140280500a02c0380100a0040280500a0340280100a0040280b0160040280b01602c358190020013f = true := by decide +kernel
theorem c56 : R 56 4 0x40280100a014018010760041d80114a02c278010a20000117700a004028011a60040f80109202c0f8010a20000214b00e0040080300601c6980711a02c448070a201c6c80103c5dc008030020040680b00e004038030020040280100a02c0580901602c0080100200108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (appendSafe (cs c28) (cs c32)) (appendSafe (cs c36) (cs c40))) (appendSafe (appendSafe (cs c44) (cs c48)) (appendSafe (cs c52) (cs c56)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 4 0x150540480882001e0480600a01205c0b82102e04c0b81302e0841081302e04c498650260800082104204c092c100e01c0680b01601c0584300e03c0500700e03c0580707a0340380b00e02c1e80701e02c1e80701e02c0383d0160341e80d0420340d80d0420340d80b01a0f40582d0160f4058250160f40580b07a01c098120094fc0780f0360b41680e00603c1280f0ca06c0782d01e0f40782501e1941681b0ca0840d8250361941283d04a0b43281303e2498c8010020040080d01601c008070320040880703600408801002054008070260040381d0020440380f0020440380d00e0040381d00205c0900100e03c1e86500205c0682101a0640682101a0640381d00e0640380f00e062b5 = true := by decide +kernel
theorem c4 : R 4 4 0x101202c1880100201c0780701201c0480700201c0080601601c0500700201c008070120240280900e0340301d00e0240380900e01c00801020e1c00801002004098010020341080100e004008070320040080b002004018010220040380f006014048050060140000901201c0780500200c0580901600c0080900102c0280500a0440281100a05c0201b01a02c008050020140281100a0440281700a05c068050020140080501a064068190020740281900209407801026034108010260140b80104a04c4980502e0040681701a03400800aaa00400801002034058070020180c80002e01c0f8010760040080d00201c008070260040b8070260040b80d01a01c008070260f43280701a04c0682101a0840682101a0840381300e04c0381300e04a73 = true := by decide +kernel
theorem c8 : R 8 4 0x45680100202c0380b00601c0c8030160dc0480d03600c008110160340180d03200c048030160dc0180301200c0180b01403c0480b05a02c058030160dc0180900602c1b8030060240148f0020040080101a02c0080704200c008110020180f8030020440080100200c038190060240180102200c0180900600c0280001a0240380f00a0040180301200c0180301200a2680700e0340380100e0640280b02e0040380300e0040381300e0240380100c0640380100e04c0380a006004038030060340680501201c0180700e01c04801002042058010020040080d01601c0080100e06c008070320040180102200c0280900a00c0280002e0240380f00a0040180b01202c01801012001ad = true := by decide +kernel
theorem c12 : R 12 4 0x40480500e01c0480700e01c0480701e01c0280700e0140380b1ea02c7480d19a02c6a80a00e02c2180b084aac008010020040680b00e0040380100e03c008110020040680100e0040380100e03c0081100e0340380100e0741280100205c0900500e0340980d01a01c0780d03201c0380701e01c0c80703a0726880100200c038270060240180102200c018090060040080701601c0080300e074028011320240380f00a0040b80300a0000a80900e03c0280100600c0480300600c0480286e0040080d01601c0080100e04c01801022004030210060040880100200c038190060240180102200c0180900600c028000360240380f00a0040180301200c0180301200a1b = true := by decide +kernel
theorem c16 : R 16 4 0x80300600c0180300600c0d80306600c158030660340580300600c0180306600c1980302200c1980d00600c0180306600c1382604a00c088270aa00c1380901a00c1980304e00c0880304e0340982101a0ac0681b01a0ac0682ab2e0040180901200c0081101200c0380501201c0780300202401801022024018071ea01c7480748e034668071aa01810807084c640180901200c0081101200c0380501200c008090060040880301200c0393b00e4e4038f701a334038d500c07c030225da00c0180300600c018030060240281100600c0180300600c0480300600c0180301203c028030060440480301200c078f501e3a4078f7036334078d403a089ef = true := by decide +kernel
theorem c20 : R 20 4 0x101a0240480501201c05803006024048050120240680c0520140682b01a01c0680d0120341880900a0240681b00200c0480900a0240380d00e0140780d0126fc0680503601c028128f20340680d0160341080b0de0340580d0160301580b0d60540a80d04202c1381502a0540a80c05202c0b80d0420341080d01a0343582b01a0840682101a09c0682101a0840682101a0340681301a0840682101a0829f8030060040480b0620240280900e03c03809012014048070020240080604e0140582500201c008070120240280901a0340480900a0240080100e0140d8070120740380503601c0280e91e00400801002034058070260041f807002018138010560040080d00201c0980102e01c008070260040b80d01a01c0980102e01c3a82500e04c0081700e04c068210261ec0680d01a0841302500205c0381300e04c0381300e04acb = true := by decide +kernel
theorem c24 : R 24 4 0x80300e024058310120140480701e0240480501201c00809002018168050160940080100e01c0480900a0240380d0120240280900e01c0380501e01c0481d00e0140780700a03a318010020040780101e0340580700201c0080605a0041580101e0040780d00201c0080700201c0980102e0340d80d03601c1680103601c3a82500e04c1e80701a04c0680d01a0840081700e01c0381300e04c0381300e04c3a5810020040081300221c0680b00e0040380100e03c0081100204c0081301a0040380100e0040380f0020440383d01a0840383d00204c0381d07a0040980102e04c0380d0260340680d0360340c80700e01c0780703201c0e81cb0200c0580902a0c4048050120340d80d0120240280900e0040680901a0301580501a0ac068070020340480901a06c0280d0560240580b0120240280900e0340680503601c0488b00e0140780d00a08273 = true := by decide +kernel
theorem c28 : R 28 4 0x4858030120240280900e02c04809012024028080660140480901200c048083ca004008010020340580700200c038130060040880900e08c018010220040080300e45c018090060040880100200c018010220240380f00600c028000620240380f00a0040180301200c0180301200a738010e60043b8010020501980700201c00807026000188010260040981504e0040980707a0040980707a0040981502a01c008070ea0940381300205c038150260540a8070260501780700e01c0980702601c098070255540080b01a00c018090060340080100200c0180900601c0680301a0301780901a06c0680701a00c038130060340c80901a114018010220340180d04e00c0480301a0640180301200a3c = true := by decide +kernel
theorem c32 : R 32 4 0x201c0380d00e01c0480701e01c0582501200403809002014008070020240080607e0140582500201c0080702601c0480d00a0340380d00e04c0480700a01c0380700e01c0d44d00e02c0180b04e0040480100e0740380100e00c0380300e0040380100c0f40380a0760040380d0120c4008030060240180700e01c0180700601c0380e79201c0583101201c0480701e0040380900201400807002024008060720140582500201c008070120340280d01a0340480700a01c0380700e01c0c39d00e01c068070060040381900e02c0280b02e0040380300e00c1380100e0240380100c0dc0380b07a0040380a06a004038030060340680501201c0180700e01c0480700e03a26 = true := by decide +kernel
theorem c36 : R 36 4 0x20040080100200c0382700602401801022004008030060240180d00201c0080300e074018010220240380f0060040880300a0002380900e03c0280100600c0480300600c048028c601c0180300e0540680300e0240583101201c0780501605c0480701e01c0480900a024038010120040304500a02c1280100e0040680901a0240680d0120240280900e01c0380501e01c0481900e0140780700a06a9f80d01602c0580302a09c018090060340c8070020340180301200c0380101a00c0680c0860240681b01a01c0680301a08401801022024038450060340c80d00600c068190120340d80300600c048029ce0040380700e0040180b04e00c0480300e0740380100e00c0180900601c00803002018208090160b40080d01a01c0180301200c0180703a00c0381901201c0780300e0640180301200a47 = true := by decide +kernel
theorem c40 : R 40 4 0x201c0180700e00c0680300e01c0585900201c26807016134008070b201c0080700201c008070160940380100e0340680d01a0340680700e01c0380700e01c0303f00e0181e80700e0ec0380703d3440084d0020740085900213406827016464038370021340384d0021640080101a0040380100e0040304f00205c0680d00e0040387504a0182680009601c0604501a0340682101810c0380700e04c0304100c0e403036aaa02c0180301a00c0580b01a10c0280b04a02c0684d00a02c1280301602c0280b00a02c058070160340280d00a02c0680d00a02c0080b01602c0580700c1240580104a02c058430160041280b0140d40580aa2601412805022014088050560140880504a02c4180504a0040e80504a0140280500a02c0280100a0940082500a03c0280504a0340280100a0940082b00a06c0080b0020141280104a014168070761d4008250140ec00825002092cb = true := by decide +kernel
theorem c44 : R 44 4 0x40280500a014058070020140080500a014068050020ac0280100a02c0580100a0042080f0161ac058010001145f8130e604cf78200a204c3d8130d8ecc0180300600c0180300606c018330060ac0183301a02c0180300609c0180306600c1980302200c1980d00600c0180306600c138260a200c088270aa00c1380901a00c1980304e00c0880304e0340982101a0ac0682101a0ac06820b5a00c018090167b40480501201c0780100601c0380901201c0780501609404809002018278050160940080700201c0480900a0240680d0120240280900e01c0380501e01c048f900e0140780700a04a738010060240080f012004078010060740080127a00c0680300201c008090120040080100a024048090120040280100a03c0280902201c06807002004038750020040381300a0002380101a0340080100200289 = true := by decide +kernel
theorem c48 : R 48 4 0x40580900e01c0480700e01c0480701e01c0280700e024048010020140380b09a02c3980d09e02c1f80b0860281d80b0b4c0c0280500a014058070020140080500a014058050020140080501602c00805002104078010160ac0580b0020002484d0261cc098d90421bc0983f026079e480701601c0480700e01c0480701e01c0380b01201c0280700e00400801002044058830161cc0684f0160fc058430140d40585a65e0140280500a02c0380100a0040280500a02c0280100a0040280b016004028010160ac0580b0020041d85902607c0984904207c09851024011c3 = true := by decide +kernel
theorem c52 : R 52 4 0x80100a0040080100a0040380100a0040080b00015c0080100201c268070e601c6c80d0de01c1f80703e0181e2c100a014028050220140586b00a0040280500a01c02805002014048050000fc008590021cc008d90161bc0083f0020e9768010020046c8013820340580700201c008060aa000298010260040980d00201c0080700201c0980102e0341080d04201c1e80102601c0983d20201c0681301a0340682101a0840380700e04c038129ce01c058070160240380701201c0780700e02c0480701201c038090120040081101610c058e901a334058d501610c0500301610997 = true := by decide +kernel
theorem c56 : R 56 4 0x40280500a02c0280100a0140282b00a0040580b0020140080500a0042c8010e60046c8000c20343780107e0040f2d700a01405807002014028011460140280500a024028000be004268010e6004e080b0de0041f80103c9fc5080500a01c008070160140580701601c0380101201c0380a0ba02c8c0330e602c6c80b0de02c1f80b03caac0280500a0140580700a0002d80500a0140280500a014048050001640084d0021cc008d90161bc0083f00207960 = true := by decide +kernel
theorem c60 : R 60 4 0x40280500a014058070020140280100a0140280501201400039002134008730021240586f0020fc0081e52a004038050020040280100a0040080b000194008010020140280709a01c0f8070920340f8070a20180580703cb040280500a014088050161ac0280100a0140080500a01c0280500a0140083b0021640083b0021240588f0020fc000085da0140280500a0140280100e0040280100a014048050021340087300018c008d901a1bc0083f0020793f = true := by decide +kernel
theorem c64 : R 64 4 0x401807032014048050020440180301200c0180500015c0480701e01400803006024018030060240180709a01c398070920343780707cd6c0180300600c0180300600c0481b00a00c0180300600c0180900600c018030060240206500600c088090060240180f09a03c1180f0b606c2780f07c074213df00a0140180502201405807002014028011460140180500a0140480500019c0093d0021cc008430161bc0083f0020897680100202c0080700a004028010560040080700202c058010020040280500e1640387300e3640686f00e0fc0303700e07981 = true := by decide +kernel
theorem c68 : R 68 4 0x40380301202c1880900a0240380f00200c0480900a024038010120040306700a02c1280100201c038090120140480d01a0240480501201c0380700a03c0380708601c0280f00e01c0948f01a00c048150620240280901a06c058030120240280901a0040480d0181740280d0560340380d01a0240681b0120140480d036034068090120140480701a01c0280f01a0240c80d00a06c0380503539c0380301200c0081101200c028000b60240180101200c008110060240180300601c268070e601c2d80d09e01c1f80708601c2232f00601c018090160c40480501201c078010060240480501201c008090020182c8050160940080700201c0480900a0240680d0120240280900e01c0380501e01c0302300e0140780700e08252 = true := by decide +kernel
theorem c72 : R 72 4 0x8010020040080d01601c098010a201c0080703e00415801002034008070260040b80700201c0980102e034068070260040b8070260040b8070260341081310a0340680d04209c1d80102e01c0980702601c098070255540180502200c0280500a00c0180300a00c01803006014048050020140084d00210c008730021240586f0020fc008225da01c018090160c40480501201c078070120240480501201c01809002018318050160940080700201c0480900a024068010120240280900e01c0380702601c0481d00e01c2280700a03a4780100e00c048030020440480300a0045180900e03c0180101200c0081101200c0180300e1340387300e21c0684f00e0fc0384300e111ad = true := by decide +kernel
theorem c76 : R 76 4 0x40280500a014058070020140280500200c0083f00231c008b9002144058ed0020fc0081e47a00c0080700a00c0080100a0040280301602c0080100e31c038b900e144068ed00e0fc0381f00c1a93f80300600c0180300600c0180b00e00c0180300600c0180b00600c0180b0160240180b01632c638311720c42882707e09c1d8200d0d142384708e11c0d82d05611c2084708e11c1884708211c2084701e06c208160d21042382b0360ac9985505603960 = true := by decide +kernel
theorem c80 : R 80 4 0x100a0140280b00a0040280500a0ac0580b0020140080500600465801172004288011960347680107e0040f2ab00a014058070020140280500200c0085100231c008b9002144058ed0020fc0081e4229240280500e0040380b00a02c0380b01601c0380701632c058cb0a22e4058510163b40583f0160793f80100202c0280100e004008050020ac0580b0060040080100e32c038b900e144068ed00e0fc0306d00e07955 = true := by decide +kernel
theorem c84 : R 84 4 0x40281700a0140282b00a0141580100211c1580105604c0081300a0140280500a01c0280108203c8f80508e0040280500a01c0006d0021043b89300a11c008050020140082b00a06c0087700a01c2081900201c0082b002102c080901211c048090120240480f01e0140b80900a024088470120240480901203c0484700a0240280f0120240480901e024238050001ac0280901206c0481b00a02402811012014208090360140784100a0228980500a0240284700a02c038050020140080501201400803002144009f30027c40083f0162ac0083f0020895580500a0140080500a0040380100a0040280300231c008b90021440085101a3b40083f00207929 = true := by decide +kernel
theorem c88 : R 88 4 0x805082014088050220142080502e01415801026014208010ea0140880500a0140280100a004208050021040284700a014008000e2004028010820142380d00a0041580f0020ac0281b0020140084100a06c00841002102b580302200c0880302200c0880304200c088030220740087700a0940180302200c018030ee00c018110060440080500600c0180300600c0080300600837803006024028030060040280102200a5d80300600c0180304e0083780300600c0f8030320340580300600c1380304e00c0180304e00c1380d00600c1380304e00c1380304e0340680304e00c13809062034098200d200c1380304e0340680d04e0843680304d5540480508e024028050020240480900a02404805012014028030022d40083f0022dc008bd0162ac0083f00208960 = true := by decide +kernel
theorem c92 : R 92 4 0x40380701a02c0583d00e144058070161240387701601c068070160f40381301601c0583d00e04c058070160f40682107a2140680d01a084188df00e04c0680d0160f40583d0160f40583d0160f40583d0160b41b80b07a02c1e59700a0140280501601c008050020140280501a014008050020ac0280b0160040280b0d602c0586b0320040007118e04c5c81310a084428130f604c363b300600c0180300600c0180301601c0180300600c0180301600c0180301602c018030160ac3580b0160ec1d8310760c46f8270a20981282111ce1c0380300e01c0180d00e00c1b80100e31c0580700e02c638010060740380100e0040380100e0040380100e0040380d00c1c4068090760040680d00e01c0380702601c0306b00e01c0380700e01c1d80700e04a94 = true := by decide +kernel
theorem c96 : R 96 4 0x40580900e00c0180b01202c0580901602c0480b01a2ec0a81f01a424068ed01a1bc0681f01a0793480500a0140280b00e0040280100a0140280d00a0040280100a02c0580100a02c0580100a2ec5d81320604c44821076048348130dcd140280500a0140580700a0043580500a0040280500201402803002144008c70022e4008510141bc0083f0020796080300200c028070020040280100a0040580b00a0140080100e31c0381f00e1240681f00e1440302700e07955 = true := by decide +kernel
theorem c100 : R 100 4 0x40180300600c018030d600c0580700600c01803006014048bb0122ec0481f0122240106f0061bc0581e52a00c0180300600c0680300600c0181900600c0180101602c049f501207c048890063b40186f00607c0681e55600c0180300600c0180b00e00c0180300a024378091760240f80911200c768030de02c0f23d01a034038030160240180b01600c0580901602c0580301a92c0f81f01a224068ed01a1bc0681f01a0794a = true := by decide +kernel
theorem c104 : R 104 4 0x40180300600c1980300600c0180300602c0380300600c0280926a0245d80909e0243780315600c3780b044aac0180300600c0180300600c0180301201c028091760240f80903e024448031da00c3780d03c94c0180300600c0180d00600c0181900600c0180301602c028093ee0240f8091120240f8031da00c3780d03caac0180300600c0580700600c018050124d4048bb01207c049350063b40186f01607908 = true := by decide +kernel
theorem c108 : R 108 4 0x10160040380300602c0080b01602c0280300202c0080b01a0ec0a81f01a1240681f01a1440602901a0e94a8030060cc0180300600c0180300600c0180300a0240180300a024588090de0242780911200c558030de02c112c100600c1980300600c0180300600c0180300600c028090060245880909e0244480315600c3780337a024112ab00602408809012024018090060240580301200c048050660240480300a2c40284f00a424028ab00a1bc0686f01208976 = true := by decide +kernel
theorem c112 : R 112 4 0x100600c198030060240180300600c0080301200c01809006024268090460242480909e0241f80908a01c452ab00600c0183300600c0180300600c05803012024018090060240180909a024118090920242780907e0242280d37cb5c5780300601c0180700601c0380b01602c0380700e01c0380b03e02c5d81f03e02c8480b1da02c3780b03caac0680300e0340580100a02c0580501602c0380700202c0580101a0ec0f81f01a1240681f01a43c0602b01a0e960 = true := by decide +kernel
theorem c116 : R 116 4 0x40380300a01c1280500e0940180d00601c0580700e02ce18010060740280500e0040380100a0140280500e02c0380104a0040280f00e0340080d01a01c0380700e01c038070ea01c0380700e0ec0380702544c0480101e0240080100e02404809012024048070120040080100e35c0384900e2340588900e2f4038490020896080701601c0580300e0140380300e0740380301600c0380900e02c6780b11a0344480b17a0280180b08602c2d2c10020040080f00203c0680b00e0040380100e07c0082b00203c0080f01a0040380100e0040381300205c0681b01a06c0382d00206c0381307a01c0681301a0340682100205c0380700e04c0381300e04c038130ea24aaa = true := by decide +kernel
theorem c120 : R 120 4 0x40080300600c0380300e00c00807002024028010020040383b00e0ec0395b03e07c038b900e1cc0081e52a00c0180300600c018030060240080300600c0180700200c0c80300e00c0180300e01c3b80700e1b45482711a09c3682717209c398130d8dc40180300600c0180300600c0180300600c018090120ec019f900607c0181f0062e40187302a0e93480101201c008050020140480100202c008010020040084100e70c0381f00e1240681f00e48c0302d00207955 = true := by decide +kernel
theorem c124 : R 124 4 0x80300600c0180300601c0180300600c0180300600c0481f0120ec0188d00607c018b90061cc0f81e4fe00c0180300600c0181900601c0180300600c018090060241d80907600c4680303e00c5c8030e60040f29500600c0180300601c0180300600c0180300e024028070360245480311a00c0f80317200c3980303e01c0f2ab00600c0180300600c0380300600c018030120ec0483b0062340181f0062e4018730020791e = true := by decide +kernel
theorem c128 : R 128 4 0x80300600c0180700a0240280900e024048011060052880149e0045b80b49a004118050448f40180306600c0180300600c018030060240180300600c018090760241d8030e600c278033e200c39801044aac0180300600c0180100600c0180300600c048050020ac0180915200c4680303e00c0f80317200c3980103caac0180300600c0380300600c018030120ec0483b0065fc0181f0062e40187300207908 = true := by decide +kernel
theorem c132 : R 132 4 0x4018030120140180300600c0180300600c028010060241d80307600c4680303e00c5c8030e60040f27f15e00c0080703e0ecad81f0a00c86e80500a0140280b00e0040280100a014028050020140280500a0041d8010760040f8012b607c0f8010a2000182c100a01c0580b00a0140280101602c0080b00202c0580b01a0ec0a83b01a7e40681f01a07c068510180b94a = true := by decide +kernel
theorem c136 : R 136 4 0x100600c0180300600c0180300a00c0180300600c0180303a0140480300607401803012024018030120240280706e2a41b8cf04e4141b9fb06e6ec0781e79201c01807006004038070060241980100601c0380700e02c5480b14a0545d80b18e02c2680b09a01c0f29500600c1980300600c0280300600c0180300601401803006004048450121cc0188d00613c018b70061cc008225820240480901202404809012024018090220040480900a20c0282300a44c0284f00a0fc0391700a0893f = true := by decide +kernel
theorem c140 : R 140 4 0x80300600c0180303a00c0180300e00c0180300600c038010060640180d01a00c0180900e01c038371520dc6782724e0dc6383717e1b43637100e00c068030020340680301a00c0080d01a0040480d0760ec0a8a502a0ec0a83b02a31c0a84d01a0e94a80700601c0280300201c0180d00e00c0380100e01c058a901633c0a8bb01631c058c70161340381e4fe01c0480300201c0680900601c0e80701200c038070162a4058cf02a2ec058cb0161340383b00e1613f = true := by decide +kernel
theorem c144 : R 144 4 0x201c0380700600c0380900201c0480d01201c0380900e02c1d80b14a0ec5d80b19602c2680707601c1d29500e0240180100e01c0680900601c0e80701200c0380700602c5480b19e0545d80b19602c2680707601c2c2ab00200c0080303a0040180100201c0080100e2a4038d300e34c0a8bb00e31c0384d0020791e80100600c0481d0020040280300200c008010060040080100e2a40384d00e70c0a90500e7ec0384d00207955 = true := by decide +kernel
theorem c148 : R 148 4 0x80100202c008010020140080100a0040080b0020ac0080100e1640383b00e1240688f00e1440303f0020e95580300600c0180300600c0180100600c0180300600c0180900a00c018030060240282b00600c088090160240080f0b203c0f80f09206c0f80f24604c753c90020040380700a004028010020140080b006064028010020040385900e07c038a501a07c0385100e07c0303c582014018090060240380900602419809006024048050660240480300a20c028a500a2c4028b500a1340584d0120896b = true := by decide +kernel
theorem c152 : R 152 4 0x8050060140280100a01402803022014058050020140280100a0140085900207c0084900207c0681f00248c000465ae004018010020340580300201c008010020140080501602c05801002004008070da01c3e80d0da01838806088b040680b00e01c0380d0020140580b00a02c0080b0160140580b01a0ec1d83b01a2940681f01a07c068cb018109608050020040080100a01c008050020040280b0160040080100e1640381f00e1240681f00e07c0306b00c10155 = true := by decide +kernel
theorem c156 : R 156 4 0x40180300201c028030020040080100a0040580b0020040080100e0ec0383b00e37c0f81f00e1440304f00207960801002004058010020140080100a0040080b0020ac008010020040385900e0ec038a501a23c038cb00c1340083a5ae0140280500a0040280500a02c15805002014028010b20040f80103e0042480d03e004288000949a40380300e01c2480700e2940180d00601c0580700e02c6980100e1640380700e0040380101a0340580700e02c5280100e1240380d01a0340680700e01c0380700e1d40380700e01c1d80700e07a68 = true := by decide +kernel
theorem c160 : R 160 4 0x95f00600c0580301600c0580b01202c0580b01602c0580b01a0ec1d83b01a294068bb01a32c069190160795580100600c0080301600401819002004048050020040080100201c1d80707601c5280d17601c6380709a0040f2c100e00c0180703a01c0080700600c0680700600c0380700e01c0380b15202c678153ea02c6580b0b202c2c80703cb5c008030060040180b006004008070020040080100e0ec0383b00e294068bb00e31c0384d00207934 = true := by decide +kernel
theorem c164 : R 164 4 0x80700601c0183700e01c5280301a00c0380b00e0140582501201c0780700e0140480700202c0680b00e0240580700201c0380b07a0040384900e0140480d01a0140480700e0240480700e01c0280f00e014075290060140180100602c01801006004028030020040080707601c1d8071a60545d80718e01c2680103c9fc018030020740080700a00c0180300601c018050020040680100201c5480709201c2c8153ee01c658070b20040f2d700200c0180b006004008070020040080100e0ec0383b00e294068bb00e31c0384d0020791e = true := by decide +kernel
theorem c168 : R 168 4 0x4048030060040180900602400805006004018010020040080709a01c228071ae0345880716a01c26801044aac0280500a00c0283300e0140480501202404809012004418014a60043780107e02cf680109a0141127f012024018090060240180301200c0080301200c1980301200c0484d01208c048df01213c0483f01208c038f8582004018090060cc0080301600c00801006004008090020240080100e0ec0383b00e294068bb00e7cc0393d0020896b = true := by decide +kernel
theorem c172 : R 172 4 0x8010020040586b00201c00807002004038010020040380100600c038a500e33c0388d0162240385100e3640083a5ae004008010920044380d01601c0080700201c0f801076004098010260340080700201c008070260040b80d0420341080707a0040980701a04c0680d01a0840682100e01c0381300e04c0381302624a7380100202c0380700201c00807002034008070ee0040380100e0040586b01602c0580700e01c0380703a0743e8cf07a2341088907a2141e9ef0261b1d980300600c0180300600c0180b00e00c0180303200c0180301600c0180301602c018030160ac3580b0161ac369270621b41888904e214130510421b1d9 = true := by decide +kernel
theorem c176 : R 176 4 0x10020040580700201c3580100e0040080100201c0080100600c038a500e2940388d0162240385100e3640081e58201c0580700201c0580700e0040387700e02c0580700e01c0380700e01c0e80b19e02c4680d11202c2880b1b202c2480703cc640080101601c0380100e004008070020040180300e294038a500e2340588900e144038490020793480b00201c0380100e01c058060e601c0380700e01c0381d01634c0588d01a224058510163640381f00e12155 = true := by decide +kernel
theorem c180 : R 180 4 0x80100201c0080500a004008010160003a8010020040084100e34c0381f00e1240681f00e144030550020795580500a014028050161ac0280100a0040280500a0140380500a0140083b0021640083b0021240588f002144000525ae0040080700201c0380700201c008070020040180300e34c0388d00e1240688900e144038d90020793f8af00201c0380700e02c0080701602c0380700e01c01803016424058a52b623405909016144058d901607955 = true := by decide +kernel
theorem c184 : R 184 4 0x10020040580100a004008070020040181900a0040380f00202c058010020040080100e1640381f00e1240681f00c1b40303700e079a280100201c028010020140080500202c058010020040080707601c1d80714a0343780707e0181c80103ca540080b002004038050020040087701602c0380100e004028010020040080709201c46807092034448070a201c6c80103cc0c0080101601c0380100201c038010020040180300e21c038a500e5fc0593500e144039c100207934 = true := by decide +kernel
theorem c188 : R 188 4 0x40080100202c0080100201c008030320140080700202c05801002004008070b201c0f8070920340f8071960183080103cc0c0080100e0140080100a0140080101602c008010020045180707601c1d80710e0349a8070a20182f80103caac0680b006034038030160140580101602c0580b016004058010160341d81f03e0348480d03e0346580c0ba02c0f2d70060040080300e0140180100a0040280101602c008010020040007700e0ec0383b00e294068bb00e1440305900207976 = true := by decide +kernel
theorem c192 : R 192 4 0x20240380300e00c0480301200c028000ee0040480306600c0480300601c268070e601c5280d09e01c1f80603e018112ed012004038050060040280100a0240080b016004008010020045180707601c1d80710e0349a8070a201833801044b5c0080101601c0380100201c0080900e004038090020040180300e21c038a500e1cc0586f00e0fc0384300208960801006004038010120040180100a004058050020040080100e0ec0383b00e1240681f00e1440306300207955 = true := by decide +kernel
theorem c196 : R 196 2 0x20040180701200c0080301200c0080900a0040480301200c0180300e1340387300e1240686f00e0fc038430020896b80101201c0180700602401809006004028011460040480306600c0480300e1340387300e21c0684f00e0fc0302100e10981 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20)))) (appendSafe (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))) (appendSafe (cs c36) (appendSafe (cs c40) (cs c44))))) (appendSafe (appendSafe (appendSafe (cs c48) (appendSafe (cs c52) (cs c56))) (appendSafe (cs c60) (appendSafe (cs c64) (cs c68)))) (appendSafe (appendSafe (cs c72) (appendSafe (cs c76) (cs c80))) (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (cs c96)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c100) (appendSafe (cs c104) (cs c108))) (appendSafe (cs c112) (appendSafe (cs c116) (cs c120)))) (appendSafe (appendSafe (cs c124) (appendSafe (cs c128) (cs c132))) (appendSafe (cs c136) (appendSafe (cs c140) (cs c144))))) (appendSafe (appendSafe (appendSafe (cs c148) (appendSafe (cs c152) (cs c156))) (appendSafe (cs c160) (appendSafe (cs c164) (cs c168)))) (appendSafe (appendSafe (cs c172) (appendSafe (cs c176) (cs c180))) (appendSafe (appendSafe (cs c184) (cs c188)) (appendSafe (cs c192) (cs c196)))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 4 0x2014028050220140880500a0340580100a004028050220140880500a0340280100a0040280d0320140c80103a0140c80101a0040280108203c0080d02e034068010023ac2682f0e60b80e82f1ee0d43782f07e0bc11555022044088110320dc0e8110360440881104e0440e85502203c0881d0320740880f0ca05c1081901e0644093b0724e41c9e50c23341c87a0021a1ce80f01e03c078310360b41c80f2d205c0782508603c2a80f01e0c40782d07203c4d82501e0941c80f0960b41882d07203c4d8250f20bc1283901e12c168390621841c87b02e0c40b8610963440784b04a29c1886102e18416852b2c06c0982e0320d00b82802804c2101111403c1100d08a0bc1783505e0a4178290a60bc258290720bc2582906a0a4178290a60b80500800e0a41c0040060bc118290680041a85f06a17c1a86106a17c1485305217c1483905217acb = true := by decide +kernel
theorem c4 : R 4 4 0x200c0880302200c0880302200c0c80306e0001180302200c0181100600c01803006044088090060440180300600c0180301200c0180300600c0480f00a00c0181101200c0480301e3ac078f501e4e4078f70363340796802a08acb809012024048090120240480102203c048090120240480900e0240280f012044048090120240301f002014078090220240481b00a0240280f0120640d02100e0240280f0120640b8f522e3a40b8f702e3340b8d401e08c18842b2e00c0880302200c088110aa00c088030220647d80302200c0e80302200c0880300600c088030060dc018030220040880f00600c0180300600c0480500600c0180301203c028030060440480b012004078eb01e6ec078e901e3dc0d8cd01e35006844c3603c0781b05a0b40701f01e0940786503603c1680f07a03c1280f0ca0b40d86504206c1281b0ca0941e82505a194758f50f23a4608cd0f23500200312e109ef = true := by decide +kernel
theorem c8 : R 8 4 0x40380700e01c0a80d0160a40383f0160c40380f01605c0380f0140ac0381300e01c0a8070160a40382f0160b40380f0160940380f0160a40382f0160540582900e0bc0582d00e0bc140290160943f87900e0bc0582900e0bc0582902a0d41487b02a0c40a83102a05c0a83102a0d43102700e0bc0582d0520e4058310521840582505229c058310521840582902e1840582905a14c0582902e1840582904a0e4fc8030220440180300600c0180301200c0880300600c018030060240180302200c0880303a00c1b80303a00c0880901e0140b80300600c0180901e014018030220240180900603c7a80f1d203c2180f1ee0c46680f1a806c115810060440181100606401837006074018110000940181100600c0181102200c018030060240181100600c0180300600c0480300600c0180301203c028030060440480301200c078eb01e3ac078e901e10c0d8cd01e3500c822b0200c8a80302200c0880306e00c0e80306e0240d80302200c0180300600c1b81900600c0480306e00c0180300600c0180900600c018030060241680b00600c1b8090060dc048030365140d93b22e3a40d8f70365140d8d402e08acb = true := by decide +kernel
theorem c12 : R 12 4 0x100e1340383700e0dc0393d02a18c069190160640384d0160c42c84300e03c2684d01605c2684d00e03c2c85900e01c0a80701601c0582d00e03c0582500e03c0505b00e0bc0581501601c0582d00c1602b0550160902905100e1140582900c13c0581409a054188150620540b8150620541a81409602c1680b06202c1280b06202c1480a092028238251d6028228310860282182508a028208170466dc0387300e0f4038070ac0fc0580701645c0380f01608c0380f0160a40303d00e18c038290ae18c038290161fc038290160b43f89700e03c148390160943f87900e03c1483901615c058070160b40382f0500ec058250fe1e40382f0160a40382f01615c148570ba15c2e8570ce15c2e80b0521581c80b05a02c2e80b04a02c2e80b05202c1480b0520941c80b0520b42980b0520941c80b0520941c9b700e01c0382900e21c0a80d01601c0583100e03c0581700e03c0503700e04c0382900e0a40a80701601c0582d00e03c0582500e03c0582900e0bc0587f02a0d40587f00e0a40582d0fe25c0382f0500d4058250fe1e40382f05212405815052054188150620540b8150620541a80705e02c1680b06202c1280b06202c1480b05202c1482803a02c1482d0a602c1482806602c1482507257c0a81502a0340a83501a1bc0a80d02a0c40681b02a05c0681b0280c40682102a15c0a83501a18c2b8570ae1742b85d0ae19c2b85d0280bc0682f02a18c0a83502a0540a83102a0d41a02d02a05c1a8c102a0d40a82902a0d40a86302a0d40a83106a1840a83106a1840a81706a3040a83106a1840a83102a0c40a81702a0c40a82902a0d40a83502e1840a83506217c0a83502e1840a83502e184d0 = true := by decide +kernel
theorem c16 : R 16 4 0x201c0380d01602c0380a0d201c0780a0ce01c0780b00e0f40680701601c0583d00e03c0583d00e03c0580707a02c0683d01a0840681b01a0840681b0160341e80b05a02c1e80b04a02c1e80b0160f4038130241902984d0fe1cc1a86f0fe0fc3f848c3603c0781b05a0b40706301e0940786503603c1680f07a03c1280f0ca0b40d86504206c1281b0ca0941e82505a19409061124144268790e63042787907c014218970b50840280500a0440281100a0140680b0020140080500a0440281100a014068050020140080501a06402819002074028190020940780101a0040280104a0140b80101a05c0680d0020042284d05e1cc1782305e1241a86f05e0fc17842b5a004008010020340580700201c0c80102201c0d8010220040081500201c0980100e0740081100e03c0081100e0340380100e0740081702417c0380f07a1940081701a0840681901a0840681900e0740381900e03c0381809a2fc148730521f41a05d0521eb23 = true := by decide +kernel
theorem c20 : R 20 4 0x200c0880302200c088110aa00c088030220647d80302200c0e8030220040881b006044018030060440180306e00c018110020440181100600c0180300600c0480500600c018030120103d8030060440480b0120040784501e1640787301e1240d86f01e0f806842ce6014028050220140880502e0104180d0160040280100a014088050220140b80502e0340280100a0040280d0320340c80103a0140c80104a03c0081301a0840081300a05c0082502624c028170020340b80d01a0040005909a0bc3982f0860b81a8350de0bc1f82f045a24008010020040680b00e004030810001fc0307d0001ec0080101a0040380100e04c0081700e04c0081701a0340380100e04c1e86500e0340980d0420341080d0420341080702601c0980702601c0905709a0a4398290920d43782907d7083c82a0ec1d4100730241c03706d02e05c1081702605c098170420840981702624c3281304017c108210260482a84c0761c8358d805a1b81483e012079e4 = true := by decide +kernel
theorem c24 : R 24 4 0x80302200c0880302200c0880303200c1b80303a00c0880102206c0180300600c0180300600c008110060440180300600c018030120140180300600c0480f00a00c0181101202c0480101e22c0784d01e1cc078490366f40796802208ae18090160c40080100e03c0380900e0240380100e0040306f00e0283380100e004038090120140480701a0184380701201c0480700e00400811016134058730161240a86f0160fc0504491e02404809012024048090120140b8010220240480901202404807012014078090220240480901201c0007d00a03c048110120240d8050120140780903206842807012014078090320040881102e1341182302e16c0b84f02e0f80784306208af7801002004008130020040682100201c0080100e06400801016004008030020440080701e00c0280900a00c028000da0240380f00a0040180b01202c018010120040304700e1640387300e1240686f00e0fa89 = true := by decide +kernel
theorem c28 : R 28 4 0x10020040080101a02c0080704200c00811002018458030020440080100200c038190060240180102200c0180900600c028000e20240380f00a0040180301200c0180301200c0308900e1340387300e1240686f00e0faaa80700e0340380100e0640280b02e0040380300e0040381300e0240380100c2040380100e04c0380a0c6004038030060340680501201c0180700e01c04801002044058590161cc0584902a1bc0583f0141028980304e00c0180303200c0181900600c0c8090620040880300600c0180300600c0e8030220642a80700600c0180300600c0e8030220642a8060d20040180303200c0c8030320240180303a00c0c8070060040881106210c8b8e90623dc188cd0623541384202608b398010020040080d01601c0080100e06c008070320040180102200c0280900a00c028000fe0240380f00a0040180b01202c018010120040304300e1340387300e1240686f00e0fa31 = true := by decide +kernel
theorem c32 : R 32 4 0x80f01e03c078310360b41c80f07e05c0782504603c2a80f01e0c40782d07203c4d82501e0941c80f0960b41882d07203c4d82505c25c1283901e12c168390621841c87b02e0c40b8610961140784b04a29c1886102e18416852b2e0040080300e09c01809006004088030060240180100201c0580700200c0381d00a0004a80900e03c0280102e00c028000f20240380f00a0040180301200c0180301200c0384d00e1cc0309300e1240a86f00e0fa9f80100203405807002004038130060040880100c244018010220040080300e06401809006004088030060240180300a0004180900e03c0280100600c0480300600c0480300c23c0393d00e1cc0388701a1bc0383ea7e2b40080101601c0580300e0640180b06e0240681b0060040880b01a00c068190060240180b06e00c0180900600c0580a0e60240582d01602c0180b06e00c048030160dc0180301200c0608d01a4601f87301a1240686f01a0facb = true := by decide +kernel
theorem c36 : R 36 4 0x20140281100a0140280500204c0280508e0440280500a01400805002104028010820142380500a0040009d0020140084100a11c00805002074028010560140d80100a0041580501e1d45a87516e1d45e8131560fc6a825046090565ad00a0140284700a11c028170082ac0680b0020140080500a11c0284700a05c0281701a014008050020140681b01a06c0082b00a11c0081301a084008250260040980502e0340680d04e014008011c62d4178b705e0fc1792306a2ac1783f05e08b020a9054298528201442804f09d05605c0b82102e04c0b81302e0841081302e0841082013605c0981319631c288b90a2144768ed07e0f84b81e70e044088110221dc0881d0221dc128110220740881d0221dc0881d04c26c0e81101e0ac188110ee0ac718b50722dc1c8bd07e35425845180261c3 = true := by decide +kernel
theorem c40 : R 40 4 0x101211c0484701206c0482d00204c0484700a104048470120240484708e02404805056024028090120240480900a0240280901202402804156014048050120140880900a024209230822d4208b708248c158ab07e35407822b020248a80908e0242380905a0141580905a0141580908e024048090120241681b00a0ac0480501202404809012014048050120240480501428c0280900a0940480504a0240280905638c158e307e2dc158bd0562ac1f8d503608acb80502e014028050560140282b00211c158010260140280500a014038050021040284705647c0080500a014038001420042080508e0ac8f80100a004028010560140d8010ee014008070020ac0280f02638c1f8b70262f4098ab07e354090af02e08b0d80908e0242380908e024238090360241680508202423809012024048090120042382b00a024048090120240280500a0240480900a0104f80501201405805022024008090820fc208b50822dc208bd0562ac1f96901e08ab5 = true := by decide +kernel
theorem c44 : R 44 4 0x20cc198330660cc1982b0660ac168330660cc198110660ac19833066044130bb08e06c088270361549982b0361142689b0e626c2d84b07c09c6886109cf240282500a0440281100a0940281100a05c028250223140284104a2d40082f00a094008250ee2d40280f0223240280500a0140282500a104008050020940280f0020940280f00a0140282500a104008061720041280501e0041280501e0141280502e0905b80100a0040b80f08a0140780102e014188010ea0140b80104a1d45380505a0905680102e0141680104a0141880104a0942280104a0941c9b70220440881102212c080b50260440e84f02239c0982b0220440884b02212c0e81103a12c0889d0260440884b02212c0e8621660742581113a03c0b81d0a618c6080f07205c1c8c013218c6081113a04c0b8130963043481d09565c0484708e024048090120140b80900a024048090120240280900a0240484701211c0480f0120b4028410082c40284101211c0480900a0105480501201404805022024028090822d4208b70820fc208bd02e2ac1f8d501e08ac0 = true := by decide +kernel
theorem c48 : R 48 4 0x80908e0242380908e02423809036024168010420242380508e1040480908e024048090120141580900a11c048470120240480900a0240280901202402804186014048050120140880900a0242083f0822d4208b70822f4150b507e5a407822bde02404833012024048090120cc0484700a05c048090120240480901e0240280900a03c048110120240480900a0006080501e0240880901203c0280900a06c0481900a0240481108e0140d80903a0945a8250460942d81709e0941f02b0860b4116050020040080101a02c0381300030c0380100c3040082b0020040680100e04c0081700e0040381300205c0680d00e04c0081700e04c0081700e04c068210242f40680d01a084130bb00205c0381300e04c0381300e0485c8c70522e4140bf0682cc14028c6211c2384708e06c1682b08e1042384708e0c42384108e1048f84701e06c2081617a104238210360ac998550560385b8b514e4c4538bd1821ec3d87b0721a1ef = true := by decide +kernel
theorem c52 : R 52 4 0x40280500a014028050020140082b00a0042380505a0140280500a00402805066044028050020306380100a004238050360040280100a06c0084700a06c0082b00a004238041b204c5882f04604c848131561bca281704605c1159700600c018330060cc0182700435c0180300600c0680b0060cc0183300609c0182700600c0180301a00c0183300609c0682b01a06c0182700609c0183704e0241880d04200c0180901a05c0680d09e2c42e9030ba1bc2e9e70c62ac3186f06a08b020d50303486882619c330650c90d609c1382704e09c130c704e09c1382104209c138310403141082103e2ec0f81f26a220598ed0de1bc0f81e70e044088110220641b81d02206c0881102209c0881d02203c0881d0320740880f02c3140d81901e0642790507213c1c8890c21141c0990de331c3 = true := by decide +kernel
theorem c56 : R 56 4 0x200c1980306600c1980306600c108030660141580905a00c0183300600c0183306600c1580300a0240180300600c0180300a00c018030060086780901200c018090120440280908e4142390508e13c238890202d4378cd03608acb80302e00c0180305600c0182b0060cc158010260140180300600c018030060440183305639c0080300600c0180219a00c088030660ac7380900a00c0180302200c0d80900a06c008050020ac0281b0267a42784f026224098ab0de3340984f02e08b0d80306600c1980306600c1980306600c198050560241680300600c0180300600c1982b00a0240180300600c0180300a00c018030060086580901200c018090120440580908e1bc238b108e13c238890222ac379bd03608ab580500a0140280500a0040980500a0b40880500a0140280100a0041580500211c0283300a0140080c1920040281b00211c0283300201400805036004238050360040281b0020ac020db0262c42784f026224098ab0de3340b82302e13ae1 = true := by decide +kernel
theorem c60 : R 60 4 0x4048090120240481b012024048050120140780906e0240480906602419809012014048090120240480501837c0280f012064048090360140b8090120441980501201407809032014078081ca05c2686704605c2481704605c1f02f0860c4225ef01a0340680b01a084050e301a02c0680b0183840586b02a0540682101609c0a81502a054060df01605c0682101a0840680d01a0840682101a09c0682101a0840682101a0340681301a0840682101a0840f83b03e07c1a90906a3b41a02cbb200c1983300600c0180300605c0180501200c0180300600c0180500600c1980306600c1980306600c088021ba0242380905a00c018030043540480900600c048090220140484720a11c2784709e11c448111561bc66831045604018330060cc018330060cc018270060cc0282b0120b4018030060cc1980300600c1580300a0240180300600c0180300a00c018030060086b80901200c018090120440280908e13c2384f08e13c2384f0222ac378cd03608ac0 = true := by decide +kernel
theorem c64 : R 64 4 0x20740e81906e0dc0e83725e0707581d0320741b81d06e39c0e83d03a0dc0c90103639c0e8210320b43283705a0f46b8cf12e2343088912e2f44b003092109ef80f01e03c1c80f24a0c40d82d01e05c0782504603c2a80f07203c1c83101e0b40782501e0941c80f0960b44b8310c20b44b80f0720943c82e1d20b41883902e0c40b86101e12c1283104a0e41685305208c16852a7e0246e8090660241980905a0241980905a0141380905a0141682b012024048090120240282b0120141680905a02404809012014048050120240480501438c0280900a0240280906e0141680905608c158b104608c159090562ac3794503608af780901202404809066024168090120140b8090120240481b01202404805012014078090220240481b0120240280c1c2014078090220240481b00a0240d80906e0b40280900a03c0481900a06c040e702e2c41182302e16c0b84f02e3f0188430621130d = true := by decide +kernel
theorem c68 : R 68 4 0x101203c0480f01206c0482d0120b40480f00a0940480f012024048090120240380f05601404809012024048050020140480901203c0280b00a0240280700a0240380903a0946b8251ae0944682b1120945e84909203c1156b00a0140280500a0140081300a0140781100a01402805002014008050020940280f00a0141280100a0040280104a0140d80100a0040280104a0141680b00a0b40082500a0b43b96b0ee234098890ee2f4248f704a08c1285ab0203c0781b05a0b40782b01e0940783101e0b43280f04a03c1280f04206c1580f04a06c1282d07a0b48097b19e1e4468c11121e45e87d3ca0e43439d00e01c0680b01601c0580701601c0582500e03c0680701601c0580701601c0582500e03c0580d07a0340680d00e02c1280d03602c0580b01602c1280b03602c1683714a33c3f88d06a2243f8bd0fe3dc14823052122aa = true := by decide +kernel
theorem c72 : R 72 4 0x40480f01e024048090120140b80900a024048090120240280900a0240482d0120b40482d01203c028250003b40282501203c0480901e014048050120140480501201c0481d04a35c1288d04a16c0b88904a2f4248f701e08ac08091ba0240780905a0241680505602416805056024078090120241681b0120240282b0120140480901202404805012014048090120b402825012014048050120140480b0120dc1590905635c89913056424158bd0923dc0d822b2e0240780901e0240d80905a01c1080901e0141280901e0240480f0120240480f01e0141580900a024048090120240280900a0240480901e014048050120140480501201c0481d04a2f4128d704a2341588904a2f4248f701e08acb80502e014028050560140282b00e03c158010260140280500a014058050020940280f0561940080500a0141580100a004158050360040280b00a004128050360040280b0143ac0082500a06c1690102633c8988d026224098bd0923dc0985b02e08b0d = true := by decide +kernel
theorem c76 : R 76 4 0x8090120241980901e024048090120140b809012024048090120240280900a03c048110120240480900a0007880902203c0480901e0140480501e0240c8050120140780903a0140780903a094b58250460942d81709e0941f03708603c115d90020040080f00203c0680b00e0040380100c3c40082b00203c0080f01a0040380100e0040381300205c0681b01a06c0382d00206c0381307a01c0681301a0340682100205c0380700e04c0381300e04c038130ea248778590525f41484906a79c149230500d417822d12004008010020340580700201c0080701e004088010020340080700201c0080701e0040880701a01c0080703a0040980102e0483080701a04c0680d00e03c0681900e01c0380f00e0642285905208c1484906a08c1483f05007417822b86014128050220141281118a014128251ae0140880502e0140880504a0041780504a004128772d6014078111920141280504a0140280500a0040280104a0140780104a014078050560140b805056014128010ee0187780104a1dc3c80501e0942d80500a0940080500205c0280f00205c028310020140082500a0b40082500a0b40584500a0b40082500a0c40082504a1140082504a0e4af = true := by decide +kernel
theorem c80 : R 80 4 0x1022020987f83c1f83e87c83c1ee09c1382704e0f40982704c3d4138270603cc1382707a0f41e83d0762a4bf88d03e07c5c8b90e61cc0f81e70e0cc198330660cc1981106611c078330660cc1981104c3d42380f04e0cc128330220cc1282d0ca0941692d15212c4684b0d212c988732720e43439d00600c018330060cc0183300600c018030060240480306600c1980300600c018030043cc048090060cc0183300609c0183300600c1980302e00c0283308e00c0180501201404847106044898110460441181116e1ccf585d08965c0480f01203c0481b0120b40482d01203c0383d01203c0280f04a02404809012024048050560240280f01203c048090120240280900a0240480901e014048050120140480501201c0481d04a494128d704a5f41584f04a48c4384301e08aec = true := by decide +kernel
theorem c84 : R 84 4 0x100600c088030060440180302200c198110120108380300600c018030043ec018110060cc088e70120140180302200c0180302200c1980900600c0180302200c1980100a0040580908e0142382d1ce03c5481d11a0742781d16e1cc7481d04608c1161b0060cc018330060cc018330060cc0183300a0940183300600c0180300600c018330220240480300600c018030043e40480900600c19803006024018030060140480701211c3984712a0444681109e0445b8730e603c1156b0120cc048330120cc048330120b40483300a0f4048330120240480901202402107012014078470120240480900a0007b8050120440480901e01404805012014048050120740280903a0944a82512a0948982309e0945b87322e03c115c30060cc0183300609c0110500600c0180300600c048010060cc018330060cc0183300e0940080f00609c0182700609c01827006064138090620040980300609c0180301200c0180300e01c0380712a2a4318730c65f4319030c62dc3187305e08b02 = true := by decide +kernel
theorem c88 : R 88 4 0x100600c0180300604401837006064018030060240180300600c0c8110060440181100600c048030060740181900600c018030120308480303a00c0c80902600c0c8030060640483100602401831106174228312260c4118310460c41f0393d57bc018330060cc018330060cc018270060cc048470060cc0183306600c0180300600c088030120240180300600c0180220a024048030060cc0180301200c0180300a0240280908e254238950225f40884f0222dc398e901e08ac080306600c1980306600c1980302200c1980504a00c1980300600c1983300600c018110060240480300600c018030043fc0480900600c1980302200c0480300600c0280900a0242382308e2540891302208c088b70e63a411822b2e00c1980306600c1980306600c138030660141280306600c0180300600c198330060440180908e0240180300600c018021fa024048030060cc0180301200c0180300a0240280908e254238950222340884f0222dc3993901e08acb = true := by decide +kernel
theorem c92 : R 92 4 0x10120246e8030120cc0480901202402809012014078030120dc018090120240280900600c0480300602404805010434048030120140480301200c0480300a08c0284500a44c0282300a0f81f9169a200c0281100a01402805012014028090084440180500600c02805016014028030220240280f00e0140480501e0140480500a0240280900a0240280900a01c0280501e0240481d00220c0091300213c0083f01645c00822ad600c0881100604401811006064018370060740181101204c018110060440181100600c0180300600c0411100600c0181100600c018030220240181100600c01803012010858030060440480301200c0784501e1140782301e44c1184f01e0f81e916c36000878010ee0040081421a01c0080700201c09800216004098010260541380102601c1e80102601c1e8010260540a80700201c0980102e01c0a81302a054038130284240380700e04c0381300e04c038130761641495b03e07c148510500eaf7 = true := by decide +kernel
theorem c96 : R 96 4 0x202404809012024168090660241680900a0240280902202404809066024078090120140311b00a024048330120c40480905a01404805012014138090620140480501e0940282d0120ac9682b2f619c5882b16a0ac5a84d1ea0b4115ad00a0140280500a014008070020940280108e0141980500a0140280100c4640080501e0042380503a0908b80500a094008150020141880108e014198251920040580100a0b40084700a0cc0582d04e1dc5487719e0bc828771c6134dd82508a0942c61b01202404809012024028250120cc0580900a024048090120240281101203c0580622a014048090120c40281102e6a40480f00a0240280900a04404831016024028090160b41388315219c5286716219c5a86709a1347a83104565c0180300600c018030060440180908e0240880306600c1980306600c1980306600c198030220088980902203c0180300600c0180221e024048030060cc0180300a00c0180300a0240280908e114088450222340884f0222dc398e901e08aec = true := by decide +kernel
theorem c100 : R 100 4 0x20740e82703a0dc0e83703849c0e82704e0dc0e1242460dc1311f04e09c1811d06e0dc1611a2304542c8a91a633c1d8bb18e31c2684d076079c380901e0241980901202404809012014048050120241980901e0241980901e0141b80901e024048090120140012100a03c2380901203c0280900a0240280900a0240280f0120944a8252d6094b58674860945a84d1d603c115810660cc1983306632419811066094198330660cc1981103847c2380f04e0cc0b8310220cc2382d04a0c4628a918a33c2593f18a2d45f93b0d21a1ce80901202416809066024188090120240280900a0240483301203c0480906202404805028474028090120cc0483100a09c0480f012024188050120c40280f08e014048050120141880908a254338d70ce2c4338b10ce2d4268eb062112e1 = true := by decide +kernel
theorem c104 : R 104 4 0x40480f0120240480f0120240d80901203c0381901203c0481101e024048090120240480500201407809022024048090120140012f00a03c0481101c4b40480901e0140680501e0240c80f0aa0140380501e0240e8250b20944a82509205c4782524411c7580f0899cc0180300600c0180300600c0481b0620241880102200c0180300600c0180901e00c0880700600c018030060240780302201c0012b00600c0c80903606c738030220240180901e00c0c8070060c4268230460c45283109e0c41f831044114215ef00a0141280500a01402825002014128050660440280500a0140080624e0040280108e0140780500a094008050020140084700a0c4008050020140084700a0b40082500a004238042521dc4a8771ae114828771c61347a82508a094225c30060cc018330060740181d00600c0180300600c038030060cc018330060cc0183300e0940080f0060dc018270060dc0181d0060741b80905a00090803006074018030120540180301201c0380706e2a41b84d06e164318b106e2d41b84d08a08b02 = true := by decide +kernel
theorem c108 : R 108 4 0x100600c0181102200c0880302200c01803006024188030060440181100600c0180300600c04803006064018110060740181101203c0181100600c018030120109b8030060440480301200c0784d01e2540782301e16c1884f01e910278eabb2024078090660241980901e024188090360241980901e0140b80901e024048090120240780900a0240280f012044048090120240280026a01407809022034048050360240c8050120140780903a01407809032094968252f605c3482416c1344060500600c018030060641b80306e00c1b8030060241880300600c0181d0060440181900600c0180900600c0e80302200c0181900600c0480c26600c0e8030320241080302200c0181901200c0c8090060c42284512a0c46b8310460c4278311c412c7561b00600c0880300600c0180303a0740181d0060440483100600c0180300600c0e80302200c0e80301200c018030060740181100600c0480026200c0c80303200c0181d01200c0480f0060640480305a1341692d05a5ec1884f05a08c160ac09210b02 = true := by decide +kernel
theorem c112 : R 112 4 0x2024078090660241980901e024198090360241980901e01407825012024048090120240280100a02404809012024028002820140480901203c0280d00a0240280700a0240280f00e03c1284d04a254128d702e2c4128b509a13407822b860241980906602404809012024048042aa024048110660240480f0120240480901e0140480f0120240480900a0009f80501e0240880901203c0280900a06c0481900a0240280f0120740280f01054c1284504a254129470461bc1283e0b634407822c360040180900203c0480101e0040181d002000a880301a00c0080700202404801002004028090120240480100a03c0280902201c068070020040380100e04c0280026e0040680d0020040080100e2540314f00c3bc0a84f00e38c03058b86000a680103a000a58002920341380a28e01c1b80028a018a18002820040080d00201c008070020189f80102e034068070020189e80027601c0613501a034068210184cc0380700e04c0313100c4bc0312b0760e89c8a503e0785c8ca0ac152f7 = true := by decide +kernel
theorem c116 : R 116 4 0x40480f0120cc0483301206c0483301203c0383701203c0280f08e024048090120240480501201404809012024048050005440280f01203c0480901e01404805012014048050120140780904a1141289504a35c0b84f04a2d49e8eb01e08aec8092ba024198090660240d8090660240d80506e0240d80503611c048090120240480900a024028090120240480900a030a38050120240481b00a0ac048050360240d805012014048050360240b84508a2540b8d702e2c40b8e32324ec0d822bde024078090660241980901e0241980903601c1380901e01407847012024048090120240280900a02408809012024048050005140280901202407805012014048050120140780901e0140780904a1341289504a35c0b90504a2d4268f501e08af780500a0140280500a02c0280102201419817192000aa80500a01402805016018a1801022014198171920040283100a0140b80100a00408805066004028310160140081100a0cc0080506202c13805062014188311062a4178cf05e7a4178e30b210c1784d02e08b39 = true := by decide +kernel
theorem c120 : R 120 4 0xb58770405a41e1662c8588b015f04204c1e81307a04c1e81307a080ad8210420841083d07a0f41e83d202404528cf2b62348488817e144248d82ba079e480500a0140280b00e0040280100a0140280d00a004158050020140580b0020140586b0160040013423e0487a8122b6080ac81217a0482f3710660cc198330660cc158330560b41983306639c198110660ac198330660441315908e06c088270361549982b0421a49f89b0d226c4484b0f4174668610d0f7c048090120240480900a024028110120440483301203c0483301206c0483301203c0281100055c04811066024048090120140014d00a0240480901e01404805012014048050120140780904a1141284504a35c3390504a2d4268f501e08aec = true := by decide +kernel
theorem c124 : R 124 4 0x20140280500a02c038050021ac0280500a0140280100a000bc80028a0007e8002ce02867800186000382950020040580100a0040080100a0041580101602c00801002018a18061f6018b280c19a01850806102018bb2ab00a0140280501601c0080500a014008050005d4001410003e40016301432c0009f0001f91e801002000b98002e20340580700201c008062de000b68010260040980d00201c0080700201c0980102e0341080d04201c1e80102601c0681301a0340682101a0840380700e04c0381300e04c0989227234c1497f06a4d4148510501aae1 = true := by decide +kernel
theorem c128 : R 128 4 0x100a0140280100a014008070020140080500a000a680021e000c08002d60306a8001520003c25300a0140280b00a0140280500a0ac0580b0020140080500a000a5800206000b98002fe0306980014e0003b2ab00a01405807002014028050020140017d000524001010005c4050d1000294000744222840280500e0040380100e02c0380b01601c038070145ec051462183fc0516901438c050a30141c93f = true := by decide +kernel
theorem c132 : R 132 4 0x4048310120240481b0120240d80901206c0280102206c0281b02e0240480901202404807012014078111ce02408809012024048070005dc0280f056194048110120240d8050120140d80903201c0480501e0240c80701e0640b84d04608c0b85b02e13c0b0ae08210c0b822d6a024048090120240480901201c0c8170120240880f012024048090120240280100a03c048110120240480900a000ba80501e0240880901203c0280d00a06c0481900a01c0280f01207403819032094268250e60946b8170de0941f04311603c1160500a01401805022014058070020140280100a00c0280100a000c28002a2000828003060286b800156000412ab0020040081300060c0680b00e0040380100e03c0081100204c0081301a0040380100e0040380f0020440383d01a0840383d00204c0381d07a0040980102e04c0380d0260340680d0360340c80700e01c0780703201c0e81c29e134148730521241a86f0520fc1484305e08b5a = true := by decide +kernel
theorem c136 : R 136 4 0x20240480f066024048090120240480502e0240280f08e0240480901202404805012014078110120240480900a000c080501e0240880901203c0280900a06c0481100a0240280f012074038130120741284504a1141285b02e13c1283e12610c07822c360240480901e0cc048090120240480502e0240481106602404809012024048050120140780902202404809012014001850120440780901203c0280900a06c0481900a0240280f0120740280f00c6241284504a2541292502e13c1292211e3ac07822c36024048090120240d8330120240480502e0240483706602404809012024048050120140d809022024048090120140617b00a03c048190120240d805056024048190360140480501e0240c80501e0240c81708a08c1181721205c118171c4234a281b0458c40480906602404809012024078330120140b80901204419809012024048090120140480501e02408809012024048050005e40280f0120440480901e014048050360240c8050120240e80f00a03c0318704a1341289504a2f40b90504a0f8448eb01e08b18 = true := by decide +kernel
theorem c140 : R 140 1 0x40180502200c0280500200c0180300a00c018030060140280500055c0018b00044c000ed014374000b100025160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))))) (appendSafe (appendSafe (appendSafe (cs c36) (cs c40)) (appendSafe (cs c44) (cs c48))) (appendSafe (appendSafe (cs c52) (cs c56)) (appendSafe (cs c60) (appendSafe (cs c64) (cs c68)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c72) (cs c76)) (appendSafe (cs c80) (cs c84))) (appendSafe (appendSafe (cs c88) (cs c92)) (appendSafe (cs c96) (appendSafe (cs c100) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c108) (cs c112)) (appendSafe (cs c116) (cs c120))) (appendSafe (appendSafe (cs c124) (cs c128)) (appendSafe (cs c132) (appendSafe (cs c136) (cs c140)))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 4 0x203c0780f01e0c40d82d0720383381701e0903280f0aa03c0783101e0b41c80f1360940782507203c2582d0620b41c80f1360941706304a0e40784b05a0e4188610701840b83102e1842505f01e12c128a70621840b86105a1482e8b51864c4618bd20c1680b002ce41648f89a0ae1802a0520a013c8f89b1361844d8a713629c4d8390c22982604b14e26c608611801244d8c107238c5a83f16e0fc5e8ab1560fc6a047044f202281305c10c1a0410500f81e03a0700d81a0320600bc1782f06a0bc1482f05214c1784b0520e41784b0520d41482f05214c1702c0540a41483804c094170230520d0108350be0d42f8350c20d42f8290a60a42f8290720a42f01f0980743901b0900643701707d9c80a85509404c2f0110a40380600b09612c2f84b0a612c1c84b0a617c2984b070020038530bc0143085f07217c758f522e3a4218f728a330018d4002089e4 = true := by decide +kernel
theorem c4 : R 4 4 0x203c0780f072038508310360b40781701e0904f80f0aa03c1c80f0720c40782d01e0940782507203c2582d12e0c43082d12e03c1c8250f20b84e82d0620e40b83102e1840784b04a0c41283905a14c1409b05a1484c84d1861cc8384f1860f80d842c3425c3286012a2584909011c2343286107225c1c8790721e41c8970c022c608611820e43c8610f22584489610e35c6791311a424448bd17a1247b085044f241883106206c1886103420c1881b02e06c0b0810363ec1885d0621840d89d0ba1743385d02c1fc0d84b062274188610620c40b8340fa05c1c8310be0c44e8310c205c608310c205c188170720c42f8170c20c42f82309a08c1190721241c550192898683d8e71381e44e0760e81c83893313a2744e89d0962703789d13a2742506c0d626c3084b0c226c30069182184278b109e13c278880b62ac378cd046089e4 = true := by decide +kernel
theorem c8 : R 8 4 0x80e1e203c6480f1920387783113a0687682d25e038758161d20387380f01e0c40782d01e094078241ca03c2582d0620b4078241c43841283901c37c168301ba05c188170c20c06d8250620941c82c1b20906b8301aa1144a0991ae08c2705d1c407c756311923244e8c925e324628c81a63249789d25e324620d019e7886692f13832c2589d1343246289d3c4318620c31062a4268cf09a2c45a8b509a3d4228227920386080f0ca03c0785c17e0b4070bd01e0941c80e17603c4e80f0721744e80f0720b44b80f0720943c80f0720b42e82d01e094170b904a0e40784b05a1741c8670ba0941c85c16e0942e8250720b4298250720b42984510630c8982309e30c1f01d22d8c44e0b51382cc4b0b015c2b43c0ab13a2744e89d0942a05389b0722744e0a50962744d0a30962743c8970f225c4a8a90e62341184f2622dc398e9046089e4 = true := by decide +kernel
theorem c12 : R 12 4 0x80302200c0880302200c0880303200c1b80303a00c0880300600c0180300600c0180102206c0180300600c018030120140180300600c048041f600c0181101202c0480101c434070e701c2b40708f0341cc070500700dab580500a014088050220140b8042160340580100a004028050220140880502e0140b80d00a0040280100a0340c80d0320040e8050320040980d0420040980502e004128130020340b80d01a004000e21a20b85482e2120b84e8340da0b82682e0598108382a20840c101010243f87e0fb02e05c1081702605c09817042084098170260807a82104204c090e019c2e0530f81ec1f0350620940a814387022044088110320dc0e8110360440881104e0440e85502203c0881d0320740880f02c3d41081901e0606e0cb0702941c08b0c03cc1c060040011ce = true := by decide +kernel
theorem c16 : R 16 4 0x401811006044018190060dc0181d00604400813006044018030060440880300600c0180903600c0180300600c0180301200c0180300600c0480421600c0181101200c0480301c454070ef01c2d4070a10341e40705608404ac080322a00c0880302200c1b80303a00c1b80903600c1b80300600c0180306e0640180301206c0180300600c018030060240180300600c018090144040180306e0241680301200c0d1130343b05f0b30342540d08303415020010b2e00c0880302200c0880302200c0c80306e0041080302200c0181100600c018030060440880903600c0180300600c0180301200c0180300600c048041fe00c0181101200c0480301c444070eb01c2c4070930341dc0706607c03acb809062024048090360240481b0120240d80102206c048090120240480900e0240280f0120440d8550120240480900e0007e80501e0240881b0aa0240481b00a0240281b0120640380900a03c0481902c3a05e0af02c2440b07502c1481e03b02c43b0d = true := by decide +kernel
theorem c20 : R 20 1 0x40181102200c0180300600c0180906200c0180300600c0180301200c018110060440181d0060dc0181d0060440480f0084640180300600c0480420e00c0181101200c0480301c3c4070c101c45c070970601ec07058088052c0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20))))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x1485509409c2f0250a40881001f09612c2f84b0a612c1c84b0a617c2984b0700700d8530bc0643085f0721780b0140240400700c01402003004004001e4 = true := by decide +kernel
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
theorem c0 : R 0 4 0x0 = true := by decide +kernel
theorem c4 : R 4 4 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c4))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 4 0x201c0302c00005c380160021c016 = true := by decide +kernel
theorem c4 : R 4 4 0x10e2020008090064a8428090e20082100002c0040380101201837 = true := by decide +kernel
theorem c8 : R 8 4 0x438808006024019701080080b00202c0080b = true := by decide +kernel
theorem c12 : R 12 4 0x201600000000 = true := by decide +kernel
theorem c16 : R 16 4 0x1c3802d0e2020028090063904200402c0100b = true := by decide +kernel
theorem c20 : R 20 4 0x21c00302c00c05c0380000e0140406f00200016 = true := by decide +kernel
theorem c24 : R 24 4 0x802c0200b86d0fa49c7f0000de0ec368811fc01837 = true := by decide +kernel
theorem c28 : R 28 4 0x501703e12555aa80041bc2681f0862e00406f0e002016 = true := by decide +kernel
theorem c32 : R 32 4 0x81f0868f49000e0de0ec689e13bc0303700c02e3c47081f07c02837 = true := by decide +kernel
theorem c36 : R 36 4 0xa02c0380b00e02e07c24a3b47c01037 = true := by decide +kernel
theorem c40 : R 40 2 0xe02c0300b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (appendSafe (cs c24) (cs c28))) (appendSafe (cs c32) (appendSafe (cs c36) (cs c40)))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 4 0x40280500a0240206f00a014028050081bc0280500a0102c805016014028050120104d = true := by decide +kernel
theorem c4 : R 4 4 0x40580700e01c0080900e0185880700a0140505900c05800 = true := by decide +kernel
theorem c8 : R 8 4 0x43802c008008000430061c4010430e202c0580b01601042 = true := by decide +kernel
theorem c12 : R 12 4 0x100a02c0280500a014048061620140280700a0140080500a024028061e60100380408601c0280500c01837 = true := by decide +kernel
theorem c16 : R 16 4 0x80b00e0280480600a01c0080900e0187980b00e02cb380600601c0280700c3740300a01201c0380b2cc00403801012018848050160140280500a0104d = true := by decide +kernel
theorem c20 : R 20 4 0xd006020018020dc03c0100d006020008090064a8638050160140280500a0104d00a00a01021 = true := by decide +kernel
theorem c24 : R 24 4 0x3c018710121c40180b0140240480b05a02c0180b06e02c0480b0164ac018030120091300d01202c0596700602c0580301604401803006008a580b00602c0180800e0240192a18c03c018030e20200280910200863 = true := by decide +kernel
theorem c28 : R 28 4 0x40380500a01c0506e022010160130080402100f00600c048030e2020058090064a879 = true := by decide +kernel
theorem c32 : R 32 4 0x202c0380700e0040480700c2c40580700e01c0280700c2680a012058054038070140440380101201863 = true := by decide +kernel
theorem c36 : R 36 4 0x1002004008010020040280416005c018030e20200a8090065c06301700600c388080260242180218c05c01809006020088090065c063 = true := by decide +kernel
theorem c40 : R 40 4 0x80b00e01c0380101201c030b100e014028070141bc0280500a0140206f00e01c0380700e004008010020406e = true := by decide +kernel
theorem c44 : R 44 4 0x360100c04300a0140280500a0140209a0020140280501201037 = true := by decide +kernel
theorem c48 : R 48 4 0x20140281100a014048041360140202c03a0180904300807016 = true := by decide +kernel
theorem c52 : R 52 4 0x20181001e086014028050120140308500a014028040b20140280100a01037 = true := by decide +kernel
theorem c56 : R 56 4 0x100c058110200580880f02c03e01816 = true := by decide +kernel
theorem c60 : R 60 4 0x20040080100e004008050082c40280405a0140280300a024028061340800b = true := by decide +kernel
theorem c64 : R 64 4 0x128430061c40401f01200c720c71a200c3880803a024018021623840187101006c048030042c4018080320082c = true := by decide +kernel
theorem c68 : R 68 4 0x15365c816809012024028090120204d02500600c388080460240180218c094018090060201080900639063 = true := by decide +kernel
theorem c72 : R 72 4 0x201014805016014008070020240580700c4201380b01602c0580b0020240580a1ba0240480900a024008090382c40280500e0140280700a01058 = true := by decide +kernel
theorem c76 : R 76 4 0x202c0387100e01cae8030042c4038060501081787004c10c0002c056004008072ba01c0002700a02084 = true := by decide +kernel
theorem c80 : R 80 4 0x20043683b0da204420281340c43683b0da2047f0261340bc3802c08602c0480605e1c40380605601c018030120208f = true := by decide +kernel
theorem c84 : R 84 4 0x330da1b43e9271fc0004d8090e00c4268690fa3cc4002e18c0c41d86d0da2044202c13601c0303100e0ec3686d00e2040388500c0a88f = true := by decide +kernel
theorem c88 : R 88 4 0x661b43687d24e2100509a06601c0386d0da02c3e80b24e02c4280a01047c0386d0da1f49388400c268190310761b43e86d1fc01058 = true := by decide +kernel
theorem c92 : R 92 4 0xe4040340840dc0080100201c0380006a014040dc06a02c0580b01602c008090160286e8030e00cc018090121a40487d0124fc048f201e200a5 = true := by decide +kernel
theorem c96 : R 96 4 0x20243803b09a63c248b70840e06303b23a07c0f8431080d84d03b03e0ec0f8431fc0d04d0390e00d821 = true := by decide +kernel
theorem c100 : R 100 4 0x200c0187007a00c0480931e0242d8091620254e0170845801e81f03e1251d90e0282681e03b1a607c2481f1700485803d03e07c2492746c0404d = true := by decide +kernel
theorem c104 : R 104 4 0x1141d83b1a207c1f042134104788f121a07c2801a134104788f11c207c1f03e1360140203f00a0140280100a014008050120108f = true := by decide +kernel
theorem c108 : R 108 4 0x2381f03e10c5d83e0942682404703e07c24a3d2a80785880500810c0280100a01400805012010790450760ec6faa153c0704d = true := by decide +kernel
theorem c112 : R 112 4 0x981281604907607c2481f47c0884d04707607c2181f2401304d04903e07c24aa55440804d = true := by decide +kernel
theorem c116 : R 116 4 0x500840b0208db21a1bc1f8e009c2682703e0581280b = true := by decide +kernel
theorem c120 : R 120 4 0x2904a05a00c0187009200c0480931e0242d8091620251c0250845840104731e124589210841485804554e37cf09df1a01404d = true := by decide +kernel
theorem c124 : R 124 1 0x5209a00821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (cs c28)))) (appendSafe (appendSafe (appendSafe (cs c32) (cs c36)) (appendSafe (cs c40) (cs c44))) (appendSafe (appendSafe (cs c48) (cs c52)) (appendSafe (cs c56) (cs c60))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c64) (cs c68)) (appendSafe (cs c72) (cs c76))) (appendSafe (appendSafe (cs c80) (cs c84)) (appendSafe (cs c88) (cs c92)))) (appendSafe (appendSafe (appendSafe (cs c96) (cs c100)) (appendSafe (cs c104) (cs c108))) (appendSafe (appendSafe (cs c112) (cs c116)) (appendSafe (cs c120) (cs c124))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 4 0x1002014048010020140080100a00403801016000008010020040080100073c0280500a014008010020140080500a014038010020140082b0ee0040280100a0ac0080500e01c038070020116080100a02c0280700e0240380700e0240380f00e01c0480700a0140480500e01c0080044e0040080700e01c0080700201c0087700e004038010ee01c008070021dc0580b01601c208070161dc0380100e01c3b8010560a997 = true := by decide +kernel
theorem c4 : R 4 4 0x20140280500a02c0380100a0040280500a02c0280100a0040280b0160040280108203c0080b05602c3580b0020016b80100202c00805002a3c0080100200c00801016004008010006340680300e0640280900a0040880100600c048030060140000101201c0780500200c0180900600c01809004aac0280500a014058070020140080500a014058050020140080501602c00805002104078010160ac0580b00200160 = true := by decide +kernel
theorem c8 : R 8 4 0x80100a004008010060040080100200400801006004000042ee0140280500a02c0380100a0140000500a0140280500a02c0380100a0140080500a0240223d00a0140280501601c0080500000c0280500a02c0280100a0040280b0160040280108203c0080b05602c05801000b5c0280500a014058070020140080500a014058050020140080501602c00805002104078010160ac0580b00200160 = true := by decide +kernel
theorem c12 : R 12 4 0x20140280500a02c038050000140280500a0240213500e02c0380500e01c0380900e03c0380b01201c0380900e01c03807082014008070020011e8070060240180102202401805000014048030020240180102200c04803006008fd8070060240180500000c048030020240180102200404803006008d1 = true := by decide +kernel
theorem c16 : R 16 4 0x8a100e01c0500700e0140580b00e02c0380700e0440080900c6340280500a014058070020140280100a0140280500a0140280900868c0280500a014058070020140080500a014068050020ac0280100a02c0580100a0042080f00202c1580b0d602c008005da0040080b00201c008050020ac0080500201c0580b0020040080100a000e7 = true := by decide +kernel
theorem c20 : R 20 4 0x580500a01c0380b0d601c008070160140580b01601c0380b0d601c0580701601c0380101201c0327e01202c058070161ac0380b00e02c0380d01a02c0380d01a0340680b0d602c0580b0161d41680b0161ac0580b0d602c0530300601c0c8050120140081100600c048030060140000701201c0780500200c0180900600c018090049fc0080d00e02c0380b00a0140580b00a02c0380901602c0500700202c0080b01602908 = true := by decide +kernel
theorem c24 : R 24 4 0x201c5000f00a014038070020ac0380701602c0380700e0040480700c6e40080401a0340680101a0340280b01a01c0480b0160040580b00a034061cf01600c0180300600c3880900802c0480300447c0180300600c018710120180480900600884 = true := by decide +kernel
theorem c28 : R 28 4 0x98d00e01c0380b00e02c0380700e01c0380700e01c0816101600c068190060240180b06e00c388090e200c0580a01e0240582d01602c0180b06e00c048030160dc018030120097680b0020040080301200c0680300600c0400d01200c0116100a014058050020140280500a0140480b0160040280100a000c6 = true := by decide +kernel
theorem c32 : R 32 4 0x260340480301a0640680d01200c0680c0220240180d00603404803006008f280b01602c0380b2ce01c0580701601c3580d01a0340380c0220340580d0161ac0580b01602c2080b016029558af00e01c0580b00e02c0380700e01c0380700c4d40280500a014058070020140080500a02c02805012010b0 = true := by decide +kernel
theorem c36 : R 36 4 0x40680b01201c0380701201c0380900e03c0380500e01c04809002004028063ca0140280500a02c0380100a0040280500a034028010560140080501602c008050021040780b0d602c0080055601c0580701201c0380700e0240380f00e02c0480700a01c0387700e004008010020411380d01602c058030160d80980901602cb380301602c0580301604401803006008fd = true := by decide +kernel
theorem c40 : R 40 4 0x1002034028010020040080500201c008050160040580003e004008003720140280500a0440280a03a0140080500a0140380500a00402805012018e78040360000c80d00a0140680d01a0340080b00e0240680d01a0041580b016010fd80500a0140201602a0040282b00201402805056034028010ee0140680d0020140084101e0300880d00200155 = true := by decide +kernel
theorem c44 : R 44 4 0x100a01405807002014028000560140280b00a0140280900c5dc0680b00e0281180b01806c0080402e02c0580500e0240580b2ce004058010147ec0302804e0140280700e0281280501601c0502300c0540380101201c031cf00a0140280501601c02800042014028050160140280500a0240280900e010f2 = true := by decide +kernel
theorem c48 : R 48 4 0x20040080b00201c028010020140082b0020040380b01602c008010020ac008050088440280500a014058070020140280100a02c0280500a0140480631a0140280501a0140280500a014008070020140080500a0240518d00a0140280b00a0040280500a0ac0280500202c058010120140d80100a028f2 = true := by decide +kernel
theorem c52 : R 52 4 0x4058010020040180b0040cc018030060200c809102008b002d0060240180802e024010130060140492a23c0c40080205e0081680300600c040150122040113500a0140180502201405807002014028000560140180501601402805012018f2 = true := by decide +kernel
theorem c56 : R 56 4 0x20340380301200c00811002024018050000840480300200c00811006024018030048440680300e0640280900a0040880100200c0180900600c0280003e0240380f00a02c0180b00600c01809004aac00801016004008030020440080701e00c008030060240180300a0000e80900e03c0280101602c0580b006004048005da0001980301200c0401b0120040192b0160208f = true := by decide +kernel
theorem c60 : R 60 4 0xe40180206200c018090060040187101201014809102008bb80b0180dc0180d03200c048030160d8188030e202438803016028138090160b40580b0162040180b00602c1b803006024013190160301a80d0060240180b06c0bc048030160281280900602c0180b00602c0880301200c018024d20281c03701602c0180b06e02c060350040b40180301200c0180b01408c0480b05a02c0180b06e02c0480b0164ac0180301200997 = true := by decide +kernel
theorem c64 : R 64 4 0x10020101f80d01a0140080d01a0140580d00e0240580d0160ac0080b0160140680c4200f40003b01a0340280d00a0340680101a01c0480d01a02c0080d01a000e780b01602c0380b0d601c0580701601c3580d01a02c0380d01a02c0680b0d602c0580b0161040580b0161ac0580b0d602c053190020340380301200c00811002024018050000ac0480701e00c00803002044048030060091e = true := by decide +kernel
theorem c68 : R 68 4 0x96004018030120082480300600c0403b01210c0114b01a02c0380a08202c0680500a0281e80b00a02c0380901602c0582b00202c0080b0160291e80714011c0280500e01c0504500a02c0380700e0040480700c6302180500a01c0380b05601c0380100e02c0280b00e0282080607601c0080900e01908 = true := by decide +kernel
theorem c72 : R 72 4 0x1340180209600c018030e20240204301210c0113409a02c0580300602c1b80901a06c0104900600c0480300602c0504101202c1680b00602c1b80b01202c0597100600c0480263202c0080100200c0580301a00c018030100fc048030045802480301200c0403d0120040184500602084 = true := by decide +kernel
theorem c76 : R 76 4 0x40280500a0140280500a0240080b0020140080500852c0280500a014058070020140080500a0140580500a0140480431a02c0180d03200c048030160dc018710121c40180b01411c0480b05a02c058030160dc0180900602c1b803006024012ed0160340180900602c1b80900602c0504501200c0580b0060240180b02200c048030060091e = true := by decide +kernel
theorem c80 : R 80 4 0x100e02c0380900e01c0380900e03c0380701602403805002004008010020d8f2801016004028010060040080900203c0080b0120240080700a0042080500600408801002004028044fe0040480101600402801146004028010820040080101601c00801002004008050088440280500a02c0280500a0140284100a02c0080100a0040280500a010dc = true := by decide +kernel
theorem c84 : R 84 4 0x100e02c0380900e01c0480701e01c0380b01201c0280700e004008a3002004081fb31a01c048020b201c0580701201c0380701201c078070160240380500e01c00801002004081e500e02c0380900e01c0380900e03c038070160240280700e00400801002040f2 = true := by decide +kernel
theorem c88 : R 88 4 0x100e02c0380100e01c0380700e01c0580900e014038070020040080102073c008010120040780b0020140080100600408801012004078090060040880b0120240080700a0042080101200c0081101200c0083700a011b880701601c0380100e01c0380700e00400801002070a580701601c0480700e01c0480701e01c0380b01201c0280700e00400801002040fd = true := by decide +kernel
theorem c92 : R 92 4 0x80900203c0480100201827801012024048090120240280100200400807002004008050088f40480700e02c0380100c13c0480701e01c0380700e00400801002040dc91101602c0580b01602c0580b01602c0580b01602c0581c2ee01c0580700e0240380f00e01c0380500e00400801002040bb = true := by decide +kernel
theorem c96 : R 96 4 0x45080500a01c008070160140580701601c0380101201c0317700a0140280501601c0280000a0140280500a01402805012010c680100a0040080100a0040380100a0040080b00001c008010006340280500a014088050161ac0280100a0140280700a01400805012010dc = true := by decide +kernel
theorem c100 : R 100 4 0x100a0140280501601c0080500201402805016014008050020140580b0020740280108203c0080b05602c058010820017680500a0140280500a0040380100a00402805012010a580500a01405805002014028050560140080b0160040280100a010d180500a02c0380100a014008a300a01402805012010a5 = true := by decide +kernel
theorem c104 : R 104 4 0x100a014018050220140580700201402801146014028050060140280b00e00402805002014028090089fc0280500a0440280b00e0040280114601402805016014008050020140580b0020140084101e0040582b01602c008005da0140280500a02c0380100a00402805022014058050020140082b00a02c0580100a0042080f00202c1580b016004002ed00a0140280501601c008050020140280501601400805002014058370160040280108203c0080b05602c3580b00200176 = true := by decide +kernel
theorem c108 : R 108 4 0x202c0480700e0240380700e0240380f00e014038090120040080500c6e400801016004038050020140082b0020040380101602c00801002014021cf00a0140280501601c0080500a0040280500a014048042c200404805002004028010020040280900200403801082004008010020040080100228913 = true := by decide +kernel
theorem c112 : R 112 4 0x131a024048080b201c0580700e01c0380900e03c0380500e01c008010020040280634602c0480700e0240380701201c0780700a01c038090120040080500c6e40580900e01c0480700e01c0480701e014038070120240080100a018dc = true := by decide +kernel
theorem c116 : R 116 4 0x40380900e02c0280700e0240380700e0240380f00e01c0280900a01c038070020010880b01201c0480701e01c0380701201c0380701201c0780700a01c03809012004008a244e02c0480701201c0380701201c0780700a01c038090120040080500a018e780b01201c0480700e01c0480701e01c0280700e02404801002288d1 = true := by decide +kernel
theorem c120 : R 120 4 0x100e02c2180100e0040380f00e01c0480701201c0380b01202c0480701201c0280700e004000064d202c0580b0160340505101602c0580700e01c0380700e03c0380701e028e780b00201c0380900e01c0380500e01c00801002004028062ee02404809012024048060a20040280901e0240480901201c0480501203c0480901e02c0480501203c0280700a0240780103e10197 = true := by decide +kernel
theorem c124 : R 124 4 0x202c0680900e0240582d0166340480b01602c0480b01202c0780b00a02c0580901202c058050149a40580900e0240380f00e01c0480700e01c0480701e01c0380500e01c048090020000280500c94c0080100e004008050020740080701e014008030060240180100a0041580100e03c0280100600c0480300600c048025da02c0480700e0240380700e0240380f00e014038070120240080100a018e7 = true := by decide +kernel
theorem c128 : R 128 4 0x80100e00c048030020440480300a0045180900e03c0180101200c0081101200c0180244e0040380301200c028011460240380f0060040480300204404803006008e780500a00c0281100a02c0380100a014008a300a00c0280500a024021b900e02c0380700e01c0380700e004008010020409a = true := by decide +kernel
theorem c132 : R 132 4 0x40280500a01405807002014028011460140280500a0140280900868c0280500a014058070020140080500a014068050020ac0280100a02c0580100a0042080f00202c1580b0d602c008005da0140280b00a0040280500a0ac0280501602c00805002014028010086e40280501601c028000a60140280501201084 = true := by decide +kernel
theorem c136 : R 136 4 0x20140280500a02c0380100a0040280501601402809008584028050160140080500a0140280b0160040280100a0140480431a01c5005700a01c0082b00e01c058a301601c038070020240380634601c0205501a0340380d01a0140580b0160040580b00a0340080901a030e7 = true := by decide +kernel
theorem c140 : R 140 4 0x202c0280700a0140580b00a02c0380900202c0080b016028bb80500a0140280500a014008070020140080500a014048042ee01c028a10041645080700e02c0580701601c0380700e01884 = true := by decide +kernel
theorem c144 : R 144 4 0x22bc5780500e018378010020140080100e0140080100200400801002004151610020040080100e0040280100202c000590020009a80500a014028050161ac0280100a0140082b00a0140280700a01400805012010fd = true := by decide +kernel
theorem c148 : R 148 4 0x40280500a0140605f0020ac028000ba014028050560340280100a0ac0087700a0340680100a0042080f0020341580d01a0040032f00a0140280501601c008050020140280501a014008050020140580b0020140084101e0040582b01602c00800582014028050160240280500a0141580500a0040380100a0040280500a024021e40b601016 = true := by decide +kernel
theorem c152 : R 152 4 0x45080500a01c0380b05601c008070160140580b00e02c3580700e01c0080900e0190880500a0140080500a0140280501601c0080500201402805012010d1063002004030600760184d80500a0140280b00e0140082b00a014008a300a0140280500a030308050020140080500a0140080501201155 = true := by decide +kernel
theorem c156 : R 156 4 0xca0140380700e4404280500a0140280b00e0040280100a0140280b00a0040280100a02c0580100a0042080f00202c1580b016004002c100a0140280501601c0080500201402805016014008050020140580b0020140084101e0040582b01602c0080058202c0580700228037 = true := by decide +kernel
theorem c160 : R 160 4 0x40280500a01405807002014028011460140280501a0140280500a004028090087ec5080500c10c0280500a0140280b00e0040280100a014028050560140280b00e0040280100a0140480447a0140282500a014058070020140080500a014068050020140080501602c00805002104078010160ac0580b0020016b = true := by decide +kernel
theorem c164 : R 164 4 0x4028050560140380500a0042080500a07402805012010b080700e1ac5080700e01c058070160740380b00e0040480700c634028050560140280700a0040280500a0440280500a0140480431a0040080f0020040080500a004058000ce0008f = true := by decide +kernel
theorem c168 : R 168 4 0x100a00c0280503a0140280505602c0280500200c0180500a0141580300600c0180500202c0580100a0140084100a0117680500a014028110020140280500e0140280100a0240216100a0140280501601c3580100a0040280500a02c0280100a0040280b0160040280108203c0080b0d602c05801000b5c0280500a0440280500e0140080501201084 = true := by decide +kernel
theorem c172 : R 172 4 0x80d01601c058070162840280b00a02c0380b01601c0480101602c0580101602c052110020140080100201400807002014008010020009a80500a0103480501601c008050020103380500a2840280100a0040280b00e0040280108203c0080a03e02c05801000bb40080100a0040080100a0040080500a004038010160000f8010020000280100200108 = true := by decide +kernel
theorem c176 : R 176 4 0x200400805002004028010560040280100a0040380100a0040580b00202c0006d002004008004a60140280546a01405807002014008040060140280b00a0040280100a02c0580100a00420805002028108010141ac008006060140280b00a0051a80500a0ac0280100a014021350020040080100e014008050020140082b00203400069002000c6 = true := by decide +kernel
theorem c180 : R 180 4 0x40280500a014058070020142380100a0140280b00a004158050020140580b0020140084101e0040582b01602c008005da0140280500a02c0380100a0040280500a02c028010560140080501602c00805002104078010160ac0580b0020016b80500a014028050560140280500a02c0280100a014008070020140080500a0240221100a0140280501601c0280500a0140280500a0109a = true := by decide +kernel
theorem c184 : R 184 4 0x101a02c0380b00201c0586b15e2bc0280b01602c0080701602c0580b0160280380b0020291e80700a0183a8060e41b84d91101602c0680b01602c0580b01601c0580a23c1c4038070141bc0580b00e01c0080900e0188f = true := by decide +kernel
theorem c188 : R 188 4 0x805016014028012ba0140280100a0107980a0f202c0606e0de0100b07300a01c88071142284020631420145080b00e0003b8af00a28400808086280fd = true := by decide +kernel
theorem c192 : R 192 4 0x100a0140280500a014058050020140280100e0040280100a014048043720140280b00e0040280500a0140280900a0108f80100200402801082004028010560040280100a0040380100e03c0280101602c0080b0001ec008010020015580500a014ae80501601c008050020145180500a02c0280100a0040280b016004028010820140080a056004058a300200181 = true := by decide +kernel
theorem c196 : R 196 4 0x40280500a014058070020140080500a014058050020140080501602c00805002104028010160ac0580b0020016080500a0140280500a0ac05805002014008050084d40280500a02c0280100a0140280500202c0580100a0040280431a0141280500a014058070020141580100a0140280b0560140082b00a0041580501602c00805002104078010160ac0580b00200197 = true := by decide +kernel
theorem c200 : R 200 4 0x20140380b00e01c5080500a01c0080701601403807002024038063460140280500a0140280500a0140280500201c0080500a014048043460140280500a02c0380100a0040280500a02c0280100a0040280b0160040280108203c0080b05602c05801000b040280500a0103c0750020141580100a0140282b01a014008050560043b80501a034008050021040780101a0ac0680d0020018c = true := by decide +kernel
theorem c204 : R 204 4 0x40280500a014058070020140080500a014058050020140080501602c00805002104078010160ac0580b0020016080115e0147780700c214008010023bc0080700a004038050020ac008010020140217700a0141580500a0140280500a01405807002014028013ba01400805002010f2 = true := by decide +kernel
theorem c208 : R 208 4 0x20140280500a014058070020140080500a0140282b00a014058070020140080500a014048044a60140282500a014058070020140080500a014068050020140082b00a02c0580100a0042080f00202c1580b016004002ec0fa0140380700c1bc0280500a014058070020140080500a014058050020140080501602c00805002104078010160ac0580b00200160 = true := by decide +kernel
theorem c212 : R 212 4 0x8010020183f805002014009d10020140080500201c0780101601c0580b0020040080044e0140282b00a0140380500a0040280503a014028090085845780100e2b82c80500a0140280b00e004028050020140280501a0140280500a01400805012010fd = true := by decide +kernel
theorem c216 : R 216 4 0x40080101600400807002004008070020040280426a0140280500a014028050160140080500a0040380100a00402805012010e78050060140580500a004028050020140280423e01c0380700e02c0080701a0183f80700e004008010020a8bb = true := by decide +kernel
theorem c220 : R 220 4 0x47780b016034058ef01602c0580b01602c0580b00e018b080100202c008072ae0140082b0020040380100a004028042ee0040080b00201c028010020040080700202c05801002004028043460141280500a014058070020141580100a0140280b0560140082b00a0041580501602c00805002104078010160ac0580b00200197 = true := by decide +kernel
theorem c224 : R 224 4 0x40680b01a01c008070161ac578af00a02c0080701602c0580b01602c0f80b00202c0380647a004008072ae014008050020ac008050020140080500202c0580101600509801002004008050089a4028010020040580100a0041580700a004038010020140217700202c0080100e55c0080100201c0080100a0109a = true := by decide +kernel
theorem c228 : R 228 4 0x100a0140280501601c0080500201402805016014008050020140580b0020140084101e0040582b0161ac05801000b5c028050060140880501601c028000a60140280500a0240217700a0141580500a0140280500a0140280501601c0080500a00402805002010f28010020040395700a004028010560040280100a0040380f00a0040580b00202c009650020040080100a01155 = true := by decide +kernel
theorem c232 : R 232 4 0x1142014019100b20140280500a02c0380100a0040280501601402809008584508050060140880700201c0380b1460140580700e01c0080900e018dc80500a0140280b00e0040280500228c0280500a01402805012010d1 = true := by decide +kernel
theorem c236 : R 236 4 0x10060140880500a014028030060140280300600c018050120040580100a0140084100a0111e80500a0ac0280500a01c0280500210402805022014028090086340280500a01405807002014028011460140280501601402805012010dc80500a0140280500a0141580500a0040380100a00402805012010d1 = true := by decide +kernel
theorem c240 : R 240 4 0x100a0140280500a0140280100e0040280100a014048042c201401805016014028012ba0140280100a0108f8050060140280500a014018050060040580100a0140084100a014021b90060140280500a01402805006044028050120040580100a014008a300a010f2 = true := by decide +kernel
theorem c244 : R 244 4 0x80500a0140280b00e0040280100a01402805012010a580500a0140180500a0140280300a0440280100e00402805002774028030060140480444e0140280500a02c0380100a0040280500a02c0280100a0041580501602c00805002104078010160ac0580b0020016b8050060140280500a0140280300202c0080500a0042080500a010d1 = true := by decide +kernel
theorem c248 : R 248 4 0x202c0680301200c0583701200c0580b1460240580f00602c0580301200c0581101200c018024a601c0180900600408809006014008a301200c008090060040880900600c011e500e00c048030020440480300a0002980900e03c0180101200c008110060240180300489c0080300202c0080100e55c0080100201c0080100a010b0 = true := by decide +kernel
theorem c252 : R 252 4 0x20040187100200c3880900600c0107d01200c3813501201c0480301204404805006004048030120240180900600c011a300601c0c80301200c0081100600c048030060140005901201c0780500200c0180900600c018090049fc028ef0120082c = true := by decide +kernel
theorem c256 : R 256 4 0x200042803006024018d100600c0406101200c011341060040080210200c708030060202f8090060089a80100e00c00801002024018050001740480300202401801022024018030047940180300600c048030060082d80900600884 = true := by decide +kernel
theorem c260 : R 260 4 0x201c0180900600408809006014008a301200c008090060040880900600c011e501200c018032220240109a10a00c0180b1320203180809600c0180300600c1114b00e00c048030020440480300a004518090060040480300204404803006008f2 = true := by decide +kernel
theorem c264 : R 264 4 0x201c0380100e55c0380900e0240381b006024048030020040818d00e00c0380701201c008060fe01c0380a0a2004038030060140480700601c048010020411e8090120240280901600c0480500200c0481100600c011610020040080703200c0180900600c028000ce0240380f00a0040180701202c018010120011e = true := by decide +kernel
theorem c268 : R 268 4 0x200c0381900a0240280102200c0180900600c028000da0240380f00a0040580301600c018030120093f80700a02401801022024018050001ac0480300200c04803006008d180300200c0180101200400801002018278010020140216100e01c008072ae01c0580900e0240381b01202401801002040c6 = true := by decide +kernel
theorem c272 : R 272 4 0x11600c01809004224018030060203a8090060089a08b086008438030061c40407301200c0110810e02c0180300600c388080e2024018e42120284484300421c01809006020378090063908f = true := by decide +kernel
theorem c276 : R 276 4 0x200c0381900a0240280102200c0180900601c018050001ec0480701e0140080b00602c018030060240129500201c028090060040880900601c028011460240380f0060040480300a010f2089006024018080f202401809006014048e423e00c0180b00600c048030060083b8090060088f = true := by decide +kernel
theorem c280 : R 280 4 0x20140280500200c028090082340480300a0cc028090060040480301200c028323f60040080b00201c02801010234008090020040480b0020040018d0120240480901202402801008234048090120240d80900e004048090360140480501201c00805056024038065820040080701200c008110020240180102201c028013ba0240380f006004048030020440480300a0113f = true := by decide +kernel
theorem c284 : R 284 4 0x80500a0140280b00e0040280100a0140280b00a0040280100a02c038010560140080b05602c058010560015580500a0140280b00e0140086b00a0140080500a02c0080500a0140480700e00c0221100600c0180300602c0180300600c0180300600c018010160240180b01473c008010160140080700200400805016004018010021ac00801002000dc = true := by decide +kernel
theorem c288 : R 288 4 0x40480900a0240180900823c04803012614048092c60140480300a00c0480915c7ec2881f0022104780510a0e85880d01601c0680100ea404780501602c0080b01602cb980b01602c0c80b01601c038010148f40008f00a5c82c = true := by decide +kernel
theorem c292 : R 292 4 0x40280500a02c0280100a014028410060140080b0020040280100a014018043ca0040080b01200400805012004238050002440280900211c0080b012004028003f60140280500a02c038001220140080500a014058050020140080501602c0080503602c3580b00202c158010020a96b8090120240480901200c1f8710e211079 = true := by decide +kernel
theorem c296 : R 296 4 0x20140280500a02c0380100a0040280500a02c0280100a0040280b016004158050020ac028010160ac0580b0020ac002ed00a014028010060140380900824c0480300a0cc0280900602401809006014191fb00200c0080b00201c0280101024c008050021040080700200c058070020004880100089c048090120240480900a004020930120240480901201c0081d0120240d8050120140480700e0140480700e1d160 = true := by decide +kernel
theorem c300 : R 300 4 0x40480101e02400807002024048090120240480100e0040080100068c068090160340080715e0140580900201c0480b01602c05801016004058070e87ec0080900e0040280100a024008050120040080b00200400801002100dc8af00a00021 = true := by decide +kernel
theorem c304 : R 304 4 0x80700a0140280b03e0ec0f84903e140061090020040580100e014008010020140080700202c018010020040080100873c048090120240480900e004028090120240481b0120140080501206c0480903602c0480501201c0381b00a0240d8070020a98c80701601c0480700e0140480701e01c0380b0120140380100200402801012040fd = true := by decide +kernel
theorem c308 : R 308 4 0x40009d0120040680100201c0180b01a0304b80d01a02c0680b0d602c01803006024042261360340480301a0340680901a03c0180d01a0304a80901a03c0180301a0340680d01200c048084d202c0580b00e02c0309901601c0580701a0340609700e0304a80d01a0340580b0d602c0580b0ea0b40586b0d602c052ed01601c0580700e01c0583b15e07c0584901607c05851014038c6 = true := by decide +kernel
theorem c312 : R 312 4 0x10002a85480100e018528070da01c1d86d0da01c4080710a0184c1a300829c0280b00a0140380b00e01c368bf01a1b40688101a1b406885018258f20a501602c0580b0161b45f80d0da0344080d0da0347f80c128634030a214201c0380701427c0580900c26c0380613201c01803012020dc = true := by decide +kernel
theorem c316 : R 316 4 0x10102b4380ab23a1a43487d0f6200510f30160240582c15a1c40380615201c01803016474348690161f40587b016204050a042201c040a70d28943487d0f62004e0dc15a0205286909a1a43e8f31002686e = true := by decide +kernel
theorem c320 : R 320 4 0x20105980517e1b43e86d0da2100d0dd00e0140280416429c3683b0da1f436884030478578bf0da1f43686d1fc058580b10082b85286d0761b43e86d1fc05079 = true := by decide +kernel
theorem c324 : R 324 4 0x8030042e40180300600857803012024348090d20243e80927e0247902d1007905b0b10082ac1d86d0da1f4368840503cc058070142d4050b100e01c030a90160ec3686d0161f40586d016214050263ca0185b0b500e01c030af00e01c0586d0da1b40587d01649c05885014088e7 = true := by decide +kernel
theorem c328 : R 328 4 0x40180300600c0180217200c0480300600c018030e02dc048090d2024348092820249f8090f40e44027f00600c018030042e4018090e200c01803006024050b500600c0482d016024018690d206c3e81b27e06c3d037100b5c0180306e00c0180300600c018030042cc018090121a4048690121f40493f0121e81988047a00c010b9006024018701602b40484d0121a40487d0121a4048f2062200e7 = true := by decide +kernel
theorem c332 : R 332 4 0x18602c0580b01602c0580b0761640681f01a10c0681f01a3fc060ba3703040380700e01c0480b05a02c0480617e01c030bd00e00c018090106e05f80d0120340680d01a00c0680d0182ec0680d0060340680301a00c048083ca02c0580b00e02c030bd01601c0580701a0340586b00e0305d80d01a0340580b0d602c0580b0ea0b40580b0d602c3580b01602997 = true := by decide +kernel
theorem c336 : R 336 4 0xcb0083206181f07607c2481f1fc0e87980818e1c06291d04613c2487b084300790c701030c27a270461247984217c370628010020040080700c30c0381f00e0ec0f81f00e10c0388500c2f0dc = true := by decide +kernel
theorem c340 : R 340 4 0x330650c544607c0f84903e210210dc19a01c0380619201c0380b03e07c0f80b09202c9380b21e028201a300e0140280501607c1d81f09207c2803e2103240285903e1240f81f46c0f063 = true := by decide +kernel
theorem c344 : R 344 4 0x200c0180219e024018030061c06680901208c0484f012504048b10123f0268423f600c010cf006024018030e03286380909a025498090b60241180916c12c211e50060086780300600c0180219200c0480909e024118090b6024588093a8124211fb01601c0580700e01c0583b15e07c0584901607c05851014118c6 = true := by decide +kernel
theorem c348 : R 348 4 0x10020042480100e004028013ae0040080100a02c038070020040580b0020040080108089c0080901e00c0380100a024088010060040280b00600c0080100e1dc0180101601c008010020040084052a2bc0280700e0003780100601c0480100a004038050060040480100e00420801002000d1 = true := by decide +kernel
theorem c352 : R 352 4 0x8010021dc0080100e0040080100202c03807002004038010020040080039e0340380b01a0040380b0d62bc0280b01601c0380b01602c0580b03e0040580b0161d11380100201c008050020ac008050020140080100202c00a2900200400801080794008010060040e80b0020040380f00a014008030020040280100602c0180100201c0080b0061ac02801002004008010021018c = true := by decide +kernel
theorem c356 : R 356 4 0x4008011de004038050020040280100201c008070020040080431a0140283b03e07c2481f0a01f06380b00e02c0380700e02c1d8af03e02c2480b03e02c2880a0ac6340380500a0140581f07607c2481f0a015084 = true := by decide +kernel
theorem c360 : R 360 4 0x4028041a60140280500a014028011e2004788011c23c49b80107e000681cf172004058050163fc0309b07607c0f84903e4382d09b15e004058051de02042 = true := by decide +kernel
theorem c364 : R 364 4 0xd900c32c6981f09207c288b80c4374028041ae0140280500a014028010b20040f80108607c0f80107e0006d1cf0083606b83b0760ec6f81f0a01806e0d500a010698f11e23c48681f0a017879 = true := by decide +kernel
theorem c368 : R 368 4 0x40280500a0140580700a0000280500a0140280500a0240217700a0140280501601c0080500201402805016014008050020140580b0020140084101e0040586b01602c008005822bc058040860140283b03e07c2481f0a019063 = true := by decide +kernel
theorem c372 : R 372 4 0x1c437c0f83b03e10c0f83e1cc318720e21ba07c1d81f09207caa0721b8374038d303e07c248bb0a01c0638061c03786e81f03e07c248bb0a01b879 = true := by decide +kernel
theorem c376 : R 376 4 0x7085903e1240f81f1941e0580df0b207c2181f03e0f8740b100e0ec0f81f09207c420761603907081f07607c2481f1941d063 = true := by decide +kernel
theorem c380 : R 380 4 0x40380b00e0240380700a0240380f00e01c0280900a0240080100a004048103ca0040080100e0240080100201c038070020040380101201c00809002024018023f600400807012014008110020040480300e02c0380100601c008050020040480301200c018024a60141280500a010740e70020141580100a0140282b01a014008050560043b80501a034008050021040780101a0ac0680d00200197 = true := by decide +kernel
theorem c384 : R 384 4 0xec1a636c6d90d0de0fc700ea18e004000eb0020040180100201c008010020240380f006014000d101201c0780300202401809006024042950120240480901202404805006024048090120140180101200c0480908e0240180501200c048090049fc888051de0282c = true := by decide +kernel
theorem c388 : R 388 4 0x8010003bc00803002024038030020040080900e00c028001b60240380f0060040480301200c048084fe00c010f100600c380d900602404845012a540485b012784049de10a340e70f01ae20c4a8df0de0fc680ee18e00c010ed00600c380d5006024048db01236c0490d0121bc0483e106380e7 = true := by decide +kernel
theorem c392 : R 392 4 0x4018021ea00c0180300600c010e10060240484f01208c0485b0122c404a98112109080f300437c278230922c41f8421ec374018021e83cc018030e03740180901208c0484f01216c048b1012480438423ca1c438a9704616c1183f16e26063 = true := by decide +kernel
theorem c396 : R 396 4 0x1ec3a40480900a0240109a1f2024010f61ce0240109b0060087a80301200c018701ca00c0480908a024118090b60241180947022c211fa1e60087184504616c119210843e06e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20)))) (appendSafe (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))) (appendSafe (cs c36) (appendSafe (cs c40) (cs c44))))) (appendSafe (appendSafe (appendSafe (cs c48) (appendSafe (cs c52) (cs c56))) (appendSafe (cs c60) (appendSafe (cs c64) (cs c68)))) (appendSafe (appendSafe (cs c72) (appendSafe (cs c76) (cs c80))) (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (cs c96)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c100) (appendSafe (cs c104) (cs c108))) (appendSafe (cs c112) (appendSafe (cs c116) (cs c120)))) (appendSafe (appendSafe (cs c124) (appendSafe (cs c128) (cs c132))) (appendSafe (cs c136) (appendSafe (cs c140) (cs c144))))) (appendSafe (appendSafe (appendSafe (cs c148) (appendSafe (cs c152) (cs c156))) (appendSafe (cs c160) (appendSafe (cs c164) (cs c168)))) (appendSafe (appendSafe (cs c172) (appendSafe (cs c176) (cs c180))) (appendSafe (appendSafe (cs c184) (cs c188)) (appendSafe (cs c192) (cs c196))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c200) (appendSafe (cs c204) (cs c208))) (appendSafe (cs c212) (appendSafe (cs c216) (cs c220)))) (appendSafe (appendSafe (cs c224) (appendSafe (cs c228) (cs c232))) (appendSafe (cs c236) (appendSafe (cs c240) (cs c244))))) (appendSafe (appendSafe (appendSafe (cs c248) (appendSafe (cs c252) (cs c256))) (appendSafe (cs c260) (appendSafe (cs c264) (cs c268)))) (appendSafe (appendSafe (cs c272) (appendSafe (cs c276) (cs c280))) (appendSafe (appendSafe (cs c284) (cs c288)) (appendSafe (cs c292) (cs c296)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c300) (appendSafe (cs c304) (cs c308))) (appendSafe (cs c312) (appendSafe (cs c316) (cs c320)))) (appendSafe (appendSafe (cs c324) (appendSafe (cs c328) (cs c332))) (appendSafe (cs c336) (appendSafe (cs c340) (cs c344))))) (appendSafe (appendSafe (appendSafe (cs c348) (appendSafe (cs c352) (cs c356))) (appendSafe (cs c360) (appendSafe (cs c364) (cs c368)))) (appendSafe (appendSafe (cs c372) (appendSafe (cs c376) (cs c380))) (appendSafe (appendSafe (cs c384) (cs c388)) (appendSafe (cs c392) (cs c396))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 4 0x10020040080100e01c0380100e0740081d00e03c0081d0020040380700e0040381300205c0900500e04c1e00100205c0380100e0040980703a0040880701e0040880b01602c1b80702602c1680b07a01c1b80102201c1680102165c0380701a02c0580701601c0581900e0740581b00e0740680701601c0580701609c0381d0160c40381d0160341e80b01a0f40681901a0640681b01a0640580b07a02c1b8070260480480b05a0f43280b07a02c1b80b03202c1680b03170c008010020040680b00c01c0086b00e004038010020040680100e04c0b00500205c0381300201c0080d01a01c0983d20201c0081700e04c1e80d0420341080701a04c0680d00e04c0948f00e01c0680b01400c0380f01601c0580708202c0383d01a01c0583d0240040380f0160f40380b00e1040580707a0341080d03602c0683d01a0340580d07a02c3a8250161d40583d01602c1e80702604a7e = true := by decide +kernel
theorem c4 : R 4 4 0x4008010020040680b00e004038190020440381b0020440080101a0040380100e0740081100e03c0081100e0340380100e0740081702403c0380f07a1940081700e0340980d0420340c80d0420340c80703a01c0c80701e01c0c59700e01c0680701201c0280100e7140280900e03c0380900e06c0080601a0140480701e01c0480701a0240280900e06c0380300a01c0480300e01c223b30020040080101a02c0380100c034008070260041d81342a0040080d00201c0080700201c0980102e04d3580d01a01c0980100e04c0081700e0340980d0420340381301a08409a1300e04c0381300e04c095130020140180b04e0040480100e0740380100e00c0180900601c008070020180380701400c0080701a0180580700600c0480300e01c0180703a0040081101201c0d80700e04c0380300e00a52 = true := by decide +kernel
theorem c8 : R 8 4 0x4008010020040680b00e0040080703200c008110020180d803002044008010020040680b00e004008071c200c0081100201c6e8030020440180301200c018050000540480701e01400803006024018030020240053f0020040080101a02c0380100e3840081100c064008110020040680100e0040381d0020440380f0020440380d00e0040381d00205c0901300e03c1e86500205c0380d0260341380d0320341880d03201c0e80702601c0780702565c008010020040680b00e004038190020440381b0020440080101a0040380100e0740081100e03c0081100e0340380100e074008170240440380f07a1940081700e0340980d0320340c80d0360340c80703a01c0980701e01c095970020040080101a02c0380100c05c008070260000a8120260040080d00201c0080700201c0980102e0480880d01a01c0980100e1d4128070260040b80701a04c0682101a01c0980d0420480780702604a7e = true := by decide +kernel
theorem c12 : R 12 4 0x201c0380d0160280e80701e02c0380b00e1040580707a0340380b07a01c0780b00e02c0384101601c1e80d0420340d80b01a0f40680d0160341e80b04a01c0980b0ea0f40580b07a01c0981297600c0080100604c008010060640180100e10c03803002004058010060040880100201c018050060140280708200c0580100a024028006b601c0380d01602c2180701e02c0380b00e1040580707a0340380b07a01c0780b00e02c0384101601c1e80d0420340d80b01a0f40680d0160341e80b0ea0940582500e04c058750160f40580b0793440580900a004038dd00a0240380900e06c0080602e0140480701201c0380900e03c0280900e06c0380300a01c0381b0120240480300a0140780700c069e4 = true := by decide +kernel
theorem c16 : R 16 4 0x40380701a01c0180100e22c0480b0620040380100e04c0180301200c0380100e0040302100e0280e80101a034038030060240180700e00c0381900e01c0980900e03c0080102201c018070052ec008010020040680b0020180d80300e064018090060040880300a0240280300a0000f80900e03c0280100600c0480300600c0480268a00c0080300200c0180100e04c01803022004038270060040480100e22c0180100200c0280300a0140384100602c00805012014003450020040080101a02c0302100007c0380100e0040080101a0040381300205c0380100e0040680d00e04c0081700e04c008070260f40682101a0840380d0260340680702604c0381300e04a52 = true := by decide +kernel
theorem c20 : R 20 4 0x4008010020040680b00e0040080704200c0081100201c0d8030020440080100201c0c80300200c0081100600c048030060140002501201c0780500200c0180900600c0080900118c008010020040680b00e004038130000940381f0020040080d00201c0980100e04c0081700e0040680d00e0040b8070ea0b40380d02601c0980d0420481180d0420340381300e04c038130252ec008010020040680b00e004038190020440381b0020440080101a0040380100e0740081100e03c0081100e0340380100e074008170240240380f07a1940081700e0340980d0320340c80d0360340c80703a01c0980701e01c095970020040080101a02c0380100e0640081100e06c008110020040a80100e04c0080703a0040880701e0040880701a01c0080703a0040b81204601c0783d0ca0040b80701a04c0682101a0640682101a0640381d00e0640380f00e062d6 = true := by decide +kernel
theorem c24 : R 24 4 0x8070160340580302a09c05809016034728010020340180301200c0080101a00c0680c0520240681b01a0340680c05601c0680301a064058010220240381b01a0341080d00600c068190120340d80300600c04802a7e2b40580b0180ac0580b00602c1b80b01a06c0180b01a00c0681900e0240380b1ca00c388090e202c0180b01409c0480b05a02c0580b0160dc01803012009ef8010020040080d01601c0080703200408807036004088010020340080700201c1380102201c1880102201c0683d00e0040381d00205c0900900e03c1e86500205c0380d07a0341080d0320341080d03201c0e80703201c078070316b40680d01a02c060290160ac0680a04e0340580d0160540a81502e02c0b80d04202c0a81502a054068210423ec0680d0420340680d0d606c0681301a0840680d0420341082101a0323c = true := by decide +kernel
theorem c28 : R 28 4 0x1980100202c0580d04202c0380b00601c0c8030160dc0480d03600c0081101a0340680b0160341080b01a02c0180d03200c058370120340d8030160dc0180301200c0180b0140bc0480b05a02c058030160dc0580901602c1b803006024015ee0620340680b01a0840580d0160340c80b06e0340d80b06e0340a80d0160540a81504e054138150620541380d01a0340680d0320341082005a0340d8212660341080d01a084068190423ec0682101a06c068210423ec0681901a0640681b01a0630280d01a0340580d04202c0680b01a02c068130140bc1002d02a0540680b02a0540a81501a0840a81701a0840680d01a0341082101a04c0682101a0341080d0420840682101a0340980d0412940680d01a0840580d0160340580d0160840683d0160b41093301a02c0a81502a054068150420341081501e0340682101a0840681901a0341080d01a0340682101a0940682101a0841080d0360640682501a08294 = true := by decide +kernel
theorem c32 : R 32 4 0x40080101a00401805002064048070620140080100600c04803002004018050000e40480701e0140680d00e004018070320140081701201c0780500204403803006024018030060240148f0162b01e80100202c0580702602c0580d03602c0180d03200c048030160dc018710121c40180b0140dc0480b05a02c058030160dc0180900602c1b8030060240140b00e0001d81500600c0480302a01c0a80302a0541380902a0c40a80101a00c0a81406a0240a83102a0340680701a00c0381d02a0341080901a06c0a8010220540181504e00c0480302a09c0180301200a7e80d01a0340580c0720281b80d04202c0680b01a02c0a8150280d40581701a02c0a81502a0540681701a0840682101a0340680d0d606c0681301a084068210420340682101a0840682101a0325d = true := by decide +kernel
theorem c36 : R 36 4 0x10020040080101a02c0380100601c0c8030020440480703600c0081101a00c038190060240180102200c0180900600c028000820240380f00a0040180b01202c0180301200a2680d01a0340580d01410c0680b01a0840504101a02c0a81501a0840581502a0340981502e0540a80d01a0840680d01a0841080d01a0840682101a0840681301a0840682101a0341082091e004008010020340580700201c0c80111601c0d80108a0040080d00201c0080704e004088070620040880d01a01c008070260040b81201201c0983d0ca0040b80701a04c0681901a0840681b01a0840381d00e0640380f00e062cb80d01a0340503f01a02c0680b01a0840580f01a02c1080d04202c0a81502a0540683d02a03c068150420340682101a06c1080d01a0840680d01a0940682101a0341080d042084068210423ea5d = true := by decide +kernel
theorem c40 : R 40 4 0x80700e0340580b00e02c4080701e0282780701e02c0383d02a01c0583d00e02c1e80701e02c1e80701e02c0383d01a0840681b01a0840681b0160341e80b05a02c1e80b04a02c1e80b0160f4038130241328980f01e06c1682d01c12c0782501e1941880f05a1940783d01e0940786504206c1281b0ca0941e82505a1940986d124bb40680d01a02c060490160340580d0160340780b06e0847d80d02a0540581408e0540a81501a06c0a81101a0340680d01a0341082008a0340780d0320341080d0320340681901a03c0681901a0640c4e721602c0580300602c1b80501a0ac0480301a0640180b01a0140480b2e200c0180501202c0580a08602c0580a07e02c0580301602c0480b0160d9ce = true := by decide +kernel
theorem c44 : R 44 4 0x4008010020003606b00e00409807102004088070d20040880100204c0a80100e074008110261540380f07a1940081100e0540380100e074008170241440380f07a1940081702a2040a82702811c0a82700e0740381300e03c03812b5a014028050220140880502e0103480d0160040280100a014088050220140b80502e0540280102e0140080501a064068190020740281900209407801026034108010260140b80104a04c4980502e0341080d0020029f8010020040080d01601c008060ce000328070da00536801002054008070260040381300205c0381300205c0680d00e0040381307a1940682101a0840682101a0840381300e04c0381300e04a5d0630541802f05c0b60482c0560aa05c0b05302e0482881702605c1082102605c098930ca0802282102604955 = true := by decide +kernel
theorem c48 : R 48 4 0x8010020040080d01601c0080100e06c0680100e064008030020440080300a0240280300a0003280900e03c0280b01602c058030020240037102a024058310020040380f00e01c0480701201c008070020182b80701413c008070020340480d01201c068060ea01c0480701201c03801002041ce801002004008130020040607300201c0080100e06400801016004008030020440080701e00401805012014018050001540480701e0140580b01602c01801012002058000e201837803006024018150020040a81500600c0a8270120541880300e0340181502814c048150620540a81510200c0a80302a09c0a8070260340180703a054068210120340d81500205c0180301200a89 = true := by decide +kernel
theorem c52 : R 52 4 0x20540680b0181e4068030060340c80902a0c40107100e000368030060240180d00e0040180d0181740480d0360340680301a0640680c09200c0380d0060340c80d00205c0480701e0340692b00600c04802a260283f07d0020040580b00e04c0180b06e02c0607b0060040880b0181e40180d03200c048030160d835803006024018030160282d8090160b40580b0162040180b00602c1b803006024014a50020040080101a02c0080704200c008110020183b8030020440080d0020040180703200c0480300204400803006024018050060140005901201c0780501600c0580300600c00837012004238029a201c0380d00e0040381900a02c0b80100e01c0180700201c0980701201c008060ce01c0080702601c0504b0020340180d01a0340480700601c0380702601c048010020421b = true := by decide +kernel
theorem c56 : R 56 4 0x40680d01a02c0608d01422c068210142240680b01a02c0a81502821c0581701a084058170282140a81502a0341080d0420341080d0420340680d0d606c0682104020c0682101a0840980d0420341080d01944c0680d01a02c068210160340580d0160340780b06e0847d80d02a0340581502a0540a80d0360540880d01a0340680d01a0841008301a03c0681901a0341080d0420340c80d0360340c8210aa0340681901a03c0681901a0640c5970020040a80300e09c018090060040880100200c018090060040080701601c0080300e0740280142e0240380f00a0040b80300a0003180900e03c0280d00603401803006024014630020040680b00e0040080702600c00811002018408030020440080101a00c03819006024018010220040180301200c018050001a40480701e0140580301600c0180301200a26 = true := by decide +kernel
theorem c60 : R 60 4 0x4058ac1360040080b01601c098030160dc0580c13200c0081101600c068190060240180b06e00c0180900600c0580a1160240582d01602c0180b06e00c048030160dc0180301200a3c0970020040580b01a04c0580b00e02c0180703200c058370120340d8030020440580c12a00c068190060240180b06c23c0180301200c0180b0142240480b05a02c0580b08600c058030160dc0180301200a8980700024c0a8030060240181500201c0a8030060541380902a0c40180101a00c0a81410e0240a83102a0340a80d02601c0680300e0740a80d0420240681b02a0040b8150060541380301200c0a82700600c04802a7c2440308f02a00c018090060540081500200c0181504e0240a83100601c0a80302a0504280902a0c40a81502a10c018150060541380d00e0540180703a00c0a8270120541880300e09c0181501205273 = true := by decide +kernel
theorem c64 : R 64 4 0x80500a0140280413e0141580d0160040280100a0140280502e0140b80d00a0040280100a0140b8170aa0340680100a0041280f01a0840281700204c028170020340b80d01a004004790020040080101a02c0380100601c0c8030020440480703600c008110020340080300e06401809006004088030060240180300a0004e80900e03c0280100600c0480300600c048028f2004008010020340580700201c0980013a01c008010020340080700201c0980102e01c0080d01a01c008070260040b8070ea0b4068210260340680700e01c098070250840a80d0160304a80d00600c06819012054188030020040609100600c048030020040680301a0304680901a06c0680d01a0340980701a00c0681901a0040b80900e03c0680d08a0340180301a0640480d03600c0180301200ac0 = true := by decide +kernel
theorem c68 : R 68 4 0x40780f0360b41680e14e03c1280f0ca06c0782d01e0f40782501e1941681b0ca0840d82503619412813026864492d7002004000a500203c0680b00e004030a3002104038130020ec0998900204c0080f01a0040380100e04c0084100e04c0081702686c0682101a06c0382d00204c0380d0260341080d0d601c0980d04204cb28070ea01c0980702601c098134317bc20840142104358750ea1043a84112605c2086b0821d42087508224c108770ea05c3a86b1261d4358930ea1d4492d700200c0382700a02402801022004008030060240180100201c0680700200c0381d00a0040880900e06c0280102e0040280013e0040380f00a0040180301200c0180301200a26 = true := by decide +kernel
theorem c72 : R 72 4 0x40780f0360b41680e15e03c0d80f05a03c1e80f04a03c3282d0361941081b04a06c3282507a09416865026624492d700e01c0a0ad01601c058070160f40380f01601c1e81500e02c0383d00e03c1280b00e0f40581507a0540a80b07a0540d80b02a0f40580b0160940583d01602c1e80702604c038130261525280f01e06c1682d01c2ac0782501e1940d80f05a03c1e80f05a06c328210360940d86504a0f41282d0ca04d0d8925ae03c0781b05a0b4070a901e0940786503603c1680f07a03c1280f0ca0b40d86504206c1283d04a0b4328132ca2496b = true := by decide +kernel
theorem c76 : R 76 4 0x101203c0480f01206c0482d00e0840480f00a0940480f012024078090120240780f00c2e40480501203c048090120240380900a0240780901203c0580900a0240780500e0140480f00207c204bb00c2f40380d0142ec0580617201c070b30160185780d00e02c0380b00e02c1e80701c2dc3280b00c2ac0580c0960340680d0420340d80b0182a40580b016094058210160285380703c28c0383a16a0ea7e80901e024078090360241680905a0240780504a024078090120240480901201c070b300a02407809012024048070020140480f0120240780b0160140480f00a01c2080501203c0081f0812940480f01203c0481b0120b40482d01203c030b101203c0480f01203c0481b0120b40482d01203c030af01203c0280f04a0240480901201c0480501203c0480901e02c0480501203c0280700a0240780107610294 = true := by decide +kernel
theorem c80 : R 80 4 0x2004008010860040780d01601c008061b2004208070260006b8121aa0040980101e0340080700201c0980108201c0980102e0486980d0420340d80705a0040980701a04c0682101a1ac0381301a084090d100e1d40381300e04c0381302433af70cd0543286482018e048620c218205c0b82102e04c0b81302e0841081302e04c498650260802682104204c092c101203c078090120240480617a0240280901e0240480901201c0480501203c0482d0120b40482d01203c0383d0002fc0282501203c0480901e0340480501203c0280700a0240780103e102528091ba0240780905a0241680b07a0241680504a024168090120241681b012024050bb0120140482d0120240480815a0240280905a0240482d0140fc048050120b40280b00a0241680b03e1d25d = true := by decide +kernel
theorem c84 : R 84 4 0x100e01c0680b01601c0584300e03c050e300e03c0580707a0340380b00e02c1e80701e02c1e80701e02c0683d01a0840681b01a0840681b0160341e80b05a02c1e80b04a02c1e80b0160f40381302434a7e80700e0340580b00e02c2180701e0287080701e02c0383d01a01c058070160f40380f0160f40380f01601c1e80b01a0f40682101a06c0682101a06c0582d0160f4058250160f40580b07a01c098121a13f40380701a02c0580701610c0380f01437c0380f01601c1e80d00e02c0380b07a01c0780b07a01c0780b00e0f40580d07a0341080d0360341080d03602c0683d0160b4038130160940583d00e04c090ce9fa00400801002034058070020186e8001b601c0f8010760040080d00201c008070260040b8070260040b80d01a01c008070260f43280701a04c0682101a0840682101a0840381300e04c0381300e04a73 = true := by decide +kernel
theorem c88 : R 88 4 0x40480f01203c0480f0364cc0480f0120b40480f00e0385880901e0240480905a0240480f00e03c0480f00a02407809012024048070020140480f0120240780b0160140480f00a01c2080501203c0083b08144c0380701a02c0580700e02c2180900e03c0380a1da0240380f00e01c0680b01601c0380b0860240380f00e0287580900e03c0380b00e0240380900e01c058090160240380900e014038070020006b4e700e01c0680b01601c0584300e03c050e900e03c0680701601c0583d00e03c0583d00e03c0580707a02c0683d01a0840681b01a0840681b0160341e80b05a02c1e80b04a02c1e80b0160f4038130243527e80700e1ac0a0e701601c058070143940380f01601c1e81500e02c108070160840380f01601c1e80b02a0f40a81502a0840a81b0160541e80b01602c1280b07a02c0583d00e03c0780702604c058250160f289 = true := by decide +kernel
theorem c92 : R 92 4 0x201c0380d01602c038070143e40580700e02c4580701201c0780700e0040380100e01c0580b01602c0380900e014038070020006d3450160342180700e02c1280b01601c0580701601c0580b01a0340680d016034050f701602c0580b01602c0580b00e01c0780700c30c0580a6e201c0380d01602c0380a1ea01c0780b00c3ac0680701601c058070143940380f0160187180b01813c0680d0160f40681a1e43c40580c1c202c0580b04a0287780b01437c0380f01e01c0f0d9016094050eca2601c0380701a0840380b00e01c0584300e02c0380701201c078070160940380700201c0080700e02c0580b01601c0480700a01c03801000301c3 = true := by decide +kernel
theorem c96 : R 96 4 0x40380700e02c2180900e0240380f00e01c0480701201c0580b01601c0380b07a0040389900e0287280100e04c0580700e0340480d01201c0480700a01c038010003321090b00e02c0580b0160f40480b05a02c060ff01201c0780b01602c0680b01a3440480b01202c1680b0860207380901602c0580b086024058090160b4058090160140580b0160286347900e01c0680b00e02c1080900e03c0380a1fa0240380f01601c0380700e01c058e101201c0480701e01c0380900e024038070160240580900e0240380500e01c008001890dc0580d01601c0588b0160307a80701602c0380b00e02c1e80b00e02c0580d01a0340680d01a02c0580b01602c0580b01601c030dd00e01c0780700c3e9e4 = true := by decide +kernel
theorem c100 : R 100 4 0x4008010020040680b00e004038190020440381b0020440080101a0040380100e09c0081100e0c40081100e0340383d00201c0e80102e0486780701e0f43280102e01c0681301a0640681901a06c0681900e0740081900e03c03818b5a014028050220140880502e0108180d0160040280100a014088050220140b80502e0340280100a0040280d0320340c80103a0140c80104a03c0081301a0840081300a05c0082502624c028170020340b80d01a0040055501203c0480f01206c0482d0120b40480f00e0f40480f01202404809012024031010120140780901e0240480901201c0480501203c0480901e02c0480501203c0280700a024078010461025280700e01c0310101a01c0480700a004039c700e01c0380900e03c0380900e06c0580d01601c0580100c28c0280b04a0040381300e0340480501201c0d80500e01c04807036004008010020425d = true := by decide +kernel
theorem c104 : R 104 4 0x20040080100204c0080d01601c0080100e0640180102200403107006004088010020040080101a02c0380100201c218030020440080701e00c0081100600c04803006014000d701201c0780500200c0180900600c018090056040080100204c0080d01601c008070860040880620a004088010020340080700201c0e80102201c0780102201c0680700201c0e80102e0486a80701e0f43280102e01c0681301a0640681901a06c0681900e0740382700e03c03826b5a004008010020340580700201c0c80102201c0d8010220040980101a0040380100e04c0081100e04c0081100e0340380100e0740081702434c0380f07a1940081700e0340980d0320340c80d0360340c80703a01c0c80701e01c0c5ad0020040080101a02c0380100e0640081100e06c008110020040680100e0040381d0020440380f0020440383d01a01c0080703a0040b8121a201c0783d0ca0040b80701a04c0682101a0640682101a0640381d00e0640380f00e062d6 = true := by decide +kernel
theorem c108 : R 108 4 0x4008010020040680b00e0040381300043c038010020040680100e04c008070260040b8070020340680102e04c0387505a01c0681300e04c068210244340680d00e04c0380702601c0948f00a0140210b0084240280501a02c008050020140281700a05c0280501a014008050020140682101a0840081702624c0680d00205c0980102e04c0080d02e0340680100205a2680700e0340580b00e01c0583d01201c078070143b40480701e01c0584301201c0480701e01c0380701201c0480700e02c0480b01201c0480700a01c0380100040a0580700e02c0480500201c0780700e01c0480701201c0d80b01a02c0380b0020186c8050160940080701e01c0380900e03c0280900e06c0280700e0240381b0120240080100a0140780700c41a5d = true := by decide +kernel
theorem c112 : R 112 4 0x10020043b801002050938070020189280100c48c0012100204c0081500201c1e80100205c0981502a01c008070260f40381300205c038150260540a8150420508f80700e01c0980702523c0211d00a0ac0280500a0140a11b0020140080500a05c0b85502a0840281700204c0281700a0140b81500a0040281700205c0981502a0040280108203c0081502e0540a80100118c0680d01a02c0680a2320341080a22e0340580d0160540a80d04202c0681302a05c0a81502a054068210420340680d0420840680d0420341080d01a04c0682101a04c0682101a0323c80d01a0308a80a2260340580d04202c0680b01a02c0a11101605c0a81501a02c0a81502a0540681301a0840682104272c068210420340680d0ee06c0680d0420340682101a03231 = true := by decide +kernel
theorem c116 : R 116 4 0x9c80d01a02c068210160340980a26e0340580d0160540a81502e04c0a81502a0540682101a0340980d0420340680d0d606c0680d0420340682101a04c0682101a0840681701a0323c80426a0141580500a0140280b00e0040280100a0140b80502e0040980502e0040980502e0140281502e04c008050020140580b0020140084101e0040581701602c0080086e0040080100205099807026004038130004c40912f00e004008010260540080102e04c0383d0020540a8070260040381300205c0387505a01c0a0850241440381302a0840912d02a0540380702601c098070254a40212b00a0ac02805056014028142520040280100a0140b80502e0541080502e0040980502e0140b80502a014008170260040281702a054008050021040780102a05c0a8150020023c = true := by decide +kernel
theorem c120 : R 120 4 0x2004008002c20040680b00e0040098a2920040080d00201c0080624a0040312300205c0680d00e004030d908601c0980019201c0605701a03403813018578ae15b00c05c03807026018ac4a500a05c0282b00a108ab8430145541015300a0ac0081300a1ac0215100a0140214f016018a680100852c0098a2920140280b00a0040280100a02c0580100a0042080f0020282a80b016004004bb00a0140280500a05c02147028514008050020140281702e0540280100a05c0081300a0540a80100a0040b81300204c0a82100204c0281700204c028170020540b81502a0040046300850c1514100a0ac028050560140281427e0040280100a0540b82027a0140b80102e0489d80502e0040b81339a0140b81702a0140081300a0040281702a054008050021040780102a05c0a8150020027e = true := by decide +kernel
theorem c124 : R 124 4 0x40617d01a02c051710420340580d0160540a80d04202c0681302a05c0a81502a0540680d0420341080d02e0340680d0d606c0680d0420341080d01a04c0682101a04c0682101a0323c17a2f201c1580b02e0188980b0260184580a2ee01c1580a2ea028b98070145c41080b00e02c0314c2884fc058062644a09311b0144640580b01602c3a82d0160284480b01409c0580a91e0040080100203405801056104038010020040680100e04c008070260040b8122de01c0080d01a01c008070260040b8070ea0b40380d02601c0980d042048b680d01a01c0380702601c094a50085ac0282b00a084021090160840308b0005a0b316500a1ac02805056010b180501601c0082b0820040214b00a014058050020140080501602c00805002104078010141640580b00200252 = true := by decide +kernel
theorem c128 : R 128 4 0x100a5241280431a0140680b002014008042a20140213900a0040280100a0140b8043320040980a32e0040980432a0009180502e0340680100a0042080f0020303180d01a0040046300a05c0282b01a0ac1019300a0ac0082b0246440282b0020ac0918f00a0ac0294904a0140217c2ea0040282b002014028050560340280100a0ac0087700a0340680100a0042080f0020341580d01a004005130086340280539c5fc0680a2e6004021630005840280500a0140b80502c628c480d00a0040280100a0340680100a0005084301a0840682100204c0282100204c020c10020303080d01a004004bb00861c0282b0160840311300204c02109000610c118100a014029ce2fe02c0380100a0040214f00a014058050020140080501602c008050021040780101417c0580b00200226 = true := by decide +kernel
theorem c132 : R 132 4 0x4021a70546940282b00a0141580500a050d180100a0040280502e0140b81502e080d080502e0040b81233e0140b80102e04c0281700a054028010260140081700a05c0a8150020140084101e0040a81702a05400800aaa004008770020040a19d00e0040319b00201c0f8010760040980102a0040383d00201c1e80102e0540a80700201c0980102e01c0a81302a0540a82102a07c0380700e04c0381300205c0b4a500e01c0680b01601c0584300e03c050f900e03c0580707a0340380b00e02c1e80701e02c1e80701e02c0383d0160341e80d0420340d80d0420340d80b01a0f40582d0160f4058250160f40580b07a01c098120114fc0780f0360b41680e16203c1280f0ca06c0782d01e0f40782501e1941681b0ca0840d8250361941283d04a0b43281303e2498c = true := by decide +kernel
theorem c136 : R 136 4 0x80436a0141580502e0106480b0420181b8010260100f80103c30c028050086cc0280b00e0040280103e010d680500a02c0280100a0040280b0160040280108203c0080a0ca02c05801001294038070146c40080100e7440380100e0040380100e0287c80700201c0680d01a0340380d00c6bc0380700e01c038070020006d32f002004008001f60040682100201c0080100c37400801016004008050006b4008073a20040280100a0040380f00202c0580b01600400801000e1c008010020040a1ab00e004038130006a40381f0020040081302a0040380102601c1e80102e0540a80700201c0983d00e054098070260541081502a01c0980702601c0380102e05a3c = true := by decide +kernel
theorem c140 : R 140 4 0x8010020040080d0160040382100a0000f80100c714028010d600400801002004031bd00a0040280142a0040280100a0040380f00202c0580b01600400801000fd40380701a01c0080636e01c0581f00201c0080700201c0980700201c050b100e0340680d01a0340680700e01c0380700e0040083a68a000e1801002000e080d0146fc0380037a018d88013160040080d00201c008070260040b1ba372018cd80101a0340380100c28c2180701819c0682101a0840680d00e04c0382100c03403801314302738010020040080d01601c0080100e07c0080100c6dc008050020ec008050020140080701e0040580b01602c0080100200181 = true := by decide +kernel
theorem c144 : R 144 4 0x10020040080100c70c0280100a0041d80100a0040280100201c058070020040381300a000e580100e07c0280102e0040380f0020340680d01a00400801000f7c008010020340080100a000d980100e07c028010020040980100a0040280100c2940680d00e004008061ba0140081700201c098050020ec0080d01a03406801002004004370020040680b00e004008063920040080100c7040280100a004c480100a0040280100e03c0080b01602c058010020040030315a0040080b00e02c0580702601c05037016030e38070020ac0680b01a02c061bf00e02c0380b0746a8d119d03e02c0580b05a02c0580a08602c0580b01607c0580b01602a26 = true := by decide +kernel
theorem c148 : R 148 4 0x10020040080101a02c038130007540380100e0040080101a0040381300205c0380100e0040680d03201c008070ea0b40380d026034068070260040b8070260040b80700d0dc0680d01a084051d301a02c068210160340580d0160341080b02e0540a80d0160540a81502a0340c8170aa0341080d0260341080d042084e580d02e0341081901a0340680d0ee06c0680d0420340682101a032948010020040080d01601c00807026000e88070020040080d00201c008070260040b807002034068070020640387505a01c0681300e04c0682102473c0680d00e01c0381300e04a3180500a0140b80439a0140280d0160040280100a0140b80502e0140280d00a0040280100a014088170aa0140b8010260341080108204c4980502e0340680102e0740280108203c0080d02e0340680100205a89 = true := by decide +kernel
theorem c152 : R 152 4 0x8090020c40080100201400809012004008010020140480901202400807002014078050020440380d00e004008061b200400807026014001e1002004068003be0040080086e0140280500a0440280502e0140282b00a03410805002014028050060140880500a010ee80b00a0140080300a0140280301600c028050120040580100a0140084100a0121b80500a0140280502e010ed80d0160040280100a0140281101a014008050020140680d0020140082501e0040980d0420040980502e0040980502e0040681701a0340080086e010ec8050560140282b00a0140a1d70020140080500a0440b85500a05c0a82100a05c0081300a05c008170267340281700a0440b80502a0140081300a0040281702a054008050021040780102a05c0a8150020029f = true := by decide +kernel
theorem c156 : R 156 4 0x100a0140180502200c0281101a02c0080500a000f48050060140880300a014028030060140280300600c018050120040580100a0140084100a011ce8043ce0141580502205c2a80419202c108063a60040980439a004511823020141580500a014081e500a02c0380100a004021dd00a014058050020140080501602c00805002104078010141a40580b0020028996f00a00c0281100602c1b80b00a05c0380a3a60040580d00a00c0681900602c0380b01a02c0180301475c0580306e00c0180300e0240580b01602c0380b0ea02c0580a86e0140280300a044018050220140281700a010e680d016014001e300a0140180502200c0280500a014028030060140280300600c018050120040580100a0140084100a0121b = true := by decide +kernel
theorem c160 : R 160 4 0x4028050060140880300a014028030060140280300a044028051320140281700a010f68010160040280100a00c018030060140480101a00402805002104028047ea01402805032014028043ca0340280100600c0280500a05c0280500600c0180300a0040280502e0140281701a034008050020140080d00201402800142014023f500a0140680b002014028003d20140281900a0140280300a0140280301600c028050120040580100a0140084100a0117680500a0140281101a02c008050020140280500a05c0281702c7ac068050020140080501a0340080500209407801026034108010260140b8010260140b80101a05c0680d00200231 = true := by decide +kernel
theorem c164 : R 164 4 0x80100200400813002034058070020040381300a0006480100c724028010560040080100c7c40280100a004c480100a0040280100e03c0080b01602c058010020040042100200c00801032004008003e20340080700a00c018010020040280102e0040180300600c0080700e0340380100201c0980500205c008061460040080d01a0040080100a0122680500a014028170060140880500a05c028041920340580100a0140080500a0640180500a0140280300a0140280301600c028050120040580100a0140084100a012058010020040080d01601c00807026000f78070020040080d00201c008070260040b8070020340680700201c3a82d00e034098070260341080d01a01c0980702601c0380102e05a31 = true := by decide +kernel
theorem c168 : R 168 4 0x8010020340580100e04c01801022004031f30060040880300e06401809006004088030060240180300a000e680900e03c0280100600c0480300600c048027be0040080100203405807002004038130060040880100e06c018010220040080703200c008030020440180301200c018050007bc0480701e01400803006024018030060240144d0020040080d00200c028010320240383100a0040080102600c01809006004008010260340680700200c0381900a0040b80900e03c0280102200402800196004030a500a0040180301200c0180301200a7e8010020340580700200403107002004038190060040180102200c0280900a00c028001920240380f00a0040180b01202c01801012001ad = true := by decide +kernel
theorem c172 : R 172 4 0x40680d01a02c068210160340580d0160340780b06e0847d80d02a0340581502a0540a80d0360540880d0420340680d01a03410821396034078210ca0340c80d01a0840682101a0640681b01a0641085501a0340680f01a0640681903170c008010020040680b00e0040080704200c00811002018fa8030020440080100200c038190060240180102200c0180900600c028003a20240380f00a0040180301200c0180301200a3c8010020040080d01601c0080703200408807036004088010020340080700201c0e80102201c0780102201c0680700201c0e80102e048e780701e0f43280102e01c0681301a0840681901a0840681900e0740381900e03c03818b2e00400801002034058070320040880700201c008010020340080703a0040880700201c0080701a01c0e80102e0480480700204c0384107a24c0080d0320340c80701a04c0680d00e0740381900e1040780708201a9f = true := by decide +kernel
theorem c176 : R 176 4 0x8010020040080d01601c00807032004088070360040880100204c0680100e00403813002044038130020440380d00e0040381d00205c0900900e03c1e86500205c0380d0260340c80d0320340d80d03201c0e80702601c078070256b4008010020040680b00e0040180703200c0081101201c0d8030020440080d00601c0c80301200c0081100600c04803006014001d501201c0780500200c0180900600c0180900518c0280500a0140281100a0440680b0020140080500a0140281100a044068050020140080500a0440281702c0240080d0420040280108204c4980501a06406819002074028190021040780101a04c0687701a0040053f15a0040380b01601c098030160dc0580c3ee00c0081101600c068190060240180b06e00c0180900600c0580a3a60240582d01602c0180b06e00c048030160dc0180301200a26 = true := by decide +kernel
theorem c180 : R 180 4 0x20240480901202404807012024028dd00602408809012020fc8090060241b80900a008ce809006024028090060241b80900600c0134500e01c031f900e0240380501605c0080b01600c0280100e04c0080633601c0480702601c0480700a0240280900a0240380901200c00801088e1c0080300e0640280900a004088010020040080701601c0080300e074028010220240381b00a0040b8010060040180300a0008e80900e03c0280100600c0480300600c0480289a02c008ad0061c4048050061c4058030060208d8090061c0bb = true := by decide +kernel
theorem c184 : R 184 4 0x201c0480b0620240280900e03c0480900a0240380100c48c0380a1ca0040380100e0240480501201c068063f60240480501201c03801002261c38010020040080101a08400807002004038190060040880100e04c018010220040080b002004018010220040380f00600c0280900a00c028002420240380f00a0040180301200c0180301200a5d80d00202c0180301200c0080101a00c0a80902a0040080d0060340611f0120340d80d00e0340180d03200c0081101201c1880301a064068030060340c80901a06c01803006024014790120240480f0120240782d0ca0240383d012024048090120240480f00e0240280f0120240480901201c0087700a0240880901203c0280900a0240280900a0240e80102204226 = true := by decide +kernel
theorem c188 : R 188 4 0x4008010020040680b00e004038190020440381b0020440080101a0040380100e09c0081100e0c40081100e0340380100e074008170246840380f07a1940081700e0340980d0320341080d0360341080703a01c0c80701e01c0c5970020040080101a02c0380100e0640081100e06c008110020040680100e0040381d0020440380f0020440380d00e0040381d00205c0919f00e03c1e86500205c0380d0260340c80d0320340d80d03201c0e80702601c0780702565c03809216024858011a2024058090104987380901202c0117700e02c0480500201c0780b01600c0280100e03c0080624a01c0480701201c0280900c7f40280900a024038090120240480300a0140780700e049ce = true := by decide +kernel
theorem c192 : R 192 4 0x4008010020040680b00e004038190020440381b0020440080101a0040380100e0740081700e03c0081700e0340380100e04c008170240240381307a1940081700e0340980d0320340c80d0360340c80703a01c1380701e01c13597002004008010020340580700200c0381900a004c280900e06c0280108a004008010260040080d01601c0080300e064028011320240380f00a004088010060040180300a000d380900e03c0280100600c0480300600c04802b02004008770020040680b00e004038190022640381b0021140080102a0040380100e04c0081100e04c0081100e0340380100e074008170246940380f07a1940081700e0340980d0320340c80d0360340c80703a01c0c80701e01c0c5ac3fe00401871012014058030e202c05809006008d18090061c0c6 = true := by decide +kernel
theorem c196 : R 196 4 0x40080101a0140180703200c048030020440080100204c0080100e02c0380100601c0e8050022640480701e0140081700200c0180900600c028002560240380f00a0040180301200c0180301200a6820100200c0180900600c01803006024018030044a4048030046348580700601c0590b012344048030086ac050ad006024011770020040080101a02c0380100201c098030020440080703600c008110020540080100e10c018010060040880100200c028010220240380f00a00c028003520240380f00a0040180301200c0180301200a7e = true := by decide +kernel
theorem c200 : R 200 4 0x4008010020040680b00201c0980100201c218030020440080641200c008110020040080102881c0080700200c038e10060040880900e08c01801022004008030060040880900e03c0180300a0009880900e03c0280100600c0480300600c04802c0a0040080100205102807026004038e100204403203002044008010260540080700204c0381d0020440985500e03c1e8650020440381500e0040381d00205c0912f00e03c1e86500205c038150260541381504e0541881504e01c0e80704e01c0780704d8c4008010020040680b00e004038190020440381b0020440080102a0040380100e0740081100e03c0081100e0340380100e074008170244b40380f07a1940081700e0340980d04e0340c80d0620340c80703a01c0c80701e01c0c5970020040080101a02c038190020440380100e0040080101a0040381d0020440380100e1040080701a01c0e80102e01c008070820f44980101a0640681900e0340980d01a01c0981d0aa01c0c80708203c0384100e04aaa = true := by decide +kernel
theorem c204 : R 204 4 0x115a0040080b0160340980b00e02c0180703200c058370120340d8030020440680b01a0840580301a0640180900602c1b803006024018030160289b8090160b40580b00602c1b80301200c0582300600c04802a520040080700601c0c80301200c008450020040080101a02c0380100601c0c8050022640480701e0140083d00200c0180900600c0280026a0240380f00a0040180301200c0180301200a4780901202404809012024048070120140780902202404809012024048050020440280f0120440480901202403801026014078090220240483100a0340c8050360240c80701201407809032004088109cc82c0380701600c0180900481c018030060209980811e02c0180300600c0180b01208913 = true := by decide +kernel
theorem c208 : R 208 4 0x10020040080300e06401809006004088010020040980100201c0580700200c0381d00a0044c80900e03c0280102e00c0180900600c028003b20240380f00a0040180301200c0180301200a528ad00200c0180900600c0180b0048340180300475c04803004634008010ee0040081441a01c0080700201c078010220040980102a0040383d00201c1e80102201c0780102204c2a80702a01c0080700205c099cd00e03c1e865002044038150260540a8150360540c80700e01c0780704e00408810b5a0340680300600c0180b00e2b4018710120289c80900600c01871012010e7 = true := by decide +kernel
theorem c212 : R 212 4 0x2004008130020040580100201c078010020040381900601404805006014001ad01201c0780500200c0580901600c00809000c640380700e02c18809012014048070120040314900a02c1280100201c0480d00a034068064220240380500e01c00801020c0c008010020040680b00e0040080702600c00811002019078030020440080101a0040180703200c04803002044008030060240180300a000ed80900e03c0280100600c0480300600c0480294a014028050220140880500a0340580100a004028050220140880500a05c068050020140082500a0140880502e0580480d0320340c80103a0140c80104a03c0080d0020140082502624c0280101a05c0680d0020029f = true := by decide +kernel
theorem c216 : R 216 4 0x10020040080100e09c018050120140080b00200c028011320240380f00a00c028002a20240380f00a0040180d01203401801012001a280100204c0080b002004018010220040380f0060040080100201c0c80300a0240280300a000ee80900e03c0280100602c0480b0060040480070e02c0582115a02c0580b00602c1b80b01884c0180b0160340580d03200c388090e200c0580a29a0240582d01602c0180b08602c0480b0163940180b012029ef80100204c00801016004018010220040380f006004008010020040080703200c0280900a00c028002960240380f00a0040180b01202c01801012001d9 = true := by decide +kernel
theorem c220 : R 220 4 0x1002004008010260340580700201c2180102201c728010220040081301a0040380100e0740081100e03c0081100e0340380100e074008170240240380f07a1940081700e0340980d0320340c80d0360340c80703a01c0980701e01c095c3002004008010420040380100201c0c80100202c008010060040880100e03c01805012014018050005540480701e0140080301602405803002024003b30020040080101a02c1080700201c0c80102201c0d8010220040080d00201c0080703a0040880701e0040880701a01c0080703a004108202a601c078212660041080701a0840681901a0840681b01a0840381d00e0640380f00e062d680700e0340380100e0640280b02e0040380300e0040381300e0240380100c3740380100e04c0380a162004038030060340680501201c0180700e01c0480100204205 = true := by decide +kernel
theorem c224 : R 224 4 0x2004008010020340580700201c0c2150860050e807036004722111ca004008ad00201c00807086004088063fa0040880701a01c0080703a000ef1ae2b601c070f61e2004118070181d4068190160dc0681b01a0640381d00e0640380f00e062f780700201c0180b04e0040480100e0740380100e00c0180900601c0080100e0040315900e0287780100e0340307500e00c0180900601c0381d0060040880700c06c0180703201c0180703201c0381b0053f4008010020040680b00e004008070360040381900200c0081100601404805006014000db01201c0780500200c0580901600c00809000d6c008010020341080100e004008070860040080b002004018010220040380f00200c0280900a00c028001820240380f00a0040180b01202c01801012001e4 = true := by decide +kernel
theorem c228 : R 228 4 0x40580901602c0280b01601c051b101602c060f500e01c0580901200402815014854058090160140580700e0640380701e01c0381268a0040080100601c13805012014008110020040180301200c0380d00e0040080703a014008110020188380500205c008050007840080701e01400803006024018030060240144d01a02c0680b0060541380b01202c06a6f15a0040680100600c048030020340380d0060340615f0120340d80d00e0340180d03200c058370120340d80301a0640380d0060340c80301a0640480d03600c0681900600c04802b02024058310020040380f00e0240380900e0040380100c5740380a1e60040380100e0240480501201c0480701201c0380100287197 = true := by decide +kernel
theorem c232 : R 232 4 0x20040080100204c0080101a08400807002004038190020040580100200c0081100201c0780300a0240280300a0006080900e03c0280100602c0480b006004048008160040080100201c2180300200c008110020340080300a0040880900e03c0280100201c0580700200c0381d00a0044c80900e03c0280102200c0280036a0240380f00a0040180301200c0180301200a738090160c40080100e03c0380900e0240380100e004030c300e0287c80100e004038090120140480701a0181580701201c0480700e0040081070e01c0380d00e01c0581700e0040380700201c0080636e01c0380a166004038030060140480700601c048010020416b = true := by decide +kernel
theorem c236 : R 236 4 0x201c0380d00e0040381900a02c0b80100e01c0380300e0240380100c6ec0380100e04c0380a16e004038030060340680501201c0180700e01c04801002541ef8010ee0040080101a02c0380102601c0c80111601c0d8012a20040080d0260040381300201c0980102201c0980102201c0680700201c0e80102e048dc80701e0f43280102e01c0681301a0640681901a06c0681900e0740381900e03c03818bde01c0380d00e0040381900a02c0b80100e00c0380100e04c0380900e004030dd00e0285880100e00c0180d01a0140480700601c038070120040083a766004008010020340580700201c0c80111601c0d8010760040080d00201c00807026004088070260040880d01a01c008070260040b81201201c0983d0ca0041580701a04c0681901a0640681b01a0640381d00e0640380f00e062cb = true := by decide +kernel
theorem c240 : R 240 4 0x201c0180100e01c0480701a01c0180100c86c008070260140581700201c0080638601c0380a17a004038030060140480700601c04801002041c380701a01c0380100e0640380a4320040380300e01c04807002018f880700e01c0510100201c0180300a0240380300e02400801020d148880d01a00c0180d0320140a8170123440180c3f20240680d0186fc0680d0182ec0680d0060340c80301a0340280901a06c0680301a0240580b06cecc0380701a01c0180703201c0521701201c0180100e04c0380900e004031bd00e01c050b900201c0180300a0240380300201c04801002041b8 = true := by decide +kernel
theorem c244 : R 244 4 0x10020040080100204c0080300e384018090060040880101a004018030020440480701e00c0080100e02c0380100601c0e8050022640480701e014008170060140016b01201c0780500200c0180900600c018090054fc008010020040680b00e00c008110020040080700602401801022024018050005a4048030020240180102200c048030060098c8070163840080700201c0780700201c0980700201c0080700201c008062ce01c050fd00201c0080701a0340680d00e0340321f00e01c0380700e01c00801020fd4008010020040680b00e004032170020440381b0020400c8550020040680100e0040380100e03c0081100e0340380100e000f11c42ca01c0780102201c0607701a0340380f01a0610ea0100e01c0c80701e01c0c801022042c0 = true := by decide +kernel
theorem c248 : R 248 4 0x88c0580b00600c058370120340d8024420340180d03200c048030160dc0180301200c0180b0145c40480b05a02c058030160dc0580901602c72803006024013f50020040080101a02c0380108201c0c80102201c0d8010220040080d00201c0980100e0740081100e03c0081100e0340380100e074008170245bc0380f07a1940081700e0340980d0320340c80d0360340c80703a01c0c80701e01c0c5c30020040080101a02c0380100e0640081100e06c008110020040680100e04c0080703a0040880701e0040880701a01c0080703a0040b8122da01c0783d0ca0040b80701a04c0681901a0640681b01a0640381d00e0640380f00e062d68010020040080d01601c0c80102201c008070560040080101a0040381d0020440380100e0040380d00e0740081700e0040384107a24c0080d0320340c80701a04c0680d00e0740381900e1040780708201a89 = true := by decide +kernel
theorem c252 : R 252 4 0x8940080a44600c888d1006024018ad08a0010580321687c018090062b41180115a0340580645200c0381d0e22b44c8092163743880102e00cb78ac2f2024858dd2dc25c0190b43e00c0480315a4540180301200a9f80d0120541880b00a02c0621300e02c06821216024858092160040680d0185dc0680c1fe0340380d01a0240681b01a0140680d0360340680c0560340480d01201c0680b0160da31809012024048090360240480900a05c0583700a06c048370363ec0480901202404809216024028dd012044048090120240680c38e014078090320240481b00a0ac0681900a06c0481903608c0680900a03c048190160dc1b5810160040522708600c0580244a00c0180900488401803006020ba809006008f2 = true := by decide +kernel
theorem c256 : R 256 4 0x80700e02c2180100e0040380f00e0040381300e0040380100e0040380100c60c0380a1da0040380b07a0040380d01a0340680701a0191780700e01c0380700e0040081086e004008013920040680b00e004032190020440381b002040828550020040680100e0040380100e03c0081100e0340380100e000f41c830201c070ed0ca004088070182040680d00e03c0681845a80c0380700e03c03819002044085ad0188ac2180301a00c0a221006024018082fa02401809006014048e43720040180301200c0180300600c01871012018bd809006008bb = true := by decide +kernel
theorem c260 : R 260 4 0x4008010020040680b00e004038190020440381b0020440080101a0040380100e04c0081100e04c0081100e0340380100e074008170247ac0380f07a1940081700e0340980d0320340c80d0360340c80703a01c0c80701e01c0c59700a0140281100a0440280541a0340580100a0043580500a0440281100a014068050020140080500a0440281702c0240681901a0640081d00a0640082501e0040680100a004128131260140080d02e034068010014fc0080100200c03827006024018010220040180301200c0080100e02c0380100601c0e8050022640480701e01400817006014001e701201c0780500200c0180900600c0180900518c0080101a02c0380100e00c008110020040380301200c0081101200c028011460240380f00600404803002044048030060098c = true := by decide +kernel
theorem c264 : R 264 4 0x4008010260040080100c86c0280100a004228010020040080d01601c0080100e03c008050020140080500072c0080617e0140080b01602c05801002004003df0020040080101a02c0380100e0640081100e06c008110020040680100e0040381d0020440380f0020440380d00e0040381d00205c0919300e03c1e86500205c0380d0260340c80d0420340d80d04201c0e80703201c0780703165c008010020011522700e00409807086004088070460040880100204c0a80100e0040980703a004088130aa01c0783d0ca0040880702a01c0080703a0040b81232201c0783d0ca0040b80702a04c0a84302a09c0a84502a09c0381d00e04c0380f00e04b188010020040080d01601c008070020440381b0020440080101a0040380100e0040880701e0040880701a01c0080700205c0918f00e03c0081900e0340980d01a0340d80d03201c0380701e01c0c80102204289 = true := by decide +kernel
theorem c268 : R 268 4 0x8010020040080d01601c0080703e0b40f8010560191a8010020040680100e004038130608cc0081700e0040680d00e04c008070260040b80701a04c068210620ec0081701a0840680702604c0381300e04a898010020040080300e064018090060040880100201c058070020040381300a0044c80100c8c40280102e0040180301200c0380300a000f680900e03c0280100600c0480300600c0480291e0040580b0060340c80301200c0584515a0040080b00e02c0180703200c058370120340d8030020dc0580300602401803016028cb8090160b40580b00602c1b80301200c0583700600c04802976004008010020040180703200c04803002044008010020040380b00601c0e8030020dc0480701e00c0083700200c0180900600c0280032a0240380f00a0040180301200c0180301200a47 = true := by decide +kernel
theorem c272 : R 272 4 0x100e01c0680500e0040080705602c0080500e1040380500e004032390020140384100e0140382b0020340280100a01c1580300a01c0080108201c0382100e01c0280f00e01a268010020040080d0160191c80100e04c0085100e0040080101a0040380100e04c0081700e04c0080d01a01c0081701a084068070260341081310a0341380100e04c0381300e04c0947900e01c0680701202c1880100601c0380446e0240480300e074038090020191a80900601c0e8070120140d80901a00c0380700e024048066e20cc198330660cc198110388dc198330660cc1981103a11c182330660cc7381106611c1982d03a11c8f82705a0d96b = true := by decide +kernel
theorem c276 : R 276 4 0x20242380908e0242380908e0240d80905a0041080908e01423841012024238090120240d80900a0ac0480508e0242380901202404805012014238090120240280447a014048330160240282d02201404810a2600400801002034058070260011e80700201c368010560040081500201c0980102e01c008070260040b80d01a01c0980102e01c0980102e0341080d01a0841383b00e04c0381300e04c0381297600c0183300600c01833006044018130060040282b00600c0181100600c0180302200c1980100600c018030048ec018110060cc04805006074018030660440280f0560241580306600402801056004154fd00600c0180300609c0185100600c0123b0060640680b00600c0182700609c0180300609c0182701a00c0182700609c0182700609c0680d00609c0182701a04c108850120c40182701a03252 = true := by decide +kernel
theorem c280 : R 280 4 0x4008010ee0040081448201c0980100e0040381f0020ac008130020540080707a0040b80707a0040a81500e04c008070260040b80702a5cc0997302a0540a82100205c0381300e0040b81700e04c038129fa00400801002034058070260042880700201c00801002034008070260040b80700201c0980101a0340383d00205c0381301a0840988501a0340682700201c098070260040b81700e01c094a500a0140281f04a07c0282b00a0140680b0020140080500a05c0b23f00a05c0280501a01400805002014068170420ec0281700205c0980d01a0040b80502e0040681701a0340081700123c0280500a0140281f00a0ac0680b0020140080500a0140281700a05c068050020140080500a05c0c8fb00a05c0680d00205c0281901a05c1083b00a05c008170260040b81300a05c0080d02e0340680102e00294 = true := by decide +kernel
theorem c284 : R 284 4 0x4008010020040680b00201c1080100201c0f8010020040381d00e0040280102e0040280100a0040280100a0040580047a02c0183b00a00400801000ecc0380701a01c008070a20040380701607c0080700201c0380100e04c0380100e0040380100e0340388501a034068030760040380647201c0380702601c0382100e01c0323500e01c1080700e04a688010020040080d0160040381300a0042880100e07c028010560040080500201c00805002014008050020140080500202c0088501600c1d805002004008007be00c038070060dc0080b00200c0e80700201c0080700201c0080700201c0080701a01c4280d0048ec0080d01a01c038010021440380700e019c3 = true := by decide +kernel
theorem c288 : R 288 4 0x2004008010020140380100a0040280100a004008070160040381300a005108070020040381f00a0040b80100a0040280101a0044280d0060ec02801002004003f50020040080d002014008510020040381f00a004008010260040280100a0040280100a0340680100e04c0280104201c0080100e0840280102e0040680110a0340183b00a0040080100123c0080101a02c008070260140085100201c0f8050020ac008010020140380100a0040280100a0040280100a0040580110a02c0183b00a00400801000ec92280100202c0580702601c0585100e02c0580c48601c0082b01a02c0680b00e034058070a24392081f01602c0580b01602c0580b10a02c0580b07602c0580b01602a10 = true := by decide +kernel
theorem c292 : R 292 4 0x10120240480901206c048090120b4028170120140780906e024048090120253880900a02402247012044048090120240280c486014078090320240481b03658c0282b0120140d82b1ce0240c8050560240483705a0140d80903165c048090120240480901e02402809012011238030120440480901202402809006024048044820240180901258c0280900601401809012009b880500a0140280500a0240280500205c0480500a02c0280900a03c03805012014078050120140296300a0240280900e014008410120240280500e0140280f0120240e4210020040480101e0040680b00201c09805002144008070020040381f00a004158090020040280700201400805002014008050020140080b0021ec058030760140080100200226 = true := by decide +kernel
theorem c296 : R 296 4 0x1082101278410d61d43a8410ea5dc208170821ac208750821d47d8410421dc3a81702607c808750d624c3590104a1d44987463211c2384708e06c1624d08e1042384708e06c2384108e1042380f0361040b24b08211c8f8210361040d91f0820496b80900203c04801002014008070020140480901200404809002024078050120b400805036014048110020140080100a004028010020140080b0021ec0580308a014008010020023180901202404809012014048030120240483f0120140480301208c048090120240480901e0240487b0089240480448e00c0481101202122809006024048090f60140480508a00c0280901200a5d = true := by decide +kernel
theorem c300 : R 300 4 0x8010020040780101e0340580700201c0080703e0041580101e0040780d00201c0080700201c0980102e0340d80d03601c1680103601c0983d00e0340980d01a0341080102e01c0380702601c0980702601c098751255540380700e01c4380d00e0240583100200c0380700e01c0225501201c0180703a02c0680b00e01c0580b002019298090160b40080702601c028030560240680300e0192680901201a3c8330660cc198330660440e2550660cc1983306611c0e90108e0c12883306639c2383308e0cc1683708e09c168365ae004008010b60040e80d01601c0080703e0b40f801056019298010820040980103a0340080700201c098304a20040b8070260042080d0420340c80706e0040980701a04c0682104e0ec0081701a0840686b00e04c0924b00e04c0387500e04af7 = true := by decide +kernel
theorem c304 : R 304 4 0x4008010ee004008144b201c0080700201c0f8010560040980101e0540080707a0040383d0020540a80700201c0980102e03c038150260540a8150420040b80700e01c0980702601c098070261d4494e70020040080f00203c0680b00e0040380100e1b40082b00203c0080f02a0040381300201c008070260040b80d0360340d80705a0040d8070260f40682101a0341080102e01c0380702601c0980702601c098751254fc008010020040680b00e0040380100e04c0083b0020040680100e0040380100e04c0081701a0340381300206c0381300205c0d80701a04c0680d00e04c068210269cc0381300e01c098070260492b4e70020040080101a02c0380100e0640081100e004088010020340080700201c0e80102201c0081100e0340380102601c0780103204c0380102e0492b80701a04c0681b01a0640680d00e03c0991f00e0640380f02601aaa = true := by decide +kernel
theorem c308 : R 308 4 0x8010020240080f0120040780d016004038210020040325b00a00415801012004078090020040380100a0240480100a0240480901200403801016014008010020040084086e01c0280700e0ac0680700201c0380b03e0040280500e01c0080702601c0080500a0140280701601c0680d01a0040380700e01c0380700e0192980700e04c03807025084008010020040980900203c0680b00e004008070460140082b0020040d80900201c008050120040080501202c0480100201c0080b00a00400801002004203df00a01c128050160040180500a01c008070020140280500a01c058070020940080501e01c0680100e0340380700e01c0380700e1d40380700e1d1ce = true := by decide +kernel
theorem c312 : R 312 4 0x10020040480101e0240380100a0240480100a0240080f0020012f80701601c008070020040381f00a0040b8090120240480100e0040680500200400801002101fa8010020040d80d0020040080703e0140480900200400813002014048090120240080701a0340380100e004008070260140082b002034028010020040080049cfd40080101a02c0380100201c1180100206c0380100a0240080100a024058090020040380101601400801002004008405da2b40080900203c0480b05a01c0580701602c0625d00e0041580901a06c0480b01a034058070120212c807016024168090120240580b01602c0580b01602c0580b00e1d21b = true := by decide +kernel
theorem c316 : R 316 4 0x10120240480901e024048090120140b80900a03c04811012024048090120240280900a03c048110120240480901e0140025b0120440780901203c0280900a03c0481900a0240280f0120740280f0120727e809012024048090120140480900a374018090220240480900a02401803012024022590060240480501200c048030120098180500a014028050120140280102e0240180500a02c0280900a03c038050120140780900a0140280900a0240280900a0240280700a01407809012071d98010020240080f0120040780d01601c0080100e04c0080100e07c0480101e0240380100a0040b809012004028090120240480100e004058050020040080100210205 = true := by decide +kernel
theorem c320 : R 320 4 0x4008010020040680b00e0040380100e07c0083b0020040680100e0040380100e04c0081701a0340381300201c0980102e01c0681301a0340682101a0840381302601c0381302601c0981294a0240780901e0240480f0120240480900a0ac0480501e0240480f01203c0482d0120b40482d01203c0383d00097c0280f04a024048090120140480501e0240480901e014048050120140480501e024038090394a40480101e024008010020040380100a0240480101203c008004be024048090120040382300a024088010020040080500e02c0380100e0040080b00a0040080100102c04809012024168090360240480900a05c0480501e0241b80901202404809012014048051ba0240880901206c0480900a0312e80906e0b4048090360141580900a06c0481900a0240280f0120640280f01206294 = true := by decide +kernel
theorem c324 : R 324 4 0x100600c01803006004018090121640482301212404a750121340483f00e228f280100202c008010020140082b0020140580b002004008010020240385900e07c0384901a07c0381f00e144030205ae0140280500a02c038050020140083b0020ec0081f0021240581f0021440001e3f6024008090020240480100e0c40480100a06c01801022004028010060040880900a00c0080900a0040480b0060140080100600997 = true := by decide +kernel
theorem c328 : R 328 4 0x80500a0140280b00e0040280100a0140280d00a004158050020140580b0020140080b05602c3580b002004e985902674c0984904274c09885024089d980700e0340380900e0140581700201c0280900e03c038090020040326500a0240380f00e0293080900e034048050060ac0480300e0140380701e01c038050120140381b002024084790020040080101a02c0380100c9940080703e00415801002034008070260040380100e04c0081701a0340380102e01c0983c4c601c0681301a0840680d04209c1d80102e01c0381302601c0981300e04c0951301e03c0d82d05a0393080f04a03c0d80f05a03c1280f04a03c3282d0361941081b04a06c1283d04a03c8f82502607976 = true := by decide +kernel
theorem c332 : R 332 4 0x20040226701a0340080d01a0140580d01602c0080b00202c0680d0761640a81f02a37c0a81f02a07c0a8510280d16b80100202c008050020040080100a00405801002004008010d601c2c80703e01c2180d03e0191c80703e019322c100a0140280501601c0080500a0043580500a014028050020140083b0020ec0081f0021240581f002144000245820140280500a02c0380100a0040280500a02c0280100a0040280b016004028010160ac0580b0020041d85902607c0984904207c09851024021c3 = true := by decide +kernel
theorem c336 : R 336 4 0x200c0180300600c1b80300600c0481b00600c0180300600c018090e200c018030060240526900600c1b80905a00c048030361346e82303616c0d8230360f81e84281600c0183700600c01803006044018030060440180100600c018030060640180900600c01267006024048230121140482301216c048230120f81d8427660140280b00a0140280500a0140580b002014008050020042c80103e0042480103e0340f8010a20001c29500e2813480500a01c0380105601c0580701601c0380701607c0583b15e07c0584901607c058510140d94a = true := by decide +kernel
theorem c340 : R 340 4 0x8af00e01c0380b01601c0580700e02ca980b07607c0f80b09202c2880a08602c3721100a0140280501601c008050020140280b0020140083b0020ec0081f00212405953002144000404d200c0180300600c0180300600c048050060242280909a0240f8090920242780907e0044523d00600c0180300600c0180300600c018030060340180302200c0180300202c0180901220c0482301237c0482301208c0483f02a341a2 = true := by decide +kernel
theorem c344 : R 344 4 0x13c80d01200c0680d01a0240180d0220340680c4e60240180d02200c0680d01200c348bf02a1a40a87d02a1a40a8f302a2040a26c68a02c0580b00e02c0327701601c0580701a0340627500e0313980d01a0340580b0d602c0580b0161b45f86d0da084408210da084428204d4dc40680d01a02c0680a4e20340580d0160340d80b0220340a8144de02c0a26d02a0540a81501e0540880d01a0840680d01a034108204d6034078210ca0340880d01a0641080d0420840680d0320340780d0320340d81aaaa02404809006024048090120240180902202406809006024088090060240480300a20c0289500a16c0284f00a38c0a84300a11197 = true := by decide +kernel
theorem c348 : R 348 4 0x80500a014022825020040282b002014028050560340280100a0ac0680d0020140627301a0040086d17e04c368130fa1b4368131fe048283710020040087d00221c0680b00e0040380100e1b400a7700204c0081302a0040381300201c008070260040b80d0420341080707a0040980d0420340682101a0840380700e04c0381300e04c098929a20193f27d00e01c058090160b13c80700c9dc0380300602c3480b23a1a43480b0fa02c3d80b102029382950009ec0480101a0040080300202c0680c4ea0340680b01a02c35803016044018030d22fc0a92d02a1f40a86902a1ec0a8810289b9a2 = true := by decide +kernel
theorem c352 : R 352 4 0x80500a0140280b00e0140086b00a0140280b00a0140080501201c028010760041d8010da0043e80b0da0011e8000b0bb40080101600402801002004008050020ac0580b016004008010020ac038bf00e1b40387d01a1b40388500c19c0386c5da0140280500a02c0380100a01405805002014038010760041d8010da0043e80b0da004428000c89a402287000a140680500a0340680d01a0040580d0189d40680105602c0080b0da2fc0a86d02a1f40a86d02a1b40a8850281498c = true := by decide +kernel
theorem c356 : R 356 4 0x80500a0140580500a014028050560140580b0020240281b0020140580117e004368010fa0043680d0da004428000c0bb40280501601c0080500a0140580100a01c0083b0020ec0086d00221c0586d0022140005e47a03405807014a240580a50e0040228301602c0280b0160040580b00a0345f86d0da0343e80d0da0343680d10a0302e2ed00ca314580500a01c0380105601c05807014a240528100e01c032770161b40583b0da1b40587d0161b40588501416976 = true := by decide +kernel
theorem c360 : R 360 4 0x1012024048090060240480901200c0481100202401809022024018090060240880517e014348050fa014348051e601c408050d0cbc028050060140880501601c0080500a0040280300a02c0080500e0041d8010760043480110e02c348010f6000342d70020040081300221c0680b00e0040380100e03c0081100204c0081302a0040381300201c0080701e0040880707a0341080707a0040980703a0f40081300205c0980d0420340681b01a0640380700e03c0381900e0740e56b00a0140280d0020140280500a0040380100a0040280b00288c0086d0021b40087d01a1b4008850001894a = true := by decide +kernel
theorem c364 : R 364 4 0x80300604401803004a4c0180300600c0180300600c0128700600c0880301200c0180b0122fc048690121f4048690121a40487a0e2201ad8030060dc0180300600c0181100600c018110060040180300600c01293006024018030060094227b0121a404a250121a40487d0121a40487a0de201d980300600c0128f00600c0180300600c018030060094180300600c048050122fc048690121f4048690121a4048f20da20181803004a440180300600401803004a3c01809006009402790121a40484d0121a40487d0121a4048f20d620155 = true := by decide +kernel
theorem c368 : R 368 4 0x80300a044018050160140080300600c0280300600c0180500a01402807002474008450021a40087d0161a40087b0028598180300600c01803004a5c0480300600c01803004a440180900600c0180300600c018110060243828c4fe0248e8090d202434809282024348090f41fc403c900600c018030060dc0c29500600c0180903600c0180300600c012910060243880300600c01809014a2c0527d0060240181b23a1a43481b0fa06c3481b0f41f44040b0060d94b29500600c0183701600c1b80300600c0180251e00c0480300600c01803012029448030060241680b01200c0d8690d21a40d87d0364fc0d87a0f2201fa = true := by decide +kernel
theorem c372 : R 372 4 0x2a500e01c0380701201c058090160b15180700ca840380300602c2780b23208c1180b09202c3d80b0860294e2c05460340480d01a0340180d01a0340629f01a0340180d0060340880d0061142c81512a0542481511e054798150860514d30301602c058070160195080b00e02c0380d01a02c35807018a7c0680d01a02c0586b01602c0580b0d602c0586b01602c1d85903e07c1084304207c10885040a61fa80d01a0340580d014a740680b01a02c0681b0160440681501a084058145360540a81502a03c0a81101a0341080d01a03406821040a640680f0421940681101a0341080d01a0641080d0360840681101a0340c80d01e0340c80d03606ae1 = true := by decide +kernel
theorem c376 : R 376 4 0x4038a05620140280700e0041580701601c0580700e01c0581f0160ec5781f0161240581f0161440508a528abc0280500e01c0582b00e01c0080700201c05807014ab4052a700e01c032a101607c0583b03e07c0584901607c0588501422197801008aac0680d00a0040680d00a02c0680b01a02c158010160040580d01a0ec2c81503e0542481503e0540f8150a2050433185520015380d01a0140680501a0340080d01a0314f80b0020340080d0761640a81f02a1240a81f02a07c0a8ff02821176 = true := by decide +kernel
theorem c380 : R 380 4 0x40180306e00c0180300600c0880300600c0880300200c0180300600c0c80301200c0180255600c04809046024228090460242d8090460241f093084ecc018030060095980300600c01803006009548030060440180900600c0488301208c0485b01208c0484f012750488425da00c012b500600c018030060440180300600c048030060095980301200c012a65460241180944e024118090b6024118091e423c2134501a02c0380a55a02c0580500a0295480b00a02c0580b0160ac0080b0160140580b01a1640f81f01a1240681f01a07c0690f018231a2 = true := by decide +kernel
theorem c384 : R 384 4 0x40280500a014058070020140080500a014058050020140083b0020ec0081f002124059530021440009c52a00c0180300600c1b80300600c0481b00600c0180300600c018090e200c01803006024052b100600c1b80905a00c048030361346e82303616c0d8230360f84d84281600c018030060095b80900600c012b501200c0180300600c018030121c1572a50124740482301208c0494101208c0487a12e1099780256e00c0180306e00c0183701200c1b80300600c0180256600c0480300600c01803012029568030060241680b01200c0d84f04608c0d85b0362c40d8fc12a10a05 = true := by decide +kernel
theorem c388 : R 388 4 0x4008010ee0040081457601c0080700201c0f801076004098010260540080707a0040383d0020540a8070020040b81300e0540981502a0541081503e01c0380702601c0980702604c4948f0020040084900221c0680b00e0040380100e0040081300204c0680100e0040380100e0040682101a0840381307a01c0681301a0340680d00e04c0380702601c0980702604a268010020040080d01601c0080700201c0980107604d158010020340080700201c008070260040b8134f2034068070260040980102e04c0380d026034068070260341081345201c0980700e04c092569ce004008010920040e80d01601c0080705a004032b9002104008130020740680100e0040383100201c098010820341080d03201c1b80102601c0983d09201c0681301a0c40080d0420343580702601c0387500e04a9f = true := by decide +kernel
theorem c392 : R 392 4 0x80700e01c0388701a01c0080700e02c0f80100e01c0380700201c098070020340680b00e01c0680d01a0340380700e01c0380700c94c03806580e74008010020040980100221c0680b00e0040080703e0140082b0020042480100201c008050020ec008010020140580b00e0040080b01600400801002101e480700e1240380b00201ceb80700e01c008070020340680b00e0040388700e0340680701a0195f80700e01c0380700cae403806578d14008010020042480101a0840080700201c00801002004008870160040080100e75c008010020140580b00e0040080b01600400801002101b8 = true := by decide +kernel
theorem c396 : R 396 4 0x10020040088701a0040080100e07c02801002004008010260040280d01a01c0080d01a01c008070020140083b002034068010020040024e6e20040080d01601c0080100e07c0080110e01c008050020ec008010020140580b00e0040080b016004008010021016b8ad00202c0081300e02c8d80701601c0580b018b140380105602c068df00e02c0680d01601c0583b0925095d81f01602c2480b01602c0580b01602c0581f01602c0580b0e9134008010020041080100221c0680b00201c10801002019618050021ac008010024340080100201c008050028ac008010020140580b00e0040080b0160040080100210210 = true := by decide +kernel
theorem c400 : R 400 4 0x80500a02c0280500a0140282b00a0140580b0020140080500a0042c80103e0040f8010920340f8010a2000852c100a0140580700a004028010760041d80103e0044380b03e0042880021073c008010020040680b00e0040380100e07c0083b0020040680100e0040380100e04c0081701a0340381307a0040081702601c0681301a0340682101a0840381300e01c0981300e04c0989294a00400801002124008070020140083b0020040080500200409801000b1c0380b00e0040380100201c0f80500205c0680d00e0040080d01a00400801002101ef = true := by decide +kernel
theorem c404 : R 404 4 0x807008b240680d00e0340680501602c058010160040580d01a0341d85902a07c0a81f02a37c0a81f02a1440a1105ae0140280500a02c0380100a0140086b00a014028050020140083b0020ec0081f0021240581f0021440010e5560140280500a02c0380100a0040280500a034028010560140080501602c0080500202c1580b0d602c008013b2164099d9026124109d90262140910c766004008010020340580700201c0080703e00415801002034008070260040380100e04c0081701a0340380102e04c0381307a01c0681301a0340682104e0ec0081700e01c0980702604c0381300e04a73 = true := by decide +kernel
theorem c408 : R 408 4 0x22840380700e02c0380b01601c0380b2a602c1d81f03e02c2480b26a02c2880a2308440280500a014058070020140080500a02c008050020ec0083b00207c0084901654c008510004593480500a02c0280500a0140280501602c00805002014028010b20040f80103e0042480d03e00428800228a54038a05960140380105601c0580701601c0380701607c0583b15e07c0591b01607c0585101444934 = true := by decide +kernel
theorem c412 : R 412 4 0x20140282500a014058070020140080500a014068050020140082b00a02c0580100a0040582b01602c008010761640981f0261240f81f026144091a4764b340280700e01c0f83b03e07c2481f0a06888f80500a0140280b00e0040280100a0140280b00a0040280100a02c0580100a0040582b01602c008010761640981f0261241081f026144091a070e0140280500a02c0380100a0040280500a02c0280100a0040280b016004028010160ac0580b0020041d85902607c0984904207c0983f024679c3 = true := by decide +kernel
theorem c416 : R 416 4 0x8010023bc0080500200400805002004008010020ac0385900e07c0384303e07c0383f00e07c032ce4fe0140280500a02c0380100a0140082b00a0140280d00a0140080500a014028010760041d80103e0042481f03e00428800350c64008010020040a2d100e004032cf00201c0f8010560040081302a0040380102601c0081702601c0983d02a0540380100e04c1e86500e0540981502a0541080102e01c0380702601c0980702604a6880500a0140280501601c008050020140280500a0ac0280501601c00805002014028050020ec0083b00207c0084901607c00851000699ad = true := by decide +kernel
theorem c420 : R 420 4 0x4008010020040a2d500e04c0080700201c0f83703e0041580100204c0a80100e0040b81300e004098070260f40a81500e04c008070260040b80702a3fc098ff02a0540a82104e0ec0081700e04c0380702604c0381300e04ac080500a01405809002014028050560140280100e0040280100a014028010760041d80103e0042480b03e00487800254bb16980503e0ec0f81f09207c871281ba2bc0080100e3bc0f83b03e1240f850354b408f = true := by decide +kernel
theorem c424 : R 424 4 0x16f8010020196d2a700e07c1d81f09207c282d426452c0280500a0140580700a0041580500a0016e80500a01402805018b6c0280100a0040280500a014028010760041d80103e0042481f03e00428800260ecc0280500a014062d90020ac028005ae014028050560340280100a0ac008050560340680100a0040682b01a034008011e23c4098f1026434789370261440912e7ea0140280500a02c0380100a0040280500a0340280100a0040280b016004028010160ac0580b002004368bf0261b40987d0421b4098510244b1c3 = true := by decide +kernel
theorem c428 : R 428 4 0x40280500a014058070020140080500a014058050020140080501602c0080500202c1580b0160040083b0b204c0f8130920840f8130a20489d38701602c0380114234c0f83b09207c0f85027047c5080500a01c0380b05601c0080700201c0580b00e02c3580701601c0380701607c0583b03e07c0584901607c058510144d98c80500a0140080100a0140280501601c008050020140280500234c0083b00207c0084901607c008510004d155 = true := by decide +kernel
theorem c432 : R 432 4 0x20140280500a014058070020140080500a0140282b00a014058070020140080500a0041d8010760040f80109202c0f8010a2000a134500a0141280500a02c0380100a0040280500a0340280100a0040280b016004028010160ac0580b0020041d85902607c0984903e07c09851024501ce2e100a01c0380703e0ec0f81f28607c2813e23e0140280500a02c0380100a0040280500a02c0280100a0040280b016004028010160ac0580b0020041d85902607c0984904207c098510244f1c3 = true := by decide +kernel
theorem c436 : R 436 4 0x1002004058010020040080100e76c039db00e1240688f00e144031b700e130f280500a0140280b00e004028050020ac0280500a0340280100a014028050020ec0083b00207c0084903e07c00851000519818a100a01c0f83b03e1217181f0a051079801002004008145c601c0080700201c0f801056004008130260540080700204c0380102601c0983d02a0540380100e04c1e80702a04c0a81502a0840081700e01c0381300e04c0381300e04a5d = true := by decide +kernel
theorem c440 : R 440 4 0x20140280500a014008050160140280500a0040380100a004028050020ec0081f0020ec0084915a07c008510006d16b80500a02c0380100a0140280100a0041d8010760040f80110e02c0f8010a20006421100a00c0280b00a0140280100a0042c80103e004248011a6034478010a2000d91fb00a0140080500a004028050029f4009db00207c0084901607c00a7b002078f2 = true := by decide +kernel
theorem c444 : R 444 4 0x12be02c0580b1de02c0580b01602c0580b01a8bd16a2d01a37c0681f01a144061bf01a4611e80100202c008010020140082b002004028071e201c7880721a0349b8070a2018de8070988f400801016004028010020040080101602c0080100201c2c80703e01c2480d03e01caa80637601c0f27f00a0940280500a02c0380100a0ac0080500a0140582b00a004158050020ac0280b016004028010160ac0580b0020053f85902607c0984903e07c099550246e1fa = true := by decide +kernel
theorem c448 : R 448 4 0x20140280500a02c0380100a0040280500a02c0280100a0040280b016004028010161ac0580b0020041d85903e07c1084304207c10851040b91c380500a02c0280500a01415805002014008f10023c40090d00234c069370021440016244e0040280100202c008050020140082b0020040381f00e1640384902a07c0385100c70c0384c4a6004058010020040080100e5d40397500e21c0688f00e144031c100e130e7 = true := by decide +kernel
theorem c452 : R 452 4 0x100a0140280501601c0080508e0040280500a02c028010560140080501602c0080500202c1580b01600400a810b204c0f81309207c0f81321e048b73b300a0140280501601c00805002014028050160140082b00a0040280b016004028010160ac0580b0020040f85902607c0984904207c0990f0245b1ce80500a014028050560140280100a02c0280500a014008070020140080500a0041d80103e0041d80109207c0f8010a2000b531900a0140280501601c0280500a014008050020ec0083b00207c0084301607c00851000b991e = true := by decide +kernel
theorem c456 : R 456 4 0x2ed00a01c882eb2be284022df15e0145080b00e00179801142281578af07634c5681f15a07c5684915a079228511585e18180700a019782ee5d8ba40f81f07607c2481f0a05d0a591101602c0580b01602c0580b01602c06a2f4628c4068df01aa0c0681f01a1440617244cbac0380700cba40580b01601c0380701607c0583b03e07c0584901607c058510145c113 = true := by decide +kernel
theorem c460 : R 460 4 0x80300a0140280110e004ba80103e0044380b03e0054280139c6340280b00a014008050025d40097500221c008d301a23c008510005f8dc80a5ecbd4062e903e1640f84903e07c2817c23e0140f83b03e07c2481f0a05e863 = true := by decide +kernel
theorem c464 : R 464 4 0x100a0140280b00a0140280500a02c0580100a004028050021640081f0021240081f01a07c009550006294a80504a0140280501601c008050560040280500a02c158050020ac028010560140580b0020140080b05602c05801002a1c2c81303e04c2481f03e04caa812310fd40080101600402801002004028010560040580b002004008070b201c0f8070920340f8070a20186e80703caac0280500a014008050160140280500a0040380100a004028050020ec0081f0020ec0084915a07c0085100061960 = true := by decide +kernel
theorem c468 : R 468 4 0x80500a014022f65e20040282b002014028050560340280100a0ac008050560340680100a0040682b01a034008010761640981f0261240f81f02632c091907be0141280500a0117a2ef0020141580100a0140282b01a014008050560040282b01a034008050020341580d01a0040083b0b204c0f81308607c0f81307e0497c3f500a0140280d00a0140280500a0040f8010760041d8010920540f8012aa004a41fb00a0140280500a0141580b00a0140080500207c00859002124008d302a07c008510006311e = true := by decide +kernel
theorem c472 : R 472 4 0x100a01c058070162840280500e0040380100e01c0380700e02c6980b03e2b40f80b09202c0f80b0a2028cb2ab00a0140280500a0140080500a0140280100e0040280500a0041d8010760040f80109202c0f801442000ca2ab00a0141580500a0140280100a0140280501601c0080500a0140083b0020ec0081f0021240581f002144001ca5820140280500a02c0380100a0040280500a02c0280100a0040280b016004028010160ac0580b0020041d85902607c0984904207c09851024649c3 = true := by decide +kernel
theorem c476 : R 476 4 0x801002004008130020043b80101a0840080700201c00801002004008870160040080100e03c008010120140380b00e004018070020140080101202c0480100600a058010020040980110e0340580700201c00807002004098010260340080700201c0080700201c1e80d04201c0e83d00204c0380f07a0040980701a04c0680d01a0340381300e01c0780702601c0e81c9ce004008010920044380d01601c0080700201c0f801076004098010260340080700201c008070260040b80d0420341080707a0040980701a04c0680d01a0840682100e01c0381300e04c0381302624a7380500a0ac0280500a0140080500a02c0380100a014008050020ec0083b00207c002c701607c0085100066155 = true := by decide +kernel
theorem c480 : R 480 4 0x801002004008130020044380d016004038210020240380f006004088010020040080100e024018010220040080900601c0580700200c0380100a00400809006024018030051340380700e01c4380d00e0040380501605c0080700e01c0380100e04c028090160340580700e02c038070160f4008070260040380701a0340280900e01c0380501201c0380700e0723c801002004008130020044380d01601c0080100e03c018010220040080100e004018010220040080900a01c0580700200c0380100a0040080901602400803004fd4038070160040380f00e01c0280900e0040580d01601c0380b00e0040380100e21c0380501201c068065f60140480700e01c0380700e071b8 = true := by decide +kernel
theorem c484 : R 484 4 0x20040080100204c0080110e034058070020040380100201c0f8050020ac0080110e0040380100a0041d8010020040280b01601c0080101602c00801002004203f50020040080100e0240180102200400809006004008130020017e80701601c008070020240380f00a0040b80701a01c0080300e004028010020240180900600c0140b0020040680b00e004008070260040480701e00c0081100200403809006004088010020240180701601c0080300e004028010020240180900600c013b315a0040580102601c0591b00e02c0380b0120340d803002044058070160340680900602c1b80b2860240180b01602c0580301602c0580b01602c048030160dc0480300600a26 = true := by decide +kernel
theorem c488 : R 488 4 0x8010020040080d01601c0080700201c0f8010560040080d00201c0080700201c0980102e034068070260b4008070260040b80f00e0340980d01a0341080102e01c0980700e04c0980702601c098751253f40280500a014058070020140080500a004028010760041d80103e0042480b03e004288003dc94c008010020044380d0020040480701e0140080100204c0080101200c008010260040081301a0340380100e0040280102201c068070020040380100a004008090060240180100118c0080101a02c0380100201c0780100201c00803002044008010120140380b00e004018070020140080101202c048010060098c = true := by decide +kernel
theorem c492 : R 492 4 0x100a0140280501601c0080500a0040280500a014008050020ec0083b00208c0084901654c0083f0007414a80500a0140280b00e0040280100a0140280b00a0040280100a02c0580100a0040582b0161ac058010025942c8132ca04c248212ca04c1f81239ce74008010020040680b00e0040380100e07c0082b0020040680100e0040380100e04c0081701a0340380103601c0983d00e0340980d01a034108270760040b80700e01c0981300e04c0381294a0140280300a0440280b00e0140082b00a014008050020ec0083b00207c0088701607c008510007313f = true := by decide +kernel
theorem c496 : R 496 4 0x40280500a0040280500a0ac0280500201c008050020140280109a0041d80103e0042480b03e004288003b0aac5080500607c1d81f03e50c0f83e3ac3cc0280500a014058070020140080500a02c008050020ec0083b00208c0084901654c00851000751348a100a00c0281100e0040380700201c0580701601c0380701607c0583b15e07c0591b01607c0583f01474955 = true := by decide +kernel
theorem c500 : R 500 4 0x8050060140580500a0140280100a0042c80130e004438015120344780107e000f22110020240080b00200400801002004008070b201cc380710e0344780707e018f880727889c0280500a014058070020140280100a0140280b00a004028010760041d8010460042480b09e004288003b4aac008010020040680b00e0040380100e07c0082b0020040780d00201c0080700201c0982701a0340380100e04c1e80701a04c0680d01a0840081700e01c0381300e04c0381300e04a3c = true := by decide +kernel
theorem c504 : R 504 4 0x40280500a00c0280100a01401805022014008070020140280100a00c018050021340083b00208c002fd01613c0083f0007b18c80500a0140580500a0140280505602c0580100a004028050021640081f0021240081f01a07c008510003295580500a0140280b00e0040280100a0140280b00a004028010560140580b0020140080b05602c0580100283c2c81303e04c2482103e04c288123d4e740280500a0140080500a0040380100a0040280500234c008230020ec0084901a13c0085100079934 = true := by decide +kernel
theorem c508 : R 508 4 0x10020040080101a02c0380100e0040381b0020440080101a0040380100e0040380f0020440680d00e0040380102e04c0380f07a1940081100e0340980d01a0640681b01a0440380700e03c0381900e06c0d5130020040080101a02c0380100e0040381b0020440080101a0040380100e0040380f0020440380d00e0040980703a0040980701e0f40081700e0340980d01a0340d80d03201c0880700e03c0381900e0740e51300e01c0680701201c0280b02e0040380900e03c0380900201c0280100e03c0380a16201c0680900a0240280700e0240380700a01c07801012041ce80300a0440180500a0040180300600c0180300a004028050021340084500208c0025f01613c0083f00226155 = true := by decide +kernel
theorem c512 : R 512 4 0x200c0180300a00c018030060140280100a0140280108a004268010460042480b09e0041f8011309a40180302200c018030060240180300600c0180302200c018030121c40180859a00c0480908a024118090460242d8090460241f1ff084d6c0180502200c0280500200c0180300a00c01803006014028050021340084500208c0084901613c0083f002261608010020040080d01601c0080700201c078010220040080d00201c0080700201c0780102201c0682100e0040381d00204c0380f07a0040b80701a04c0681901a0340d80d03201c0380701e01c0c80703a07289 = true := by decide +kernel
theorem c516 : R 516 4 0x20240480901202404809012024048010120240480300a1640294f00a1240288f00a0fc0384300a8413f80901237404809012024048070120240281b00602408809010c0404803012024018090120116880900a0b40180900a024018090060240137100e0198080701201c0280b02e0040380700601c0280100e04c0380b0020196780701201c09807014bfc0480700a0240280900a0240380900a0240280701e0040481084203c0781b05a0b4072ff01e0940781b01e0b40782501e0940786505a06c3282b0360940d825062094168250260796b = true := by decide +kernel
theorem c520 : R 520 4 0x100a0140280500a0240280500205c0480500a014028050120140780500201c0280900a03c0280900a014798050120140182b01201c028010820240280100e01c028050360240481c8f200c028110060140280900600c0180500600c0180300a0140084d002114008230021240584f0020fc0089855600c0180300600c0480300600c0180300600c0180900600c018085a600c0480908a024118090460242d8090460247e201084c64888091de024418951be1bc1f8d1230c0084 = true := by decide +kernel
theorem c524 : R 524 4 0x10120240480901202404809012024018090220040480301204404809006024018051b60146d80521a0149b80507e01c708051b4cbc0180300600c0180302200c0180300600c0180302200c018030060040180300600c08803006044018010020240488301208c0485b01213c043030120fc038427ea004008010020340580700201c00807036004088010020340080700201c0e80100e03c0081100e0340380100e0740081300e03c0081700e0340980d01a0340d80d03201c0e84100e01c0780703204c0381d0394a40480916e024048090120240780900a0240480503600c04811012024048050120140d803012024048090120116a809006024048f300a0240282d0060140480504600a10 = true := by decide +kernel
theorem c528 : R 528 4 0x20040030b00200c008090060040880100200404803002044028005ba024018010220040480301200c0385900e08c0384904623c0383f00e10c0330e76600c0181100600c0130d00600c0180300600c0480300600c0130b00600c012db006024048450121140489501216c0486f0120f9038d06b600c0130900600c018030060440180100600c0180260e00c018025b200c048091b60246d8091b6024868090de0241f2051c0c640080060e004008030020040080101200c0081100a0016b8090060040880101200c0480300e36c038db00e4346d93700e0fc038e100cc11b8 = true := by decide +kernel
theorem c532 : R 532 4 0x4008010020040680b00e0040380100e03c008110020040680100e0040380102201c0780102201c0680700201c0081702601c0783d0ca0040880701a04c0680d01a06c0081900e01c0380f00e0640380f01d44c0180502200c0280900600c0180500600c0180300a0140084d002114008230021240584f0020fc0089852a024048090120240480901201c04805036024088090120241880901202402801022014078090220240480901201c0081300a03c0b865012064048090620140681100a06c0481100e0240280f0120640380f04d4a4018030060098680900600c018030060d9882df0060095a803006024048090121340489501216c0486f0120fc048b64161098c = true := by decide +kernel
theorem c536 : R 536 4 0x4018030060140180300600c01805012014028050020ec0083b00208c0084901613c008510022293480901202404809012024048010120040480900a53c0285900a1240286f00a0fc0384300a131298010020040080d01601c0080700201c078010220040081301a0040380100e0740080701e0040880701a01c0080703a0040980701e0f40081700e0340980d01a0340d80d03201c0380701e01c0c80703a0728980300a0440180500a004018030060140180300600c028050021340084500208c0084901613c0083f00226155 = true := by decide +kernel
theorem c540 : R 540 4 0x809012024048030120240480900200c04811002024048051b60146d80521a0149b80507e01c70805098a540480901202401809012024048090060240880101200c0481101202401809006014418050460142d80509e014ea8070860141132f0120240480900a02404809012004048030120440480900602401805106014118050b60142780551601c21805044b5c018030060140180300600c018030060140480500a014028050025440095100208c0084901613c0092100222960 = true := by decide +kernel
theorem c544 : R 544 4 0x10020040080101a02c0380100e00408807036004088010020340080700201c0080701e0040880701a01c00807002084102e500e03c108650020440380d0420340680d0360340c80700e0640380f00e0640380f01d4fc04801012024008010020040080100201c2c80729e01c2480d11e01c1f80643601c26227012024048090060240480901202401809022004048030120440480900602401805106014118050b6014278051c601c21805044cbc048092220240480901257c0495f0120240280500a1cc0288300a16c0286f00a0fc888d100a13134 = true := by decide +kernel
theorem c548 : R 548 4 0x100600c1b803004c598a803004c4c0180300600c018025d200c04809046024278090460242d8091620241f221084b5c008010020040680b00e0040381900201c0d8010220040080d00201c0080700201c0780102201c0680700201c0e80102601c0780102e01c0681301a0340681b01a0640381d00e01c0780703201c0e81c9fa00c028110060140080300600c0280300601401811006014028050021340084500208c0085b01613c0083f0022616b8010020040080d01601c018010220040301b002004008070060240180102202401805000b9c0480701e00c0080900600c04803012021ad = true := by decide +kernel
theorem c552 : R 552 4 0x40180263600c0180300600c048030060098b80301200c018025e200c04809046024228090460242d80904602471227084c098c809004c54048025de00c0482308a08c2d82307e1098e17700600c01802634c64018030060098980301200c018705da00c04809046024228090460242d80904602490225084b5c0180262600c018370060240180301200c018030e0bac018090121340482301213c0485b0124140483e44610960 = true := by decide +kernel
theorem c556 : R 556 4 0x3150060097a803006014048030b208c2488f0460fc2131e2ee00c018030060240180306e00c0180300600c0480300600c042f30060240484d01208c04823012504048230121e91484260600c388110061c43895f0e200c1b8030061c43880302200c3880302200988807012284388af1de134778231de08c7785b1de0892483f15a261c380901202404809012024048050020440281b012044048090120240480900e0240280f01204404809012024038010260140782b0ca0240880901206c0280d0220140d80903201c0480501e0240c80701e06289 = true := by decide +kernel
theorem c560 : R 560 4 0x80300a0440180500200c0180300a00c01803006014028050021340084500208c0084901613c0083f002261558010020340580700201c01801022004031070020040380301200c0081101200c028011460240380f0060040480301200c0480865e004008010020340580700201c0081100e06c008110020040680100e0040380100e03c0081100e0340380100e0040b81300e03c1e8650020440380d0260340680d0360340c80700e01c0780703201c0780ea2600c01803004c5c0180300600c0180300600c01803004bdc0180300600c0480501220c0482301216c0484f01208c048e245610997 = true := by decide +kernel
theorem c564 : R 564 4 0x80300600c0180300600c0180900a00c0180300600c0180900a00c018030060040282b00600c1b8090060240181b0b204c0f81b09206c0f81b07e04c213c90021dc00801000c798e80700204c0380102201c0d8010220040081302a0040380102601c0081102601c0783d0020440381500e0040380102e0497c80701e0f43280103201c0a81302a0540a81b02a0640380700e03c0381900e03c075c3006014028050060340280500a00c028050028cc009510025440084902a8cc009210025211e80100200400a8d01a02c0380100e0640080701e004088010020340080700201c0080701e0040880701a01c0080703a0040980701e0f40081700e0340980d01a0340d80d03201c0380701e01c0c80703a07289 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (cs c28)))) (appendSafe (appendSafe (appendSafe (cs c32) (cs c36)) (appendSafe (cs c40) (cs c44))) (appendSafe (appendSafe (cs c48) (cs c52)) (appendSafe (cs c56) (appendSafe (cs c60) (cs c64)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c68) (cs c72)) (appendSafe (cs c76) (cs c80))) (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (appendSafe (cs c96) (cs c100))))) (appendSafe (appendSafe (appendSafe (cs c104) (cs c108)) (appendSafe (cs c112) (cs c116))) (appendSafe (appendSafe (cs c120) (cs c124)) (appendSafe (cs c128) (appendSafe (cs c132) (cs c136))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c140) (cs c144)) (appendSafe (cs c148) (cs c152))) (appendSafe (appendSafe (cs c156) (cs c160)) (appendSafe (cs c164) (appendSafe (cs c168) (cs c172))))) (appendSafe (appendSafe (appendSafe (cs c176) (cs c180)) (appendSafe (cs c184) (cs c188))) (appendSafe (appendSafe (cs c192) (cs c196)) (appendSafe (cs c200) (appendSafe (cs c204) (cs c208)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c212) (cs c216)) (appendSafe (cs c220) (cs c224))) (appendSafe (appendSafe (cs c228) (cs c232)) (appendSafe (cs c236) (appendSafe (cs c240) (cs c244))))) (appendSafe (appendSafe (appendSafe (cs c248) (cs c252)) (appendSafe (cs c256) (cs c260))) (appendSafe (appendSafe (cs c264) (cs c268)) (appendSafe (cs c272) (appendSafe (cs c276) (cs c280)))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c284) (cs c288)) (appendSafe (cs c292) (cs c296))) (appendSafe (appendSafe (cs c300) (cs c304)) (appendSafe (cs c308) (cs c312)))) (appendSafe (appendSafe (appendSafe (cs c316) (cs c320)) (appendSafe (cs c324) (cs c328))) (appendSafe (appendSafe (cs c332) (cs c336)) (appendSafe (cs c340) (appendSafe (cs c344) (cs c348)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c352) (cs c356)) (appendSafe (cs c360) (cs c364))) (appendSafe (appendSafe (cs c368) (cs c372)) (appendSafe (cs c376) (appendSafe (cs c380) (cs c384))))) (appendSafe (appendSafe (appendSafe (cs c388) (cs c392)) (appendSafe (cs c396) (cs c400))) (appendSafe (appendSafe (cs c404) (cs c408)) (appendSafe (cs c412) (appendSafe (cs c416) (cs c420))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c424) (cs c428)) (appendSafe (cs c432) (cs c436))) (appendSafe (appendSafe (cs c440) (cs c444)) (appendSafe (cs c448) (appendSafe (cs c452) (cs c456))))) (appendSafe (appendSafe (appendSafe (cs c460) (cs c464)) (appendSafe (cs c468) (cs c472))) (appendSafe (appendSafe (cs c476) (cs c480)) (appendSafe (cs c484) (appendSafe (cs c488) (cs c492)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c496) (cs c500)) (appendSafe (cs c504) (cs c508))) (appendSafe (appendSafe (cs c512) (cs c516)) (appendSafe (cs c520) (appendSafe (cs c524) (cs c528))))) (appendSafe (appendSafe (appendSafe (cs c532) (cs c536)) (appendSafe (cs c540) (cs c544))) (appendSafe (appendSafe (cs c548) (cs c552)) (appendSafe (cs c556) (appendSafe (cs c560) (cs c564)))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 4 0x209c0982703209c0c827086064458270320c00e8630c609c0c8630a618c258630c61741782704e09c298270be09c138280360bc1385f04e17c138270be0c4138290be0e41485f04e17a4780700e01c0381501a02c0380b08601c0780a03201c0780b0520180b82802a01c0381500e02c0380b05a01c0780b04a01c0780b05201c1782802602c0a80b00e02c1680705e0a00880b04a1fc3c80705e02c1480705e02c0a82902a0d40a83102a0d40a8310160a40a83505003c0582d0520e4058290160a4148610160a41485effe03c0780f01e0c40d82d01c0340782507203c2283938a03c0785d01e0b40782501e0941c80f0960e52a82d0620b40782505c02c1283901e12c168310720d4188250720c42f839402094538290be0a42f85ea2601c0380700e0540680a01201c1080b00e02c1380711602c1880708a01c0381500e02c1482e00e01c1780b05201c0586300e0bc0585d00e0bc058150160a43f00500e0bc0580705e02c1480705e0a00180b0521f80080705e0541a81506a02c0a82902a09c0a82702a0c40a8270160a4148530160a40582705217c05829052183ff = true := by decide +kernel
theorem c4 : R 4 4 0x20540a81501a0541a80d02a0340a83101a22c0a81701a1140a8290180fc1a03d02a15c0a80d0ae15c2b85d0ae6fc2b8670ae1140a8350ae0bc0a81502a0540a83502a0d41a03b02a0d41a03902a0d40a82902a0d40a81506a054188350c20541a81506a0d43081506a0541881506a054188150520541a81506a0d42f7bd02a0540a80d0280dc0681302a0301a81501a0541380d1160541880d1ca0542b85705e0341781506a0342b8570ae18c2b8f90ae1742b82302a0bc1a03302a0bc0a81506a0540a81504e0541a834062054188350c20541a8150520541a81506a0d42f81502a0d40a83502a09c1a85f02a0d41a86102a09c0a82702a0c40a826fd201c0380700e0540680b00e02c2180703a02c1480605e02c1180701e01c0381500e02c148070160dc0381d0160a40382f0160940380f0160540580705e02c1b80705e0a01680b05201c1782805602c1287f0f201c1780b02a0a40a83502a09c0582902a0d41402902a0d40a8310160a414853016094148a70160a40582905217bff80700e01c0381501a0281380604a02c0380b04e0181180b06201c2280700e0540380b05201c1780b00e02c3180705e02c2e80705e02c0a80b05201c1780b00e02c1480705e0a01080b0521f80f80705e0541a81506a02c0a82902a09c0a82702a0c40a8270160a4148390160a4148530160a40582705217bbd = true := by decide +kernel
theorem c8 : R 8 4 0x102a0540a80d0282040607f02a0d40607d02a0340a82701a0640a83101a0640a8570ac1ec0682f02a0d40682f0ac1e42b8570c615c318570ba15c3181505e0541a8150520541a81502a0541381506a0d03b8150620d43081506a0541a835086054138350be0541a8340ea054138350be0541a82902a09c1a85f02a09c1a85f02a0c41a86102a09c1a85f02a09c0a82702a0c40a8272901cc0982e0e01b8368280d41a440067114194340632560bc1706105e0a02f82f05214c1784b0520e41784b0520d41482f05214c1705c0b4164148380ac1541786906a2041a85f06814c1a85f05214c1485f0520e41485ead60540a81501a0540605102a0340a82701a22c0a83501813c0a81701a1140a85702a0d4068570ae15c318571f20541485705e15c3385708a0540a83502a0540a83502a0d41a04d02a0a40a82f06812c0a8350681240a83502a0541a81506a0d42f81502e0d46081506a0541a81504e0541481506a0541a8150620541a8350bdfa40a81502a0340a0470181140a83501a0540681504e0344c815062034228150ae1582180d05e054068570ae15c3185713215c2e8570460541781506a0540a81502a0541381506a0d0208150620d43081506a0541481506a0541a8350c20540a83502a0d41a85f02a0d40a82706a17c0a82702a09c0a83102a09bc8 = true := by decide +kernel
theorem c12 : R 12 4 0x6383d0683143f0c21821085f88a1782e85c0b70fc2d0598350521fc1487f0860a41c87e1620a41c87f0502bc3f8340ae0d4218350c20d01c8350c21fc1a0ad0fe25c3f01b0fe1e43f0010fe1f8558281502985253e146194300a112c2784e09b0f02604b86107225c1c0950721e41c09312e1802a0490c21e4300910f007c3c89611c2340f08a63200400800112004098010020540680700201c2180111601c1180108a0041780105e0040081500201c0080705e0043380705e0043381506a004178070520041780705e0a42980702a01c0080705e0043382e10e01c1782907201c0a82f02a0d40a83502a0d40a83500e0bc0382f00e0bc0382ee4601c0380700e0540680b00e02c1480610a02c1380703a02c1880703a01c0381500e02c0380b05201c1780b06e01c0e80b05a01c0e80b02a02c0380b05201c1780b06e01c1782810602c1687f12e01c1781506a0a40a82702a09c0a83102a09c0583701609c0582d01609c0583705214c0582705217c0582d0520e40582705217bff = true := by decide +kernel
theorem c16 : R 16 4 0x127024490918342420a08f11c2344608b11503c44c1d82f05e0d41782905e0a08882e21e0a08682f03e0d41a82905e0a04610a2120a41a05b0681341a04106a0ec1a81f0500b41402105002c1481e9cc418821022003f87e0fa1f03d87a0f21e03b8760ea1d0398720e21c03786e0a6116108410760b00e818010004b040380700e0a4030db02a0340580701610c0380f0143640380f0160a4030d70503540382900e0a40a80701601c0582900e03c0582900e03c0582900e0bc140d30161fc0a8350161fc038290160b43f89700e0bc140a700e0bc148390160541481506a0541881506a0541880b0520541a8281a202c1680b05202c1280b05202c1480b0520a06780705e0b8668af01e03c0783901c32c1881b05a0386480f04a0e40784507271c0783901e0e41880f05a03c1480f04a0e40784b072964168970621841689701e0e41287905e1e04608b05a0c41c8350620941c8310be0e5018250520941c82d0a60e52b82f0461e302 = true := by decide +kernel
theorem c20 : R 20 4 0x801002004178002ae0040081501a01c0080704e004088070620040880105e004178010020540080700201c0e80102201c0780102201c1481506a01c0e8290a60041382f0be01c078290720041382f0be01c0a80705e0a40381d00219c1712900e03c1483900219c0381505e0541381504e0541881504e01c0e82f09601c1380701e01c1382f0be1b40380700e01c0a80d01601c0584300e0740582900c5540582300e03c0380702a01c058070160a40381d0160a40382f0160a40380f0160540580700e0bc141490160943f87900e0bc058150520541a81504e02c1481506a0541a81506202c1b80b05202c1480b05202c1280b05201c1782f045c8c0080100054c001510020bc0014f02a0340380100c5340014b00e08c008450020bc0082f0020bc0082f02a0040380100e0bc0086700e0bc0086702a0d40a83500e0a40082f00e0bc1483900e0a40a83500e0a40082f00e0bc1414900e0bc1408d00219c1782300e0541781506a0541a81506a0541a80705e01c1780705e01c177fe28e058a284228622c3314027c4f41a13b05c4e09b1350ce12c3384b0cc4cc3313106a19c1786705e19c1a85f06a17c178530ce17c178790720b89783425a0b8958662520bc3c0a61161984382f0681741a83505e0baaa = true := by decide +kernel
theorem c24 : R 24 4 0x8002d600409801002004008562d201c00807086004458070460042280105e0b8b380105e15c1a80105e01c1480105e01c178290a60040082f0ae0040380105e01c178010220bc2580705e0a41c8070ae01c0080703a0043382e1ca01c07829072004338070ae0bc2b8430ae4a42b8450ae08c0381d00e0bc0380f00e0bbe980700e01c0381501a02c148062ca02c0380b04e01c0e80b06201c0e80700e0540380b05201c1780b00e02c3180703a02c2e80703a0543f83501601c0583700e0bc1412f0160b43f89700e0bc058150520541381504e0541881504e02c1480705e02c1b8290a601c1782e2c602c1682907201c1782f04602c1b80b04e02c1680b04e0540a81502a0d40616102a0340a83501a0540681504e0340c8150620340c81506a034178150ae054068570ae15c318570c615c2e8570c60541481506a0541a829086054138350be0541a8342be0541382f0be0543f83502a0540a82702a0d41a12d02a0c41a86102a0d40a81506a054138350be05413815062054138350be0541381504e0541881504e20c0380700e01c0a80d01601c0582900c5740582700e0740583100e0740380702a01c058070160a40382f0160dc0381d0160b40381d0160540382f05202c1b80705e0a09580b05a1fc4b80705e02c0a8290160a40a83505056c0a82702a09c0a83102a09c0583701609c0582d01609c0583705214c058290505640582d0520e40582905208c20 = true := by decide +kernel
theorem c28 : R 28 4 0x201c0380700e158c580b00e02c2180703a02c1480631202c1180701e01c038290ae01c0580705201c178290a602c1287f0f201c1780b0ae02c0380b05201c1782822202c1480705e0a0c380b0521f84a80705e02c2b8290ae18c2b8630160a42b8350ae19c2b85d0160dc058630160a4058290160940585d00e0bc1784afa6000c28123060040980100204c008010ac6040380100e3e40089900e08c008450020bc0082f0ae0bc1a17f0020bc0382f0505f40082f00e0bc148390020042b80100e0a40080705e0a42980705e0040882f09601c2b80700201c0e8010ce0b88780701e0a41c8010ce01c2b82f0ae3e42b8990ae1142b82300e0740382f00e03c0382f05601c0383d00e01c2b17b01601c0584300e03c0517900e03c0517700c5d4038070ae01c0587f00e02c1687f12e01c1780705e0a41c80b0ae02c0380b05201c178281ce02c1487e16201c1780b05201c1780b0ae0a42b85d0ae1742b8670ae1742b8350ac5cc0582d01617405825016174058290160a40382f05e12bd380f01c5c40780f0b85bc1680e2da03c1282301e1140780f0ba1741689701e0943c82f0961742e82d01e0a41710d04a0e40784b05a1741c8670ba19c3085d0460942e8250720b42982f09612a5d = true := by decide +kernel
theorem c32 : R 32 4 0x6840a81501a0541a80d02a0a40619f02a0340a82701a22c0a83101a1140a8570ae0bc148570ae15c318570c615c2e8570c60540a8150520541a81502a0541381506a0d0778150620d43081506a0540a83502a09c1a85f02a18c0a83102a18c1a82302a0a40a83502a09c1485302a0d41a89902a0c41a86102a0d41782302a18c0a82702a1740a827106000ce801026004008010020340580700201c0c80111601c0d80108a0041780105e01c1480105e01c318290860040882f09601c2e8283360040882f0960040085705e0a40380100e18c0081100e1740081100e0340380100e0740086705c3b40380f0520e40086700e0341780d0c60340c80d0ba0340c80703a01c0c80701e01c0c81500e01c038070ac6640582900e02c1480632e0a0ca80b08601c0e80b04601c0e80700e0a42b80700e0bc1480b06e01c0e8290a602c1687f12e01c0e80b0ae02c0380b05201c1780b06e01c178281d602c1687f12e01c1780b0ac1e41405f0160a42b83505064c2b8630ae18c2b85d0ae18c0583705214c058630160b40586305208c0583705214c058290506440582d0520e40582905208cba80031e0040980100204c008010ac6340380100e10c0081100e08c008110020bc0082f0ae0d40082f00e074148530020441784b00e03c148390020441784b0020042b80100e0bc1480703a0a42980102201c078010220bc258070ae01c0080703a0043382e1d201c07829072004338070ae0bc2b8630ae18c2b85d0ae18c0381d00e18c0380f00e18c41 = true := by decide +kernel
theorem c36 : R 36 4 0x201c0380700e0540680b00e02c181cf08601c458071c86b47280700e0540380b00e02c218071f2028bc807046028bb80705e02c0a80b00e02c2180626c4507b80a1b02f05d80704602c1480639a02c0a06502a0c40a83102a05c0a8310160a40a1ca39071c058430160c4050190160c405829014714031c311622bd380105e004098003820b8df801026030de83437600409807052004108070846e42180036e0040080036a034051b300e000d8807086004081af11601c721ad1ca0040080d00201c0080703a0047c80701e0042280701a01c0080703a0009a1121ea01c070b816e0042280701818c0684301a4a40684501a3940381d00c0740380f00e114158010020040080105e000d581501a01c0080704e004088070620040880105e0bc0a80100e0040381d0020440380f0020440381500e0040381d00219c1713300e03c1483900219c0382902a0d4038290020bc0381d05214c0086705c6a40380f0520e40086705e08c0381505e0541381504e0541881504e01c0e8070c601c078070c6054001a700204c008010260040085634a01c00807086004088070460040885706a004178070520041780705e0a4218010220bc2580705e0a0d18010220bc2580105e0bc2b80100e0a40080703a0a42980102201c078010220bc258070ae01c0080703a0043382e26201c07829072004338070ae0bc2b8630ae18c2b85d0ae18c0381d00e18c0380f00e18c4c = true := by decide +kernel
theorem c40 : R 40 4 0x80700e01c0381501a01c0987501609c0381d0160c40381d00e01c0a8070160a40380b05201c178283ea02c1b80703a02c1680703a02c0a80b00e02c1480705e02c1b80705e0a07d80b05a1fc4b80705e02c0a8290160a40a8350507cc0a82702a09c0a83102a09c0583701609c0582d01609c0583705214c058290507c40582d0520e405829052114418003de0040980105e000ab80d06a0283f8070860d421801020094458063d87a8f48010220847d80100204c0080101a02c038130ea01c0c1e11c200408807036004081b138a0040080d00201c0080703a0040880701e0040880701a01c0080703a0009c11e1f201c070c213e004118070181ac0681901a0640681b01a0640381d00e0640380f00e064418063ce01c038063ca054061e3016018f08071147444580b02c73c1180708a01c0381500e02c0380b08601c7c80b05201c171de3ba028b680704602c0a80b00e02c218062984708d80b05201c171da3b2028640c013a01c1180b0281a40a82702a09c0a83502a0d40a81702a0c40584301609c058290160d40500d0160c4038443ae114158003aa0040980105e000a880d06a028228070520001280704474c118010020040080d01601c0080711474445807046004081af08a0040080d00201c0080703a0044c80701e0041180701a01c0080703a000a511822e01c070be1360041180701819c0688b01a2640684501a08c0381d00c08c0380f00e08bbd = true := by decide +kernel
theorem c44 : R 44 4 0x801002004e482f02a0340380100e09c0081100e0c4008110020040082f0020bc1720f02a0040380100e0740081100e03c0081100e0540380100e0740086705c5040380f0520e40086700e0a40a83500e0a40082f00e0741485300219c1720d00e03c1483900219c1784500e0541781504e054138150620541380703a01c1380701e01c1384100082c0081301a0d40516100e0a40015700e10c14843002040a888b00c8210320500204409823002004009c905e0340580700201c0c1e508600408807036004081b538e0040080d00201c0080703a0040880701e0040880701a01c0080703a0009f14e27a01c070da196004118070181c40681901a0640681b01a0640381d00e0640380f00e064368144060540680c3ee0d40a80d02a09c0681902a0c40681902a15c0a83501a0541485705e15c2b8570c615c7c8570ba15c1181502a0d40a82902a0bc0a81502a09c0a8350683fc0a83106a1840a83502a0541a81504e05413835252054188350c2054138150520541a81504e0d42f81506a0bc4c8150620a41c81506a0d47281504e05413815062054138984007fc0581301a0bc0516101a0a40507f01a064148430160d82292901a068fe1fb0160dc098550187e40680b0187dc1a80d0160340c1e31a202c1b80d03602c1b1b308a030d280d014660c618b0846047c17a2dc5a41180d01a0340680d0320309d1201fa0340d0c41420341180d0181f4068180a210c0681901a06c0681806a08c0681901a0640681b01a06462 = true := by decide +kernel
theorem c48 : R 48 4 0x4208410821040b82a44e1043a8a70820fc3a841082104338410ea1043a8a708226c3a8a70820940b87505c8943a8a708226c539830ea1044d83502e1d4538170c229c3d8130a61041485304a0e41283907144c0e81d03a0741381906e0741b82325e08c0e8544460740e81d0c60741b81d06e14c4e22103a12c1681d06e09c1b81d06e14c0e84b05a0b90f83704e14c1385f13a1140e84b06a09c168390720b41c8290bd44c009490ee0040081501a01c0080704c79c2180102201c188010206dc228010006840080700201c0e80102201c078010220041780043a01c1480c43601c1480043201c0e8290a60044c21713201c071770460042282f08a01c0a80700201c0e80028c4988380701c3185180104601c0a07302a09c0a82702a0c40a82700e0740382700e03c038270da004178010260540983442a004098070260a10980102601c09829086004088130aa01c09828422004088130aa004a4877002001011f900e00409807086004088070460040880100204c0a80100e0040980703a004088130aa01c0783c2e20040880702a01c0080703a0040b81220a01c0783d0ca0040b80702a04c0a84302a4a40a84502a08c0381d00e04c0380f00e04c83 = true := by decide +kernel
theorem c52 : R 52 4 0x247024911218344820a48723f0a08f11d23903e04c1d82f05e0d4178290a20bc8782905e0a11b82f03e0d41a82846a0bc2882903e0b9198290a20d44222d10a0d41a8350748a41d82f03e0a1128290a20a40f82843d5540881102208c088550220441381903a0441881102212c0884b0220441381103a0440781104e12c2f84502212c0e84b0a60bc118110960741381d0960442580f0cc8c40e8270960c41380f13609a6880f01e03c078310360b41c80e45e05c078250d203c2a80f01e1740782d07203c4d82501e0941c80f0960b41882d07203c4d82505c8b41283901e12c1a83102e1842584504a29c1886102e184168529ce044088110220442581107e04c0881c45604473813056044088110960442581d0220742581113a04c088110960442581d0c48a40e84b0222740781703a14c318c102e0e46087b0ba3040889d02605a73 = true := by decide +kernel
theorem c56 : R 56 4 0x40480f01203c0480f01203c0483101206c0480f05a0e40484701e0fc0280f04a08c0481101e154048090120240480901203c0484700e03c0b80501e024088090120240480901e02423805002014078090220240480901e024238050008ec0280f0120440480f01206c0787b00a0340281b0221140481100a1040383f00e08c0481d02a0140281100a0140280500a094088c500a1040082f00a014078111920140280500a014128050820040280104a0140780104a0140780500a01412805082004032390020940280f0020940280f00a0940281704a1ec0080500205c0e22b00a03c0081700a0c40087500a05c0280f0820fc0081700a0b40081700a0b3d380f01e1940780f0b89341683901c92c0782504603c2a80f01e1740782d12e03c4d8250f203c1685d05a03c1282e46e0941c80f0960b42e96307258c3385d0ce1840784b04a29c2e80f09626c1283905a14a898010020040780101e004178004920540680705e0041f80700201c1180102e0040780101e0041780105e0540080705e0043380700201c178010ce0541881506201c1782d072004338310c201c178170c20043380f09601c1481506a01c1782907e0043382f30601c3b82900e0bc1481f00219c1723100e0bc0a83505e1ec0a81502a0d43184500219c0382f00e0bc0382f00e0bc99 = true := by decide +kernel
theorem c60 : R 60 4 0x40480f01203c0483101206c0480f05a0e40484701e0fc0382901203c0280f04a08c0481101e1540480901203c078090120240780908e0140b80900a03c048110120240480901203c0484700a0240280f0120440480901203c0484700a0012480501e0240880901e0240d80f0f60140480503604422809022014208090360140d80903a0ac0425101203c0480f01206c0481b05a0e40482d0360fc0281701206c0281b02c93c0483701e154048090120240481b0620240d80905a0140b80900a06c04837012024048090120fc048fd00a0240224d01208c0480901206c0481b00a031208050360240c8090360240d81b0f60141580900a06c158450120640282b01206c0281b0120642080901e0240780901e024078090620240d80706a0240780501e0941180901203c048090120240480f05a324028170120140780902203c258090120240480901e02423805012014078090220240480901e024238050008fc0280f0120440480f01206c0722f00a0240281b0221140481100a1040481b00a06c0481cf4e0143380500a0140b80500a05c0281700a0ac0b83f00e03c0b80102e0bc118050360140280500a0141f8051fa02c0280104a01407817072001258050460140280502e0140b80b00c8f40082500a03c0b83900205c0283100a05c0281702e1ec0080500205c0283100205c0984500a0c40522700a05c0082502629c0283102e1840081701488c0081702e1840283105a14c83 = true := by decide +kernel
theorem c64 : R 64 4 0x80f01e03c078310360b40781701e0941c80f08a03c0783101e0b40782501e0941c80f0960b41882d07203c1c82505c98c0784b0720b41883902e0c41283906217c1ca5b04a29c188250720a1304d100e01c0382900e21c0a80d01601c0580701608c038130160940380f00e0a40382902a01c0580701601c0582900e0bc0582500e03c0587f02a0d40587f00e0a4058370fe5b40382900e0bc1425f0160541481502a0541a80705e02c1281506202c0580b05202c1480b04a02c1880b0520dc2972303a0740e85303a4941381906e0741b82325e08c0e8544ba0740e85303a14c1381d06e0741b85313896c0e84b0520741b96d04e17c1b96d03a14c1683912e0b44b82f0f09612b83704e14c1886113a1140e84b06a09c168390709541b85305a0a30280901e03c048090120240480f01211c0286701201407809022024048090120240780908e0140480501e0240880901e0240780905a0240d80901e0b41c80908e03d0280504a0012980501e0941180902203c258090120240780908e0140024700a03c0481101203c0483101e1ec0280900a0c408845012044028410120c40283101207415 = true := by decide +kernel
theorem c68 : R 68 4 0x80f01e1940780f0b89f41680e4f603c1282301e1540789d01e0e42e80f05a25c078250f203c1685d05a03c1282e4ce03c2583905a1741c8670ba19c3080f0960942e8250720b4298250720b4294d10020040080f00203c0082f0009e40a80d00e0040380100e08c0081700203c0080f0020bc0082f02a0040380100e0040382f00219c0a83102a0c40382d0020c40382f05208c0382902a0d4038290020bc038770526940381505e0540a81506a0043380700e01c1780705e01c1780705e1dc3c7224ee0493a85a4e64941a2710509b93626a4d207c0983b05e0e41783906a0bc1482f0520bc1426705e07c1a86106a1841489705e184148230920a41a26506a0d41a83b05e07c1482905098c1481f05208c1425934895aaa80f01e03c1c80f40e0c40d82d01e05c078250d203c2a80f07203c1c85d01e0b41c80f04a03c1283901e12c168970621841689701e0e41287905c9941a83102e1840784b04a0c41283905a14c1486905a14a89 = true := by decide +kernel
theorem c72 : R 72 4 0x40480f01203c0480f01e0e40480f01e6040483101206c0383501203c0280f0489fc0481101e1540480901e0240780901e0240480901e03c02817012014078090220240780901e024048090120140480501e0240880905a0240d80905a0240780504a0013780901203c0280900a06c0481100a0240280f01207403823012073f48050ce0140281700a0ac0b88700a0140b80500a05c0380f02e0040b82f0460140d80502e014b080500a0140280b00a0041280501e05c1c8004f60140d80502e0140b80502e0140b80b0b60193680104a04c3c80501e05c1c80500a05c0080500205c0283100205c028310160140082500a0c40081700a0c4058230149740081704a0e40283105a14c4180901e0240780901e03c1c80901e03c928090620240d80905a0240780501e0941180902203c2a8090120240780901e0240480901201c0781700a03c0481101203c0480f0120240480900a0040280f0120440482d01206c0482d01203c028250009ac0480901e014068050360240880500e0140780903a01c11809039ef40280500a094088c500a0940280500a0140082f00a014078111920141280504a0140280500a0040280104a0140780104a014078050560140b805056014128010ee0193480501e0949280500a0940080500205c0280f002094028310020140082500a0b40082500a0b40582300a0b40082500a0b39c = true := by decide +kernel
theorem c76 : R 76 4 0x106204c1881b06206c1881b02ca240b8230361142e85d06206c2e85d0ce0bc338390ba12c188310620c41482e50e05c1c8310be0c41886102e0c40b86106217c1485314e0c41885f0c20a4298529a20240780f01203c0480f0120240480900a19c0480501e0240880901e0240780901202404805012014078090220240780f0720240780e50a024168090360241680901e01412800506014078250460240880f096024168090620241680901e014128004ee0240480f00a024028310120440280900a03c0481d00e08c0481cfa60240780901e024188090360241680901e01c1480901e014078250460240480901e03c1c8090120240480502e0240280f0120440784b01203c0480f0120240480900a0240280f0120440482d01206c0482d01203c028250009e40480901e01404805036024088050120140780903a01c11809039ce40494b01203c0481b01e0e40482d03646c0482d01206c0281701206c0281b02ca040483701e1540480901206c0482d01206c188090120140b80900a06c0483701206c049610120240480900a0240227d0120dc0481b01206c0481b01206c0282b0189c4048090360141580900a06c0481900a0240281b01206406823012063f4 = true := by decide +kernel
theorem c80 : R 80 4 0x200c1380300600c0c803006064018030320240028f00600c01803006074018110321540180301200c018030060740181100600c0380051a00c0c80303200c0181901200c0181d0060640481b00e04c0380306220c1182306216c1884f06208c1883e04e10b2380302200c0880302200c0880303200c1b80300600c0180300600c0180903600c0180300600c018030120140180300600c0480451600c0181101200c0480301e1140784d01e08c0785b03613c0783e04a22a8980300200c008030060040381300600c0880100e09c0180100ca3c0180101200c0280300a014008030160040480900e1140384d00e08c0384901a13c0328900e0fc0302286e004008010020340580651a0014580700201c00801002034008070260040b80700201c0080d01a01c0980102e01c0980101a0840682100e0340980d01a01c098130761641481f0521241a81f050a1c148510500829f = true := by decide +kernel
theorem c84 : R 84 4 0x4008010020040680b00e0040329d00201c098005360040080d00201c0980100e0040381300205c0680d00e0040b80701a04c0682101a01c0980d0420494b80702604c1d85905207c1484906a23c142250500b414292aaa044088110220641b81d02206c088110220640881d02203c0881d0320740880f02ca640e8190aa06c0c80f0260ec2c83903e0e42486103e0e4c102b084f24088110220440c83703a0440d8110220441381103a1540880f0220740c81d02203c0b29703a0642a82103203c0c94d0b20e4a6839092184a68390f40a4213df01e03c0780f06206c1680e52a03c1282301e1540780f0ba03c1683901e0940782507203c2582d0620b40789b04a0b9498250721e14880f0960b41883906a0c40b8610961140784b04a0a42f83904a0e4538290c214aaa = true := by decide +kernel
theorem c88 : R 88 4 0x200c068190160340187102a00c0a81501a0840180302205406819006054018190060540a827006054058090060540a80302a054008151de1342b8230ae08c2b8df0ae08c2b8230ae0fc2b8989760340680d0160315180a5420341080b01a02c0680b02a0540a29f01605c0680b02a0540a81501a05c0682101a0840680d01a0340980d0420340682101a0841080d01a0ec2c81f03e0d46f83503e0d40f8350a20d02055500e01c0680701201c0280100e06c0380501201c078070120040080653a0140480701e01c0480703601c0680900a0240381b00601c0280700e03c0280501e01c03821016164058230161240a88f01489c0584301608c05294b0200c0880302200c0880302200c0c80306e00c0e8030220041080302200c0181100600c018030060740180103600c0180300600c0180301200c0180300600c0480453600c0181101200c0480101e1140784d01e08c0784903613c0783e05e10af7 = true := by decide +kernel
theorem c92 : R 92 4 0x80306e4515380302200c0880306e00c1b81d0aa00c1b80300600c0180306e00c0180301206c0180300600c018030060243880300600c01809014a840180306e0241680301200c0d8230361346e82303616c0d8230360f822928b2e00c0180300600c0183700600c0480b00600c0182700600c018030060240a8030060640180300600c0480d04200c0181900600c0c80903603404803062164a694d0621241894d0625341883f06a4a27380301600c0580501a05c0180306e02c0681900600c0180501a0640180b0160240180500602c0580301602c0280901a1140684d15a08c0684901a08c0682301a0fc0689886e00c0e80300600c01811004a940182700600c0180900600c0182700600c0e80300609c0481504e00c0880303200c018030060240a29f006064018190060740181901203c0a82100600c1380906200c0480308a1342e8950ba51c2e8230ba1bc2e83e08634323 = true := by decide +kernel
theorem c96 : R 96 4 0x80d01a0340580d014abc0680b01a02c06821014ab40a81501a0840581502a0540a80d0260540b80d01a0840680d01a0341080d0420840682101a0340980d0420ec2c83b0760d42483511e0d42883409a0d41d529022044088110320dc0e811034aac088110320440e8110620440c81903a044098165320740c8550360840781908a1341c81f07216c3084f0720f82584279200c01803004aa40180302200c0181900600c018270060540580300600c0180300600c018030060340180301a00c018030060240482301220c0482301237c0482301208c0483f02a4a24780302200c0180302200c0181900600c0880900a064018030060440181100600c0180301200c018110060440180300600c0480454600c0c80303200c0e8030220240d80502e00c0181d01200c0480301e20c0782301e16c0782306213c0783e08e10b0d = true := by decide +kernel
theorem c100 : R 100 4 0x8091ba0240480905a0240482d00a02416809012024048090120141580900a0b4158090120240480900a024028090120240580a55e0140482d0160240280906e0ac2782b08a08c1182b0b60ac1f0510860ac37529012024048090120240482d0120240480900a0240180901200c0480b01200c042ab012014048090060142280509a014398050920142780507e03445805088f7c0181100604401811006044018190060dc0181d0060440481b0060440180300600c0181900600c0180903600c0180300600c0180301200c0180300600c0480455a00c0181101202c0480301e1140784501e08c0785b03613c0783e09e10aec80901206c04809012024018090120240481b0120240481b0120240480900a0240180902a024018090220240081501200c0284d00a1140287300a16c0284f00a0fc2b8f900a11231 = true := by decide +kernel
theorem c104 : R 104 4 0x40280500a0440281100a05c022d501a02c008050020140281100a0440281700a05c0a80500205c0280100a0340c80d0320040e8050320040980d0420040980502e0041281301a084068010021a45f82f0d20b96982e4ca0d43482f0f60b82e5ee5a20a9672cc594b24092c6588b0c0b81658205c092bf02e04c0b82104204c0b82056a084098130da2fc3686c57a1f43686c45a2102d0586e20340680d016034052bb01a02c0680b01a06c0581101a0540a2b90160515b81502a0540a80f02a0440680d0420340680d01a084102b501a03c06811042154068190420340681901a03c068190d22fc3486906a1f41a86906a1ec1a881068acaf78090120240481b012024042b10120540480900a06c018090220240480901202401809012024048090060240880901a024018090220240180901200c0284500a20c0289500a16c0284f00a0fc0a84300a11289 = true := by decide +kernel
theorem c108 : R 108 4 0x809062024048090360240481b0120240d80102206c04809012024042d701201c0480501e0240881b0aa0240480901201c002c500a03c048110361540680900a06c0481900e0240280f0120640d85502e2fc3486902e1f40b86902e1e83488102e1a30d80302200c0880302200c0880303200c1b80303a00c0880300600c0180303200c018030020440d80300600c0180302200c0480500600c018030120116180b0160240080f08a03c8e80f0d203c3e81b0d203c3d0671155540181100600c018025be00c0181d004b740180301200c0180304e00c0881100609c0182701200c1380300600c0e80303200c01809028b040a2b900600c1381d0aa00c0c80901e054108090061a45f85d25a174a085d0d21743485d0f4184405ef022044088105b4b640e8110a8b5c088110221541381101e0442a81d04e0740880f02caf95b82701e04c348bf0721a41c87d0d21a41c8f20be201ce = true := by decide +kernel
theorem c112 : R 112 4 0x80302200c0880303200c1b80303a00c0880102600c0880300600c08811006064018030060240d80300600c018030060440180900600c01803006024022d501600c0480301e1140784501e1a407a070361a40787a0e2202b580304e00c0180303200c1b8185c200c0181901200c0c8030060096f80300607401811004b6c0180900600c018190060740181100600c0480c596034018190060740181901206c0681701200c188bf0d21a41887d0621a4188690621e837880bde00c1b2e45c600c0880302200c1b80b02600c1b80300600c0180306e061708030060240d80300600c01803004b640180900600c01803006024052c9014aec0180900606c3481b23a1a43481b0fa06c3481b0f41b4405550060440181100604401811006064018370020840181100600c0880300600c0c8030060440880903600c0180300600c018110060240180300600c018330120116380b0060240183701e11407a5d01e1a40787d0361a40722e0d6202d6 = true := by decide +kernel
theorem c116 : R 116 4 0x40180300600c012fd00600c0e8025f600c0182701200c0180304e00c0181100609c0181101200c1380300600c0e80304e00c01809028bc40a2ed00600c0c81d00609c0480f00609c0481508a1342e8950ba51c2e8230ba08c2e8f20f210aec80d01a0340580c5f20297b80d0420297a80d0160340581502a0517980b02e0341080b02e0517881502a0540682101a0840682101a0840680d01a084102eb01a084068210260341080d0420340683b0b207c0f8350920d40f83503e0d4428340ed8140680d01a02c0680a5de0340580d0160340d80b0220340a80d04202c0a2ed02a0540a81501e0540880d01a0840680d01a034108205d60340780d0220842a80d01a0840680d0320840681b01a0641085501a0340c80d01e0340c8450b208c118350920d4478350f60d4218345d1b2c0181102200c0180304e00c018030120c40180300600c088030060440180900600c0880302200c0e80306e00c0e803022024078045ce00c01803006024022d101a00c0480301e4740786901e1a40787d0621a40787a0e6202c0 = true := by decide +kernel
theorem c120 : R 120 4 0x200c1380300600c0c8030060dc0c30100600c0c8090060640180300604401811006064018025fa00c048030060440181100600c0c803006024062f9006064018190321540181d0060640481b01a05c018030320240181901200c1888304608c1885b06208c1884f0623f040842d9600c1b91460a00c0880302200c1b80b02600c1b80300600c0180306e00c0180301206c0180300600c018030060240180300600c01809014bdc0180306e0241680301200c0d8230361346e82303616c0d8230360f83f842ad60098180302200c0880306e00c1b8190aa00c1b80306e0740183701206c0183700600c018030060dc0c30100600c0180903600c0180300600c012fb0060240180300600c01809014bd4052ef0060240181b04606c8c82304606c2d81b04606c3d07d0858c40181d00600c018030220097f80304e00c0180301200c0180304e00c0181103a00c0182701200c1380302200c0c80300600c01809028bcc0181900609c0c8550060740181901203c0a82100600c1380906200c0480308a1342e8950ba51c2e8230ba1bc2e83e0f610b44 = true := by decide +kernel
theorem c124 : R 124 4 0x100a01402327008c940280501a02c008050020140281700a05c0280501a014008050020140682101a0840680d00205c0980101a05c0680d00205c0083b0b20bc0f82e6460b98683503e0bc2882e1b93999081263e1218e887068c6c1431862cc518981e6220ec1784905e50c1a82f0520bc1482f050c3c1781f06a1241a91b0521241730d0520d15e83506a0d41d83503e0a4148286160a40f8284b0c212b4e70060440181100604401811006064018370060740181101206c0181100600c0880300600c0c8030060440180903600c0180300600c0180301200c0180300600c0480460e00c0181101200c0480301e1140784501e08c0785b03613c0783e10a10b028010020040080d01601c00807026001838070020040080d00201c008070260040b8070020340680700201c0980102e0341081301a0340380700e04c038130760ec1483b05237c1a88f0521441483b05020a89 = true := by decide +kernel
theorem c128 : R 128 4 0x2011a082a67e0141580500a0ac02805028cf4008050020140281700a05c0a817040cec0281700205c0933900a05c0281700a05402801026014008170260540a80100a0040a81702a054008010761641781f05e07c1784903e07c1785105c43af780d01a0340580d014cdc06821014cd40680b01a02c0a81501a0840580d0260540b81502a0540a80d0420840680d01a0341080d01a0840681301a0840682101a05c0680d0761641d83b06a1241a88f06a0ec1a85106838ab580d01a0319980a6620340580d04202c0680b01a02c0a32f01605c0a81501a02c0a81502a0540681301a084068210420340680d01a0840682101a0340683b0b207c0f83503e0d48d83503e0d4288341c13f4008010020040680b00e00403813000cb4038010020040680100e04c008070260040b8070020340680102e04c0380d02601c0980d0420499580d01a01c0381300e04c038130761641481f0521241a88f0508d41432905037ac0 = true := by decide +kernel
theorem c132 : R 132 4 0x40235900a0ac0280500a014058070020140080500a05c0281700204c0281700204c0281700a0140a8170260040280100a02c0580100a0040581701602c008010761641781f05e07c1784903e07c1785105c3b294801002004008146ae01c0980100e04c00355024d4c03801002004098150020040b81300e0040981502a01c0980100e04c0081700e0517881257e01c09815042049a881502a01c0980700e04c038130761641481f0521240f81f0521441434f0503ab0d80469a0141580500a0ac02805028d2c008050020140281700a05c0a82100a05c0081300a05c0281700a0540280102e04c0081300a0540a80100a0040a81702a054008010761641781f05e07c1784903e07c1790f05c3a2b58010020040081469201c0080668e00403813000d14008010260540080700204c008170260540a80700201c0a81302a0540381302a0840380700e04c038130761641481f0521240f88f05214414111050d0a89 = true := by decide +kernel
theorem c136 : R 136 4 0x1008ddc0282b00a05c02375016084032a100204c0228b00a0140237300a02c0380100a001b836f00a014058050020140080501602c008050020296180b0160040083b0760ec1d81f03cc542481f03c8ec2811822d4fc0280500a01402817008db40a36b0020140080500a05c0b81500a004028170020140b81502a00402801026054108010260140b8010260140b80102a05c0a8150020041d85905e07c1784905cda40f88f05e144170f2aaa011b382a6ca0141580500a0ac02805028d8c008050020140a817040d840281700205c0935f00a05c0281702e054028010260140081300a0540a80100a0040a81702a054008010761641781f05e07c1794303e07c1785105c3c2cb35d01a0340580d04202c06813014d6c0680b01a02c0a81502a05c0981502a0540a80d0420340681301a0840680d01a0341080d0420340681301a0840681301a0840680d0760ec1d83b06a37c1a81f06a07c1a8510683bab5 = true := by decide +kernel
theorem c140 : R 140 4 0xe61cb80705602c0b80666202c098065ee02c09806542029ca80a72601c0539104202c0380a6fe019b5363016019ab34a690cf40533701602c0580b014bd4052af01602c0581f03e0ec1d81f03cc6c2481f03c904281201f9604008010020040680b0020ac208070020040080d00201c0980100e04c00817024e3c0380101a0340380100e04c0081700e034098070260341081271a0340680700e01c0980702607c2c82903e0a42481f03e0a48782903e0a07d597008e2c0282b00a08402325016084032f7000e2410387008a2c02805056011c280501601c0082b082001be80500a014058050020140080501602c008050020296380b0160040083b0760ec1d81f03cc642481f03c8fc2811e1f165c003830020040038101a029bf807000df4003706de0040080d00201c0080668e00403813002059bd37901a0340380100e0316280d01a0341080d0420194e80700e04c0382103e1640f81e62e1240f81e47a1408e11b03e07ac0 = true := by decide +kernel
theorem c144 : R 144 4 0x80502e0141580d056081d88050560041581275e01415801056049d6805056011d582500a011cd3950020141580100a0140282b01a014008050560040282b01a034008050020341580d01a0040081303e0ec2c81303e04c2481f03e04c28812209814023a900a011cf39d01a029c9801008e14008046e60140280502e0140b3a674a0340280100a0040280d01a0040280d04203410801026014108007460140b801018b3c0680d0020040f85903e0798f84903e07c0f81e48a14092102b5a011d080505602c108066620040980464a0140280473ce74058070020140038100a0140280b00a0040280100a02c0580100a004052cd01602c008010760ec1d83b03e0798e88703e079218502444027380c7360340580a7220840680b01a02c0a81501a0840580d0260540b81502a0540a80d01a0840682101a05c0680d01a0341080d01a0840681301a0840682101a05c0680d0761640f81f06a1241a81f06a07c1a8510683fab5 = true := by decide +kernel
theorem c148 : R 148 4 0x4008010020040680b00e0040380100e04c003d50020040680100e0040380100e04c0081701a0340380100e0340980d01a01c0980d04201c0380702601c0983b0b20a40f8290920d40f8290a20a0a482903d44c00801000f4c003d10020bc003cf02a0340380100e004038230021140082f0020bc0082f0020bc0a80100e0040380100e0bc0086702a0d40a83500e0a40082f00e0a40a83500e0a40082f00e0bc148010ce0bc1180702a0bc0a81502a0d40a83500e01c0382f00e0bc0382f05e1e3703cd0260bc243cb10e0d1e482878cf11e13c1044efc2282f0920bca183505e0a41782905e0a41c82f0960a4248352360a42482e77a0a42984905ceec178230920a41a2d306a0d41a86106a17c148290520e41485f05214c29581008eac128047520140680b0020140038300a0140235d00a0040280100a0140b8047720040980a76e0040980476a004098047660340680100a004062d101a0340080103e34c0f81f03e0e99084903e0792385024c41aaa = true := by decide +kernel
theorem c152 : R 152 4 0x4008010020040680b00e04c003e300e004038010020040680100e04c0081700e0040380101a0340c80700201c0681301a0340381300205c0381300205c038070761641483b0521241a88f0520ec148510504ba9480d01a0341080a7c20340580d04202c0680b01a02c0682101605c0a81501a02c0a81502a0540681902e1540682101a04c0682101a0840980d0420341081901a0340680d01a0840682101a0340684509a07c0f83503e0d48d83503e0d41f834259814008010020040680b00e00403813000f7c038010020040680100e0040381300205c0380101a0340380103201c0681300e04c06821024f740680d00e01c0381300e04c2285905208c1484906a23c1483f050f6c1412aaaa0140280502e011ec80500a0340580100a0040280502e0140b80500a0340280100a0040280502205c2a80502e0040980d0420042081300a05c0680d00205c0e8050020340b80d01a0040b8010761641781f05cf5c173bd06a07c1798305c4a2f7 = true := by decide +kernel
theorem c156 : R 156 4 0x8010120040081b002004003ed01a00402801012024008010020040280102e0240480901201c068070020040380100e04c0280102e0040680d002004008070b201c1180678a0193681511e01c1f80629a01c1152900a0140280502e00c0281100a0140b805008dd40680b0020140280503200c0280500a0040180500a0140180b0060140080b0020140280100a0042280109a004118007860013580d11e0041f80029539c0280500a01402817008fac0680b0020140080500a0140880d00a0040280100a0340680100a0040980d0420040980502e0040980502e0040681701a0340080108a1641782305e124173e906a23c1785105c4ca948047ce0141580500a0ac02805028f94008050020140281102e1540281702a0840281700204c0281700205c0980502e0140881700a054028010260140081300a0540a80100a0040a81702a054008010761641781f05e07c1794303e07c1783f05c4c30d = true := by decide +kernel
theorem c160 : R 160 4 0x4028050060140880300a0440680b0020140280102e0140180502200c0280500200c0180500a00c018030060040580100a014008050021140084500208c003cb0009e40684f0020fc0013e94a011f8805056014088170aa011ba80b042019f0801026011ec80114604c0237500a014028107de01405807002014003ed00a0140280b00a0040280100a02c0580100a004052d501602c008010760ec1d83b046089e78870461392483e29c4f2f796f00a00c0281100602c1b80b00a05c0380a7c20040580101600c0681900602c0380b01a03401803014f940580306e00c0180301602c0580b00e02c0580b01a08c0684504608c063c90189c40682301a0fc0613aa7e0140280300a044018050220140281700a011ec80d0160140082100a0140180502200c0280500a014008030060140280300600c01801016004028050020140084500213400823000f1c0026f01a23c0083f0004e29f = true := by decide +kernel
theorem c164 : R 164 4 0x40181100600c0181102200c0181900600c0880900a064018110060440885500600c0180300600c0480300604401811022154018190060640181d0060440481b00a05c0180300600c008047ea00c0181101200c0480301e20c0782301e08c0785b06213c0783e2a610b4480500a0340580100a0140281900a0140080300a0140280301600c02801016004028050020140084500213400823000f440027301a23c0083f000509d980302200c0880303200c1b80303a00c0880300600c0880300600c0180300206c0180300600c018030060240280300600c01809008dd4018030220240580900203c2280f09a03c1180f24a06c2780f07c5444552900a014028050220340580100a0040280500a0140b80502e059f980d00a0040280100a0340680100a0040980d0420040980502e0040980502e0040681701a0340080103e1641781f05e1241781f06a07c1785105c502aa = true := by decide +kernel
theorem c168 : R 168 4 0x80302200c0880302200c0880303200c1b80303a00c0880102600c0880300600c0880300600c0180300206c0180300600c018030060240180300600c01809008f54018030220240180900603c2280f08a03c1180f0b606c2780f07c554215d901e03c0780f06206c1680e7f603c1282301e1540780f06203c1680f05203c1283901e12c1683105a03c1282f0f207c128390f0424168310720d4188170c203c258250520941c82d0a60a4118529a20140280300a0440180500a0040180300a01401805022014023f900a0140b805008fdc0080b0020140080500600c018030020340080500a0040280109a0041180108a001e68004ee0542780107e000a34fd00a0140281900a014023ef01a014028030060140280502e0140280300600c0180500a05c0280502e0340680100a0040280101a004028050020140085900208c003d300208c0027502a23c0083f0005127e = true := by decide +kernel
theorem c172 : R 172 4 0x101e03c0780f06206c1680f02e03c1282301e1540780f06203c1680f04a03c1283901e12c1683105a03c4d83904a0b9ed8250721e41683107205c188170c212c2280f0960941882507229c1482305a14a7e80302200c0880303200c1b80102600c0880300600c0180300600c0180903600c0180300600c0180301200c0180300600c048047b200c0181101200c0480301e1140784d01e08c0798103613c0783e2ae10a8980f01e03c078310360b40781701e0941180f0aa03c0783101e0b40782501e0941c80f0960b41882d07225c0782505cf5c0784b0720b41883902e0c40b86101e12c128a70620b42983902e184168529ce01c0380d00e0240380500201c0d80701201c078070120040380500201c0780701a0240280900a01c0380900a0140780700e04c0588301608c0585b02a13c0583f01610c05823014fea47 = true := by decide +kernel
theorem c176 : R 176 4 0x10020040080101a02c0380100e0040381b0020440080101a0040380100e0040380f0020440680d00e0040380102e04c0380f0020440985500e0340980d01a0640681b01a0640380700e03c0381908a1341487305216c1a84f0520fc14843050ffb0280302200c0880302200c0880303200c1b80303a00c0880104200c088030060440181100600c0180302200c0481b00600c0180300600c0180900600c01803006024023df00600c088090060240180f08a03c2280f04603c2d81b09e03c1f15d085814088110220440c83703a0440d8110220440c81103a0440781103a0640e81101e059ee81d0321541081901e0650484d0728241c85b0c213c1c83e2b6109e48010020040080d01601c0c80102201c008070020040080d00201c0e80102201c0080700201c0680703a0040b81253201c0081300e1040081301a0640681900e0340980d01a01c0e80703201c2380708a164148230521241a88f050ff41483f0505630d = true := by decide +kernel
theorem c180 : R 180 4 0x4088110220440c83703a0440d8110220440c81103a0440781103a0640e81101e0599c81d0321540d81901e04c2284d07208c1c85b0c213c1c83e2fa109e480302200c0880302200c0880303200c1b80303a00c0880903600c0880300600c08803006064018030060240d80300600c0180300600c0480300600c01803012011f18030060440480301200c0784501e1140782301e16c0d84f01e0f8b2842bde0140280500a014088050220340580100a0040280500a014088050220340280100a004028050220140b816532004068210020140084100a05c0681901a0640081d00a0640080d0260343b80d0020042285905e08c1784905d0041a88f05e0fc17162c3600c8a80302200c0e80306e02c0980306e00c0180300600c1b80300600c0481b00600c0180300600c0180900600c01803006024053e100600c1b80905a00c0480303608c0d8451ba08c0d91b03608c0d83e2c210a9f = true := by decide +kernel
theorem c184 : R 184 4 0x200c0140500600c0880300600c01803006024388030060dc0180300600c0480300600c0183700600c0183700600c0180867a00c0480904602422809046024118090b60241180907c6047c4a50120240d80901202404809012014008090120240481b0120240481b0120240180701200c04811002024018090220240480301200c0288300a08c0282300a16c0284f00a0fc038f900a08a5280500900c018030220140281100600c028030e200c0280500a6140180500a0040180500a00c0880500a00c088050020140080500a0042280109a00411801046004248ef09e0041f801131294088110220440c83703a0440d8110220440c81103a0441881103a0640e81101e0599d81d0321540d82101e0642284d07208c1c85b0c213c1c83e2fe109e4 = true := by decide +kernel
theorem c188 : R 188 4 0x40780f01e03c2e40d05a03a0580f04a08c0785501e03c1c85d0ba0b40783904a0bc2583904a0e43c85d0ba0b40782905cd0c128390f10240784b05a1741c8670ba19c3080f0960942e8250720b42982907214a9480302200c0881100604401811006064018370060740181101206c029850060440181102215401811006044018190060dc0181d0060440481b00900c0180300600c0180300200c0180300600c0480468200c0181101200c0480301e1140784501e08c0785b03613c0783e30a10b65811022314088110320dc0e81103501c0881104e0440e8110260440e81903a0440781667e0740c8550360640781908a1341c82307216c1184f0720f8c18427be00c0181900600c0180300600c0180303200c0180303200c0181100600c0c80300600c0180302200c0180900600c01815006054018030120140484d01208c0482301216c0484f01208c0483f0ae3e273 = true := by decide +kernel
theorem c192 : R 192 4 0x4048091ba0240480901202403809012014078030120dc048088220240180901200c0434901200c048370120140480301200c0282300a1140289500a16c0286f00a0f8c58430090323c80700d0440380900e0140080681e01c0380300e014008070260040334700e0240381300e0240381b00e01404805012014048070120140280f00e01c0980b0b202c1180b09208c4780b07e02c2180b04602a055290060440181100604401811006064018370060740181100204c018110060440180300600c1380300600c0880081e00c0180302200c018030060440480502200c018030060240234500600c088090060240180f08a03c2280f04603c2482309e03c1f18908591c088110220440c83703a0440d8110220440c83703a044078170320640e8110260594c81d0321540d81901e09c1d85907207c1c8490c207c1c83e30e109e4 = true := by decide +kernel
theorem c196 : R 196 4 0x80f01e03c0785c8320b41c80e82e03c1282318a08c0785501e03c1c85d01e0b40789b0720940783904a0e43c82d0ba0b40782505cd3c1283901e12c1685d1e60e4798670ba19c3084b08a03c2582514e1741283914e0a41182d0a56b40180302204401803006064018030060cc0481b00600c088030220442a80302200c0880303a00c1b80303a00c0880901e0120a80300600c0180302200c0480300600c01803012011a68030060440480301200c0791901e1140782301e16c0d84f01e3f0c7842cba00c0141300600c0880300600c018030060240180300600c0180301200c0180300602401803006021a58030120241180908a024118090460242d8090460247e18d0850840480903602404809012024048030120240480901201c0480900a03c018090220240480701200c04811002024018090220240480301200c0288300a08c0282300a16c0284f00a3f40384300a08a68 = true := by decide +kernel
theorem c200 : R 200 4 0x811022044088268460742a810842044088110aa09c0881d022154078110aa0741381d02203c0b35303a09c2a83104e03c138db1b60e46d83921a36c9b83907c65470421012024048090120240480883e00c04809012024048090060240e80901201c04803012074048085ae02404809036024018070120140780300e01c0480501e00c0441d00a20c0282300a16c0284f00a0fc0241701610c02822b02044088110220641b81d02206c0881102209c0881d02203c0881d0320740880f02cd440e8190aa0c40c80f0321a45f8390d20e43e8610d20e41f193100f24008010020040680b00e0640081100e004038010020040680100e0740081100e0040384100201c0680703a0040b80700201c208010260340c80d03201c0681301a0340381303a1540381900e03c0780708a1341482305216c1a84f05106c1483f05064318 = true := by decide +kernel
theorem c204 : R 204 4 0x40180322a00c0181100600c0180300600c0180300600c0180900600c018030120140180300a00c048450121340482301208c0484901213c0483f002229e480901202404809012024048070120140d809022024048090620240480900a0040880501e024088090120240480700204c0280f012064188fb0120241880501a0440281b0120640380900a03c0481908a164338950ce1243388f0ce0fc148430cd0ab0d8030050a40180300600c0181d00600c0181d00600c1b80900600c0180300600c0142501200c0180300600c013570060097d80300600c1b809012024058090460242280912a0242d8090de0241f808830664215290060440181100604401811006064018370060440e855006044004270060440181100604401811006044018270050940181103a00c0880883e00c088030060440180300600c088090060440180300600c048046aa00c0181101200c0480301e1140784501e08c0785b04613c0783e32e10b86 = true := by decide +kernel
theorem c208 : R 208 4 0x80322a00c0880302200c1b80306e0642a80306e00c0e80306e0240d80306e00c0c80300600c018370323ec018030060dc0481b00600c0180300600c0180900600c018030060240535b00600c1b80905a00c0480303608c0d84504608c0d85b03608c0d83e33e10b398030060640180300600c0181900600c0181d00600c1b80300600c018030060240180300600c0580301200c018090160242280909a024398090b6024378090460241f80d1151343880d01a02c068110160dc068210160340580d0160340a81504e0540880d02a0540a8150ee0540681101a0840680d01a0340680d042034108190aa0340c80d03a0340c80d01a084068770420340680d08a1341182306a37c1a82306a08c1a83f06a263188030060440180300600c0880303a00c0481b00600c0880302200c0880302200c0c80306e00c0e8030220240d80485a00c0180302200c0180301200c0180300600c048046b200c0181101200c0480301e1340784501e08c0785b03613c0783e33a10b0d = true := by decide +kernel
theorem c212 : R 212 4 0x200c0191500600c0880300600c018030060240180300600c0180301200c0180300602c0180300600c043e5006024048230121140482301208c049610121bc0483e34a10a1b80901206c04809012024048090060240480901202403809012014078030120440480901201c04803012044008090060240880901200c0480300a20c0282300a08c0296100a13c0283f00e10c028229ce004008010020340580700201c0080701e004088010020340080700201c0081100e03c0081100e0340380100e0040b81300e03c008110261540380d0260340680701e0340c80700e01c078070321142c82912a0a4248350de0a41f8290860a21760500600c0c80300600c0181901200c0180301200c0180300600c1b8030060740180322a00c018090e200c0135d006024018030121c40484d0121cc0484501216c0486f01208c0483e34210a52 = true := by decide +kernel
theorem c216 : R 216 4 0x10060440181100604401811006064018370060740181100204c018110060440180302200c0181900600c0181101206c018030060440180300600c0480300600c01803012011f58030060440480301200c0784501e1140782301e16c0d84f01e0f8d5842c62014028050220140880500a0340580100a004028050220140880500a05c068050020140082500a0140880502e0594c80d0320340c80103a0140c80101a0040280104a0140b80101a05c0680d0020042285905e08c1743305e1241a88f05e0fc171a8c3603c0780f01e0c40d82d01e05c0782504603c2a80f01e0e41c83101e0b40782501e0941c84b05a0c41680f04a0b9f48250721e41683107205c188170c203c258250ba0941c82d0a60a41182d0a5344018030220440180302200c018030060240d80300604401811022154018110060440181d0060dc0181d0060440480f0090c40180300600c0180301200c0180300600c048047ce00c0181101200c0480301e1340784501e08c0785b03613c0783e34e10b18 = true := by decide +kernel
theorem c220 : R 220 4 0x200c018110060440181100600c0180300600c0043500600c01811006064018030060440480502200c0880302200c0e80306e00c0e8030220240780480600c018030060240237700600c088090060240180f09a03c9880f08a03c2494b0de03c1f1d50858c4008090020040480900e024008010020040480900e02404805012014004390120140037101201400437002024058090160240080900201c2280729e01c118070920342780707e01c458070452ec0180300600c0180300600c0180300600c0180300600c0180300600c018030120143580300600c0180900a1ac018030220240580900203d3180f29e03c1180f4c206c2780f4be0844548f0110d40480901206c048090360240481b012024048090120240380100a0240d80901202404807000dbc028090360240481b00a0240280900e0240280902e164a794f02e1240b88f02e0f8e888b02e1327e = true := by decide +kernel
theorem c224 : R 224 4 0x809062024048090360240481b0120240d8010d606c0480901206c04808876024038090120240480900e001bd80501e0240881b0aa0240481b00a0240281b0120640380900a03c0481902e20c1182302e16c0b84f02e480ef84302e08ae181118a044088110320dc0e8110aa06a1c8110220642a81103a154088130220740c81d02203c0b37903a0642a81b03203c0c9511060e4118390b608c27839240774214210120c40480901206c048090360240481b0021ac0d8090120240480901201c0480501e0240881b0aa0240480901201c003a30120240d8050120140d80903201c0480501e0240c81710608c118170b605c2781707c76c2181704565c088110220440c83703a0440d4370220440c81103a044098110320640e8110260594c81d0321540d81901e0641d88307208c1c85b0c213c1c83e3b2109e4 = true := by decide +kernel
theorem c228 : R 228 4 0x10120c40480901206c0480903601c0081b012024048090120240380900a0240d80901202404807000fb40280f01206c048090360140480501201c0480501205c4198730e05c4381709e05c1f1e508605c9e5130111040480901206c048090360140481b012024048090120220880900a0240d8090120240480d018dfc028090360240481b00a0ac048050360ac0480d0120140481710682d058170b605c1181707c78c688172314fc0443f0120240481b0120240d80701206c048090120240480900e0240280902206c2a80901202404807000df4028090360240481b00a0240280900e0240284701205c6d8db1b605c8681726e05c1f1e11c205c2653f0120240d80901202418809012024048050120240480901206c048090110f40480701202404809012024048070120240280f002024018090220240480301200c0288300a08c0282300a16c0284f00a0fc0384300a08aaa = true := by decide +kernel
theorem c232 : R 232 4 0x200400801002034058030020440080100201c0180900e06c018090060140038901200c008110020240180301200c0384500e1340382300e1240688f00e0fc0384300d1221b8010020040080d01601c008070020440381b0020440080101a0040380100e0040380f0020440380d00e00403801042081c380701e004088210aa01c0682101a0340681b01a0640380703201c078070321142c8230460d42483511e0d41f8350860d223631012024048090120240380900a024088310120240d80901206c048090360140082088a0140481103615404809012024038007060140483101202418805012014048070120140482304619c418670b619c2786707c79c2186709965c048090120240d8090120222180900e02404809012024048030020240480901200c04811002024018090220240480301200c0282300a20c0282300a16c0284f00a0fc0384300a08a3c = true := by decide +kernel
theorem c236 : R 236 4 0x8110220440881906e074089a9036044088110320440e85502203c0881d0320740880f02ce3c0e8190aa06c0c80f032994418390460e42d82309e0e47e1f5084fd4088110220440c83703a0440d8110220440c81103a1540880f0220740c81d02203c0b38d03a0642a81b03203c0c8231060e4118390b6184278391f87cc213df0020040080101a02c038190020440380100e0ac008010020340080703a0040880700201c0080701a01c0e80102e01c008070820040980d0320340c80701a04c0680d00e0740381900e03c038450b20a4118290920d42782889a0a41f8283e17bc01803022044018110060440885500600c018030060440180887e00c0180302200c0c80300600c08809006044018110060440181d0060dc0181d0060440480f00912c0180300600c0480471600c0181101200c0480301e1340793101e114079470461bc0783e3de10b44 = true := by decide +kernel
theorem c240 : R 240 4 0x80300514c018110060dc01803005144018030060222080300600c0180302200a148030123740180302200c8a80303200c1b80303a00a2e80901e1c22d80300600c018092dce5c018026060246e80301200c2284d2961cca582329616ca586e4a20f8ff842c8e02404809012024048090120140081100a06c04811012024048090120240380900a03c048110120240480900e0040980501e0240881b0aa0240481b00a034088050360240c8070120140780903205c4182904605c2d81709e05c1f82908605a2c60500600c1b8030060440180300600c1b80300600a2b8028aa00c018028a600c0180300600c0480300600c0180289e00c04803006009ca80301202411809046024228090460242d8090460241f1f908539c0145100600c0183700600c1b8090060dc0180289e00c0180303200c0481b00600c0180300600c0180900600c018030060240539100600c1b80905a02c0480303613c0da6704608c0d85b03608c0d83e3ee10a94 = true := by decide +kernel
theorem c244 : R 244 4 0x8010020040080d01601c008070020440381b0020440080101a0040380100e0040380f0020440380d00e0040380102e04c0380f0020440985500e0340980d01a0340d80d03201c0380701e01c0c8451060a4118290b60d42782907e0a4218288c58140180300600c0c80300600a308028be00c0180304e00c0180289e00c0180300600c0180300600c0180273600c0180300602402809046024418090460242d80909e0241180907c80c2148f00a0140280500a0440281101a02c008050021dc0280500a014088050220340280100a004028050220140b80101a0040280100a05c0681901a0640081d00a0640080d0260342080d0020042285905e08c1784905e9a41a88f05e0fc17898bb200c0181100600c0180301200c0180300600c0180900600c0480300600c0180300602438399006024048230121140487301208c0485b0121bc0483e402109ef = true := by decide +kernel
theorem c248 : R 248 4 0x1022044088110320dc0e811036044088110320440e8110260440e81903a044078167e60740c8550360640781941e1341c82307216c3084f0720f907842792014028050220140880500a8340680b0020140086b00a014088050220140280d00a0040280100a0140880502e0594c80d0320340c80103a0140c80101a0040280104a0140b80101a05c0680d0020042285905e08c1746905e1241a88f05e0fc1720cc3600c018110060440181100600c0180300600c0483100600c0181100600c0180301200c018110060440181d0060dc0181d0060440480f00919c0180300600c048047e200c0181101200c0480301e1340787301e1140785b06213c0783e41610af78010020340580700200c008110020040380301201c0d80301200c02801146024018010220040480301200c0384500e1140382300e21c0684f00e0fc0384300d19205 = true := by decide +kernel
theorem c252 : R 252 4 0x2044088110220641b81d02206c088110220640881d02203c0881d0320740880f02cec40e8190aa06c1080f032114268390460e42d86109e0e41f215084f24088110220423045703a0442a4430220440885504e0440e8110aa03c0885503a09c0e81101e059d781d04e1515882701e04c2288307208c1c85b04613c1c8e242610a108010ee004008008bd1540380102601c0081100e06c008110020040981500201c0081300e0040881300e03c008110261540381500e0040380102e049d680701e0040c8128de01c0a81302a0540a81b02a0640380700e03c0381908a164148230521241188f0520fc148430511b36580300600c088030060440180100600c0180304e00c01803022024018030060440180300600c088090091ac0180300600c0480475600c0181101200c0480301e08c07a1101e2540785b0ba13c0792129210a89 = true := by decide +kernel
theorem c256 : R 256 4 0x200c0880306e00c0180300600c1b80300600c0481b00600c8a80302200c0880306e00c0e80306e0240d80306e00c0180306e00c0180301200c0180300600c0480a76e00c018370120b40180900606c2681b04652c3981b0b606c1181b07c86c216050060440181100600c0881100600c018030060440180903600c01811006044018110060440181d0060dc0480f0060dc0180300600c018110060240180300600c01809008ed4018030220240180900603c2680f08a03c9880f28206c2780f4088642161b0060140880300a0140280104200c0180300a00c018030060140280500201c0080500a0041280500a0042680108a0041180108a0042480d09e0041f801130f7c0281080e1540281100a0123580500a02c0380100a0043544500a01408805022014088047f202c0c80706e0040e80506e0140287100a004028010560140080b00201400804766004052e701602c0080108a13422845046089418490461392983e42e26318 = true := by decide +kernel
theorem c260 : R 260 1 0x80302200c088030060440181100600c018030060240d80300604401811006074018370060740181100204c023f90060440180300600c0180900600c0180303a00c048047ee00c0181101200c0480301e1340784501e1cc0728503613c0783e43a10b0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (cs c28)))) (appendSafe (appendSafe (appendSafe (cs c32) (cs c36)) (appendSafe (cs c40) (cs c44))) (appendSafe (appendSafe (cs c48) (cs c52)) (appendSafe (cs c56) (cs c60))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c64) (cs c68)) (appendSafe (cs c72) (cs c76))) (appendSafe (appendSafe (cs c80) (cs c84)) (appendSafe (cs c88) (cs c92)))) (appendSafe (appendSafe (appendSafe (cs c96) (cs c100)) (appendSafe (cs c104) (cs c108))) (appendSafe (appendSafe (cs c112) (cs c116)) (appendSafe (cs c120) (appendSafe (cs c124) (cs c128))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c132) (cs c136)) (appendSafe (cs c140) (cs c144))) (appendSafe (appendSafe (cs c148) (cs c152)) (appendSafe (cs c156) (cs c160)))) (appendSafe (appendSafe (appendSafe (cs c164) (cs c168)) (appendSafe (cs c172) (cs c176))) (appendSafe (appendSafe (cs c180) (cs c184)) (appendSafe (cs c188) (cs c192))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c196) (cs c200)) (appendSafe (cs c204) (cs c208))) (appendSafe (appendSafe (cs c212) (cs c216)) (appendSafe (cs c220) (cs c224)))) (appendSafe (appendSafe (appendSafe (cs c228) (cs c232)) (appendSafe (cs c236) (cs c240))) (appendSafe (appendSafe (cs c244) (cs c248)) (appendSafe (cs c252) (appendSafe (cs c256) (cs c260))))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 4 0x209c0982703209c0c82614e060528270320c0518630c609c0c8630a618c258630c61741782704e09c298270be09c1382905c2841385f04e17c138270be0c4138290be0e42284d04608c4f85b13e13c4f09f13e0f804006ad42741c8910b426c9289e1322c84b0941242441183908a2442d8912c227c488b312230c488c211e244118b30b627c8d8b30b6244c08c30b4230458b313c2248389f20e1144882318627c610871660884282316420a9f0810722403f89e0fa2cc7e07b07c1e03b0750460e42289112227c488b307e2447e8c3122308398910462cc4f8b307e244fe8c20e01bc618231201b45983f13e1e83587b20e27c838440d21144882318419c4f83f20e08c59064b2c1883005e0b81682c0560a814c2105111413c1104d088128240460881082003f0840f47c03a0700dc110340640c01702d0840a8140260480881001e03806c1101802c050098420224a00784401a088058420100180200200208acb = true := by decide +kernel
theorem c4 : R 4 4 0x1d2154250e61c838c290e01bc3742584a1b612c290d90960e4258530be14c258381ac3506985f07217c348bf0d21a04487d0d21a03587a02a201ce8301a20c40d83103433c1881b02c3340b86103432c1885d0621842e85d0ba19864817072174258310621841883106a0d0638170720c42586018a0c41886106a17c3083506205c1c8310be114268450e641c2d90709e41c1f01308641c225d904c30c1381904c3040c0bf04c2f40c8270320c05d8270c61885c81909618c0c8630c61705b82709609c2f82704e09c138310682d41385304e17c138270be0d42f86106209c2284d04608c4f8df13e08c4f82313e0f808928b0203c0780f01e0c40d82d01c2cc078250720385880f01e1740782d07203c1280f04a0e40784b05a0c41680f136094170af04a0e40784b0702b4168310720d4188250720c42f8381560a42f83908a164619311861248388f184198058431842a2f7 = true := by decide +kernel
theorem c8 : R 8 4 0x15302c540a714c296198a414628a0d0a182e2804f89e86709619c258662761989c8350ce0bc3382f0ce0d42f8350be0bc298670be0b89b83426a0b8998662620bc3c12f05e0d06b83506a0bc178450b208c1112c2542304582311c1c41f02a051810941262484889011e2384688c1162284488810e21842884106208408800fe1f03b06a0c61682b85083b0b207c0f0fd09207c0f06f0a00981238703a0740e81d04e0641b81d06e14c0e0fb0620740e81d04e0741b81d06e14c0e84b05a0741b82706e0741b85303a12c1682e1f209c2f85306209c1682705a0e41385f08a1345987316616c4f84f1660fc59844032342aa82704e09c0c8261ee0607a8270be060798270320c40c8270c61887881909609c2f819096188778630ba18c1384b04e17c1385304e17c138270620d0768341d609c2f8270be14c1886104e17c1882708a20c1182313e16c4f82313e08c4f87a02e10b0d = true := by decide +kernel
theorem c12 : R 12 4 0x82704e09c2f8182d209c0c8270be064138190620641385f03212c1386304e064318630ba18c1385304e17c1a16704e17c1396d0be09c138310684d4138270be0c43082706209c2284d0461cc4f82313e46c4f82313e0f8198d0b2e0740e81d03a09c0c83703a0dc2981c2ca0c40e81d03a09c0e83703a0dc2981d0960b40e83704e0742585305a0b89983704e14c1b85304e17c2916306209c1682705a0e41416108a1345987316616c4f84f1660fc5915e06210acb811022044258102ba044088270320740883102204425811096044088270220740880f022074298270be03c1c8270be0741381d09614c078662620741384b06209c0789b04e11441891262240ad89130227c278913f80bc2158101e03c0780f06206c1680e2b203c1283901c55c0780f06203c1680f05203c1283901e12c1683105a03c1787825e0b41883906a0c41283906217c1282904a0e41685308a1346187318616c8384f1860f816843184552aa = true := by decide +kernel
theorem c16 : R 16 4 0x2040c68110aa044088550220443118b03a040c481102212c0884b0c617c0884b01e0e40884b0220443181103a12c2980f0720440e86303a044078662160743184b0ba18c0786308a1344882312208c4894104613c488fc08210acb80f01e03c0785c30e0b40718501e0941c80e30603c078390ba1741680f0720bc258390ba1741680f0520b88482507203c258383020b42e8390ce174128390ba17c1285d04a0e41685308a164618951861241186f1860f81f8431845fae18102fa150bd8110aa04408855022040bc17703a040ba17302212c0884b0c612c2f17102212c0e84b0a45bc0884b0220443181103a14c0882f0960e40e86303a0440786620e0743184a1902dc0782f08a1344882312208c4885b04613c4883e07a3e30d81d03a0740e8270320dc2981c2da0dc0e83103a0740e82703a0dc2981d0960dc0e85d03a09cb685f06e0741682e26e0dc1385306209c1b85303a12c1683905c5ac1682708a1345987316616c4f84f1661145983e06a10ab5 = true := by decide +kernel
theorem c20 : R 20 4 0x10206c4088550220442a811022188d781d0206b4088630be0442581d0a60442582e3560442581109612c3181103a14c0880f0720440e86303a044078662720743184b0ba18c0786308a1344882312208c489610461bc4883e09210ad61a904e09c0c8270be0641385303069c13819060694138630c612c298630c61743182704e09c298270be09c13831068444138270be0c43086304e14c1385f0620e41a1a30ba09c2284d08a1cc4f85b13e1bc4f82313e0f8238d0b2e040d08110aa044088110220641b81d022068cf8110960442581d0a60442585c33a0442581102218c2585303a0442e81103a0640e81101e1988781d03212c2e81901e0642284d12208c4882312251c1184f1220f822842ad60740e81d03a188cd8370a60741b8530386642919632a0740e81d0a618c0e81d09614c1681d0a60dc3183703a0dc2981d0960b41710d06e188778521b20dc298630be148c985d0c60b41c86305a0e41419108a1345989516651c1186f1660fc5918e08610b23 = true := by decide +kernel
theorem c24 : R 24 4 0x2040ec8110aa044258102ba0642f8361e8758ea81014a044088550220440c83703a154bc81a396044088110320440e81101e0440e81903a044071402360740c0e10360640781908a1142284d0460884b85b0461383d83e0aa10acb8303a47441881a39e0c40d1cd062068e51bc3746e4181ad062068ca1883085d40b838392128e31c50620c4188302b04f88c8170720c4251c23820c4180df02e0c40b8610621785983102e0e41885f04620c1182212a16c1184e0f20f82984304608b0d81037e0442a811096040a58190be0d85f81d0a6040528110220440881906e074081bc3746e40881034867c0e81101c5cc0e81903a0440713c22e0740c0dc1982ec070a308a1142284d046088498490461383b83e0a222ab581102204408811096040db827032074088310220442584b04e0440e81101e0440e82703a04407866276074298270be0742981109603c1c86636a0741384b06209c0786308a1344887312216c481b313e13c4883e09610ab5 = true := by decide +kernel
theorem c28 : R 28 4 0x10207cc0885503217c1b16903a14c0815c3e07bc0814b022044089ff0960641b81d022068e78110220440c81103a0440781103a0640e81101c518a281d03039c0d81901e0642284508a114118221364941184e0fe0f82e842b02098f6827032060f085f04e0641881904e18c1385f03209c2986309618c3185c2f209c1385f04e14c1384b04e09c1883424209c1385f0620985e8270a609c2f8310c20d0f583104e1142682304627c2d89f09e27c1189f07c16c215ac3d079c1b85503212c1b16903214c1b0f50347941b0bf03078c0c8370307842f81906e068e68370306bc0c836334628c31770320640c8190345088f8190303cc0d0cf03206c0c823046114228230442642d8230441f41f05908565c0e81d03a0741381903a154bc83103a0740e82703a0dc2981d06e14c0e84b0a477c1681d06e09c1b81d06e14c0e84b05a0b88e83704e14c1b85304e17c291dd06209c1682705a0e4141db04620c5982316616c1184f1663f4598220ae10aec = true := by decide +kernel
theorem c32 : R 32 3 0x10207e46281102209c0c81d0220c0e9811022040d481103a0440781102212c0820903a14c0c20703a14c0820501e0e10120103a09c0e81101c5489481d04c3a41882701e09c1184d04608c1184413a16c1184e1020f831842b02044258110aa09c2a85e3fe0442a81d0aa148fe8110aa048fd8110aa040fc8c5022040f61e303a0442a1d10220440885504e0440e8110aa03c0885503a09c0e81101e0589381d04e150680c301e04c1c82308a20c1c82307216c1184f0720f830842c36044088113fe12c1381903a044188110220440884b02212c251f704e0440e81101e0440e82703a04407866292074298270be0742981109603c1c8663ea0741384b06209c078270461344882312216c4882313e13c4883e0be10acb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (appendSafe (cs c28) (cs c32)))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0x220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a01001c2284d0460880285b0461380183e002109e4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 12]⟩, ⟨.not, [7]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (6274454373958614954 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127352__k13

open PEqualNP.Outside.V_meta_127352__k13 in
theorem PEqualNP.Outside.V_meta_127352__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6274454373958614954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6274454373958614954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases low : b ≤ 8
  · apply ExactFront.close8u4
    exact ⟨b,u,low,by change u ≤ 4; omega,run⟩
  · by_cases mid : b ≤ 9
    · apply ExactFront.close9u3
      exact ⟨b,u,mid,by change u ≤ 3; omega,run⟩
    · apply ExactFront.close10u2
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
