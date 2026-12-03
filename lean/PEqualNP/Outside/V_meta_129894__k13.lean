import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129894__k13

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
def target : Nat := 13532678948752558473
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
def sparseTarget : Nat := 0xbbcdbbcdffcd898900000000000000000000000000000000000000000000000000bbcdbbcdffcd89890000000000000000000000000000000000000000000000000000000000000000002ef36ef37ff362624bbcdbbcdffcd89890000000000000000000000000000000002ef36ef37ff362624000000000000000000000000000000000bbcdbbcdffcd898900000000000000000000000000000000000000000000000000bbcdbbcdffcd89890000000000000000000000000000000000000000000000000000000000000000002ef36ef37ff362624bbcdbbcdffcd89890000000000000000000000000000000002ef36ef37ff36262400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ef36ef37ff362624bbcdbbcdffcd89890000000000000000000000000000000002ef36ef37ff362624000000000000000000000000000000000bbcdbbcdffcd89892ef36ef37ff362624bbcdbbcdffcd898900000000000000000bbcdbbcdffcd89892ef36ef37ff362624000000000000000000000000000000000bbcdbbcdffcd89892ef36ef37ff362624bbcdbbcdffcd898900000000000000000bbcdbbcdffcd89892ef36ef37ff3626240000000000000000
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
def pairTargets : Nat := 0x110c910c800c9d9d8bbcdbbcdffcd8989110c910c800c9d9d84432443200327676110c910c800c9d9d8bbcdbbcdffcd8989110c910c800c9d9d84432443200327676110c910c800c9d9d844324432003276762ef36ef37ff362624bbcdbbcdffcd8989110c910c800c9d9d844324432003276762ef36ef37ff3626244432443200327676110c910c800c9d9d8bbcdbbcdffcd8989110c910c800c9d9d84432443200327676110c910c800c9d9d8bbcdbbcdffcd8989110c910c800c9d9d84432443200327676110c910c800c9d9d844324432003276762ef36ef37ff362624bbcdbbcdffcd8989110c910c800c9d9d844324432003276762ef36ef37ff3626244432443200327676110c910c800c9d9d84432443200327676110c910c800c9d9d84432443200327676110c910c800c9d9d84432443200327676110c910c800c9d9d84432443200327676110c910c800c9d9d844324432003276762ef36ef37ff362624bbcdbbcdffcd8989110c910c800c9d9d844324432003276762ef36ef37ff3626244432443200327676110c910c800c9d9d8bbcdbbcdffcd89892ef36ef37ff362624bbcdbbcdffcd8989110c910c800c9d9d8bbcdbbcdffcd89892ef36ef37ff3626244432443200327676110c910c800c9d9d8bbcdbbcdffcd89892ef36ef37ff362624bbcdbbcdffcd8989110c910c800c9d9d8bbcdbbcdffcd89892ef36ef37ff3626244432443200327676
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
def rootClique : List Nat := [12297829382473034410,14757395258967641292,18374966859414961920,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [32, 48, 52, 60, 62, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [32, 48, 52, 60, 62, 63] = 2 := by decide +kernel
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
def book : Codebook := ⟨[], #[0x7,0xb,0x13,0x43,0x23,0xf,0x83,0x1b,0x203,0x17,0x2b,0x103,0x33,0x4b,0x53,0x143,0x27,0x2a48200,0x2a88200,0x2f,0x47,0x283,0x1470c20,0x659440,0xa3,0x5b,0x8b,0x93,0x1164920,0x3b,0x63,0x107,0x20b,0x10b,0x4f,0x69a480,0x10f,0xc71440,0xc1,0x113,0x403,0x1f,0x2e70400,0x2e9a480,0x2eb0400,0x213,0x153,0x85,0x2a68a20,0x87,0x14b,0x147,0x2eb0c20,0x11b,0xcb2480,0x25,0x207,0x123,0xa7,0x15,0x243,0x45,0x91,0x73,0x57,0x965140,0xab,0x2eb2480,0x9a6180,0xb3,0xa1,0x109,0x659460,0xd,0x105,0x111,0xaf,0x40010c,0x223,0x1141458,0x89,0x249440,0x400248,0x121,0x2e98400,0x100248,0x37,0xa20c70,0x1141470,0x2a88400,0x3a68a20,0x2a48400,0x920c70,0x145860c,0x181,0x61,0x2e9860c,0x2e5860c,0x12b,0x117,0x1441164,0x163,0x100288,0x127,0x2a8820c,0x8f,0x49,0x29,0x15b,0x2a4820c,0xc3,0x2ab0400,0x9b,0x2e9861c,0x2a3,0x60c100,0x14f,0xbb,0x2e5861c,0x21b,0x2a70400,0x133,0x400288,0x293,0x28aaa0,0x97,0x10c248,0x28a480,0x2a68a00,0x141,0x920cb0,0x2a8a480,0x183,0xa20cb0,0x65,0x6b,0x10c288,0x28b,0x2e59440,0x659140,0x10c200,0x65b4c0,0x6db4c0,0x40020c,0x2ab0c20,0x24b0c20,0x2a70c20,0xb7,0x3edb4c0,0x1a3,0x2e9a180,0xc9,0x35,0x5f,0xc20964,0x303,0xe2c920,0x1470ca0,0x157,0x24b,0x22b,0x218ea88,0x2ab2480,0x189,0x69a180,0x185,0x3a68a00,0x2aa0400,0x191,0xc5,0x671440,0x2d,0x9f,0xa209a4,0x67,0x24b0c60,0xd3,0x9a2180,0x21a4920,0x2ea4920,0x3a48200,0x2ea4100,0x2a68200,0x258ea88,0xeb0400,0x154ea48,0x6b0400,0x51,0x233,0x2a88248,0xe3,0xc7,0x11649a0,0xcf34c0,0xc734c0,0x2a0c100,0x12f,0x3e58400,0x6f,0x253,0x3e59440,0x92ea88,0xcb,0x2e71440,0x218ea48,0x2a9a480,0x6d,0x2482a88,0x114ea48,0x2e0c100,0x8d,0x21a6a60,0x95,0x1442a48,0x2e64100,0x173,0x137,0x13b,0x1b3,0x193,0xdb,0xc209a4,0x2eb0c60,0x116492c,0x68e180,0x1162a68,0x1462a68,0x3a48400,0x221,0x1460c20,0x4d,0x31]⟩
def extraWords : Array Nat := #[0xffffffffffff0000,0x3333333333333333,0xbbbbbbbbbbbbbbbb,0xfafafafafafafafa,0xff00ff0000000000,0xeeeeeeeeeeeeeeee,0x3232323232323232,0xff00ffffffffff,0xffaaffaaaaaaaaaa,0xcccccccc00000000,0xff33ff3333333333,0xffccffccffccffcc,0x1111111111111111,0xff00ff00ff000000,0x8888888888888888,0xfcfcfcfcfcfcfcfc,0xffffffffaaaaaaaa,0xeeeeeeeeaaaaaaaa,0x33333333ffffffff,0x5555555555555555,0xffffffff,0xffffffff33333333,0xbabababababababa,0x3300330033003300,0xfefefefefefefefe,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0xcc00cc00cc00cc00,0xffffff00ffff0000,0xff00ff0033003300,0xffccffccffcc0000,0x55005555555555,0x3030303030303030,0x505050505050505,0xffaaffaaffaaffaa,0xffccffccffcccccc,0x2222222222222222,0xff33ff33ff33ff33,0xcc00cc0000000000,0x1111111155555555,0xff00ff00aa00aa00,0xff00ff00ffffff,0xfff0fff0f0f0f0f0,0xffaaffaa00000000,0xfa00fa00fa00fa00,0xffccffcccccccccc,0xcc00cccccccccc,0xfffafffafafafafa,0xeeeeeeee00000000,0xffffccccffff0000,0xbb00bb00bb00bb00,0x4444444444444444,0xff33ff3300000000,0x303030303030303,0xcdcdcdcdcdcdcdcd,0xf2f2f2f2f2f2f2f2,0xff00ff00bb00bb00,0xffffffffbbbbbbbb,0xff32ff3232323232,0xcd00cdcdcdcdcd,0xffff0000,0xffffff00ffffff00,0xffffffffff00ff00,0xffff000000000000,0xffaaffaaffaaaaaa,0xc8c8c8c8c8c8c8c8,0xcccccccccccc0000,0x101010101010101,0xabababababababab,0x33ff33ff33ff33ff,0xeeaaeeaaeeaaeeaa,0xcccccccc88888888,0xfcfcfcfcf0f0f0f0,0xfefefefefafafafa,0xb0b0b0b0b0b0b0b0,0xff22ff2222222222,0x3300330033ffff,0x33003300333333,0xffff0000ffff,0xffff,0xffbbffbbffbbffbb,0xffbbffbb00000000,0xffbbffbbbbbbbbbb,0xaaaaaaaaffffffff,0x11111111ffffffff,0x5555555500000000,0x33ff33ffffffffff,0xeeaaeeaaaaaaaaaa,0xff00ff55ff55ff,0xaaffaaffffffffff,0x33003333333333,0x3200320032003200,0xffffffff32323232,0xff33ff33ff333333,0xffbaffbababababa,0xff00ff0032003200,0x3332333232323232,0xaa00aa00aa00aa00,0xeeeeeeeeeeeeaaaa,0xfff0fff0fff0f0f0,0xfff0fff0fff0fff0,0xaaaaaaaa00000000,0xffffffffcccccccc,0xee00ee00ee00ee00,0xfaf0faf0faf0faf0,0xee00ee0000000000,0x550055ffffffff,0xbbbbbbbbffffffff,0xf000f0f0f0f0f0,0xf000f0f0f0f0f,0x333333333333ffff,0xff32ff32ff32ff32,0xfa32fa3232323232,0x3333333377777777,0xff30ff3030303030,0xfa00fafafafafa,0x5500550055005500,0xaaffaaffaaffaaff,0xffffccccffffcccc,0x3333333300000000,0xcc88cc88cc88cc88,0xeecceecceecceecc,0xcccccccccc00cc00,0xbb33bb33bb33bb33,0xbbbbbbbbaaaaaaaa,0xbbbbbbbb33333333,0x1010101010101010,0x30303030f0f0f0f,0xcc88cc8888888888,0x101010105050505,0x5000505050505,0xaafaaafafafafafa,0xff00ffffff0000,0xff32ff3200000000,0x33ff33ffffff0000,0xff32ff32ff323232,0x45004545454545,0xffffffff0000ffff,0xffffaaaaffffaaaa,0xaaaaaaaaaaaa0000,0xffffffff11111111,0xffffeeeeffff0000,0xff0000ffff0000,0xfafafafafafaf0f0,0xf030f03030303030,0xff11ff1111111111,0xff03ff0303030303,0xfc00fcfcfcfcfc,0x1111111111115555,0xcc00cc00cccccc,0xff00ff00ff0000,0x55005500555555,0xfabafabababababa,0xaaffaaffaaffaaaa,0xffff3333ffff3333,0x3322332233223322,0x3333333333330000,0xff11ff11ff11ff11,0x11ff11ff11ff11ff,0x3377337733773377,0x1133113311331133,0x1155115511551155,0x22222222aaaaaaaa,0x30303030f0f0f0f0,0x33330000ffff0000,0x3333333333ff33ff,0xeeeeeeeeeeaaeeaa,0xaa00aaaaaaaaaa,0xeeeeeeeeeeeecccc,0xba00ba00ba00ba00,0xff33ff33aa22aa22,0xffaaffaa33223322,0xffaaffaabbaabbaa,0xaa22aa2222222222,0xbbbbbbbbbbbbaaaa,0xbbbbbbbbbbbb3333,0xeeeeeeee22222222,0xff11ff1100000000,0xff00ff0011001100,0x11ff11ffffffffff,0x32323232fafafafa,0x1155115555555555,0xf2f2f2f2fafafafa,0xbabababafafafafa,0x33333333ffff0000,0x1010101050505050,0xcceecceeeeeeeeee,0xf0faf0fafafafafa,0xccfcccfcfcfcfcfc,0x50005050505050,0x3377337777777777,0xf000f000f0f0f,0xffb0ffb0b0b0b0b0,0xfaf2faf2f2f2f2f2,0xfefefefebabababa,0xff01ff0101010101,0xfe00fefefefefe,0xfa00fa00fafafa,0xccdcccdcdcdcdcdc,0x3323332323232323,0xbbbbbbbb00000000,0x3330333033303330,0xba30ba30ba30ba30,0x1111111111551155,0x1111111111113333,0xff10ff1010101010,0xa8fca8fcfcfcfcfc,0xaafeaafefefefefe,0xef00efefefefef,0xccfeccfeccfefefe]
def p9u3d0 := pageBank extraWords 12 1 8 #[0xff]
def p9u3d1 := pageBank extraWords 11 15 15 #[0x6fc2ff8aff09de1bfcaff157e9f7c6ff8def1aee05fc0bd8a7f14fa]
def p9u3d2 := pageBank extraWords 10 78 24 #[0x214be0a14fe1414fe0056fe0075fe0814ea0c14fa0034fe2802fd2802f50214ba0a14fa1414fa2856fa2875fa2834fa,0x202be0a02fe1402f60802ee0c02f60003fe0415fd041bfd041aed0202b60a02f60802e60602f60415f5041bf50002fd,0x21bbe0a1bde081bee0c1bfe0076fe3615fd021b9e141bde081bce0c1bdeec1bde021aae0a1aee141aee0c1aee3415ed,0x2153e0a157e14157e003dbe0815ee0c15fe0054fe2a3d3e08156e0c157ea8157e0a4fbe144fbe008abe084fae0c4fbe,0x50be02053f0009ff0008fe020a3f0012ff0013fe0204af0a04ef080aef0022ee0206bf0a06ff000dfe]
def p9u3d3 := pageBank extraWords 9 169 30 #[0x3a80bf406802f5000037f442802b550a00bd40ac02f503a80bd40040df5102850e802808f9105050e802813f910a158e842834ba50a0d3e800614f9,0x9053e802813fd000958f840814aa502053a901414ea103052e940c14fa0008d2f800a34fe0020d3a800003fd10a00af542802fda0a00bd40ac02fd,0x301057d40a802f500980bd44041bb540106f94c041bf503b00bd400202bd00280bf401402f500200bb400c02f5102850f801214fa00a023f4414143e,0x60106b940061aed102808d801202f600580bd800408f510200a9940802e600101f9800422e510180ad940602f640180b8840415350010f6d500415e5,0x180bd4404153d501055f40043dbd401057b580415f5001857f40a802fd00004ff44041bbd40106fb58041bf500186ff40ec02fd10106ab54041aed,0x102808f801202fe00002ff800408fd105008d802402f610200ab940802ee40500b9800007ee00108bb440c02b650300bd800203be00280ff800803ea,0x10206e390141bce10306e7840a1a2e00486bb803408ed105068b80241aee00986bb440c1aae50306bb801a1aed10d054b5434156d60d057b40a81aed,0x45012b940c4fbe04501af840a1b1e00486f784081bae50206f3840c1bbe50306f7801a1bfd10d854f503615ed60d857f400008fd10506c780241bde,0x102054b9408156e405055b80083dae011057b440c153e503055f800c3dbe006857f4002543e40a8f4b982a3d3e00493ef80244fbe50213eb90144fae,0x2142b840a042f002023b84080a2f00204fb800222ae00288bb801422ee0000dfb800c50be102818fc00c08fe000836f800a0dfe004855f8024157e,0xa503e000824fc00020fe000820f80002ffe005140f8002123f0000a3f8002133e]
def p9u3d4 := pageBank extraWords 8 189 38 #[0x836f40000a0dfd2050a008d40242802f100b0a00bd4004ac023500101036d4014040df50010a020e40002820f90010a04ce40002828f92050a0d0e80506808f900101852e40140614f9,0x60a023e40040a343e000048d3e80006808fd001020d2a80140834ea0000080ef40000a03fd0000200fa481428023d0090a00be48282802350120a00bc4004ac023d0011a00ad40146802f5,0x10200ab40140802ed0040500b940040c02b50050300bd400412143a0010a020f40000020fd00109050e800428133d000000a3f481408142a0040a023a481014142a0040a04fa48140c143a,0x4010f6940080e15e520301054d400c043db58030105784004a8023500109808d40102602e52040106e940080e1be52030106ed600c041be100102808f40001202fd00105008d40002402f5,0xb0200b980100408e50010101e980140407e60001b80b940040422a50050108b948140602360090180bc80001603f600301023d48100602a2a040180b880000607e20030108b84810041525,0x2060106ed4004061bbd0040186fa4814041a2d0090106bb4000161aed2060106a96818041ae50010186ab4014061aed00104808d80000420f500105808d8000042ff500101020d4814080226,0x50180bd40100602e120401054b681004156d004010f6b40000e15ed20601054d4018043db500101854f401406157d000018f6f40100615e90012a008f400002133d0000204fb4810041bad,0x20405008980000207ae0000281fb80000407e50010108ab40140422ed00a0108b948140c023600601023d40040a033e0000480fe80000608fd0010200ea80140803ea0000188ba40040602b5,0x60d023b40041a1aad0050686bb481834152da060d055b4004a81a2d00104808f80000420fd0000082cf80001602f500101020f4004240236000010a3d481408022e00005813b80100408ed,0x10686ef481036152d2060d854f400002083d00002023b40000c08fd0010906c78810141b0e00104868b80003420ed0010d020b4000342fed00109068b8000501aed00109868b48140c1a2e,0x988bb40000237ae000028dfb80140c503e00103020f80040a0d3e00006823f400444152d00511055b40006e15ed00106854f40141a157d000068f6f4004121b1e2050206c388140c1b1e,0x12503e00000880f8000022f3e00009140f800002283e00502140b800408082e000020bfb801014502e0010204cb80040a222e00011023b400414222e]
def p9u3d5 := pageBank extraWords 7 115 45 #[0x901fc800010200ea4000281007d20082428023900424140118802051a008d400048d005e2000040a0d3d004121401188020b0a008d401028081a6a000042820390000214141c802141a020e400000d041f200814061439,0x404070dd2c08030106e84000181c37c20000412023d0000212011a8020502008b40102028044a008140c02350000001101e80000008a0f401020501052008102813290040c14041c800011a020f401028106854000040a033d,0x1602117280000018bfd40101808106b0281006022201006020470800010181e88000280c0fc4000006e03e10040602115080a030108b84010101c2a4a000080e3da581006020a9080803010f684000181c2bc200810260225,0x412020d16800020d083b0000082c345b02818041a250040a030d16800090186ba40000808406a00004042f350041604011300004010bf940102008104a0081404072600004070472800011b80a9400028dc05ca00814042225,0x8030474800010188aa4000280c45d20081406023500012030178800000580fd4010200c0542028100602e1000000303f08000103854b4000281c2ada0081006152901408030ab480004018f6a40000810265a00810061ba9,0x202141a8000105810b8000581005ca0081004082d000020503970000003823b400008080f4a000140407e50040a021116800000588bb4000108811d8008280422250040c02041a8000001883e4000080c107a0081408032a,0x213111680001028dcb800000dc11da000041a083d00002370a96800051b855b40000810105a000040c083d000021a1016800010d0bcb400008a0345a0081834082d0040a0d0d168000d0d023b00000808407a00004160235,0x1020bcb80000888105a00000442fed]
def p9u3d6 := pageBank extraWords 6 32 45 #[0x40802179280202038209401028dc044a000dc0408e40041602111280002110bf92040180810420081406072200006070470800011b80e8400028dc07c30280c04222100406070a9080003038f684010181c374200814080329,0x2221796800011b820b4010686810580082c08022500002070416802050101c94000082c445a0080844082c004080304148020501888a4000188811d102810060221000020303d0800050181f84010106840580000c3420e8]
def p9u3d7 := pageBank extraWords 5 7 36 #[0x80c4408288140607218dc040824808442f2480c0e08218146e03210dc0608e0]
def p9u3d8 := pageBank extraWords 4 1 36 #[0x8dc060820]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 24 16 #[0x11fe3efe77fe8bfe65fe1cfe0cfe62fe23fe10ee04fe04ee0ffe06fe02fd02f5,0x40fe01fe01be05fe3ffe0afe67fe66fe]
def p10u2d2 := pageBank extraWords 10 156 25 #[0x11017a811e3d45805ea7c02f58b017acd80bd59405eac402f523017a81063d49805ea0802f50401728108794084bea0602f5,0x4017e8200bb40843da1e02fd0f017a8300bf41805ea0425fd03017e8000ff50005ea0202f501015a8280bd4fc05eacc02f5,0x11017e8b00bf4f805faee02f58b017eb280bf47005fa3802f50c017e8600bd58805fa4602fd020c7e9300bf44005da2002e5,0x23037f0c81bb80033dc2006ee04037703037f4001bfa8002fd01017e8080af41405fa7e02fd0a017e8500bd59c05eacc02fd,0xa07ff0603ff8101fd48006fe01037f0081af8140dfc7e06fe0618ff000c7f81815fc2206fe3e037f031a3f81839fc1806fe,0x1027700812b81409dc7e04ee04057733813b84409dc7c04ee770277020b7b81039dc1804ee2302770210bb8041f7c0a0ffe,0x3d7f0088ef80059fcce23fe1111ff001e7f804215c0a10ee10057708843b84039dc0036ed01025f02813f81015fc8004ee,0x1335f000a7f80091fc02113e1102bf00996f804397c0027fe110e7f0011ff8008dfa020cbe0c02ef08833f804c57c0069ee,0x902ff00027f81411fa0008fd003dff0082af80414fc020a3e05053f1902af800657c920aee12057f0004bf82827fa0013fd,0x21ff0083af8041d3c0243be01465f00816f8040afc02053e1d02df00076f8ac0bdc5c05fe]
def p10u2d3 := pageBank extraWords 9 531 34 #[0x6480bd4e80602f5110180bd4580602f53e0180bd40c6602f5510180bd48c0602f50301063d4980602f5032580b94100602f1040180b94100602e10301087940c0425f1,0x10108694140421e5620108794083021e5000b80b94002e02e10101096d4140425f52601097d4084225e5001c00b95000602f5010180bd4040602b5050180bd4fc0602f5,0x400200b94040802e5010200a94140802e53f0200b94440802e504011e394580802e53e0200b966c0802e5041680b948c0802e5040106394980802e5040101f94000407e5,0x11180ad4005802f5111180bd4584602f50001273d4040418b5050106354440418f51601063d4044c02b5001a80bd4444c02f5161300bd4040802b5050200bd4000407f5,0x13300ad400fc02f5001480bd4042202351102809d4040478b5003e80bd4003c02f5000f00b54042c02351602809d404ca02b5000132bd404c402b5003480b9400f802f5,0x200fa4000c03f9010700ad4041c0295014600ad404049db5010280ad4040a02750102808d4740a02b5000e80ad4ac0a02e5090280bd4001202f50b0280bd4001602f5,0x80ef4000a03fd001f80ff4001403fd001d00ff4002203fd001f00ff4003803fd000600ff4000633fd002880ff4004603fd000800fb400064bed000200fe4000803ed,0x300bd4040602bd050180bf4280602f5000b00ff4700602f50c0180bd4000618fd001300ff4400602e5040180ba4000621ed060180bc4000625f9002000ff4000203fd,0x110300bd4580c02f53e0300bd418d002f5230300bd4180418f5260300bd4640c02e5000c80b94100c02e5060108794040425bd0501097f4280425f50c01097d4007002ed,0xf0108794000602f5010300af4140c02fd060500bd4183802f50c0300bd4003202ed100300b95000c02f5010300bd4040c02b5050300bd4fc0c02f5061880bd4006202f5,0x101086b4140421ed0a0108794700421e5000b80bb4002e02e9010780af4141e02fd0a0780bd4301e02f5040780ba4000003fd010780ad4141e02f5260780bd4101e02e1,0x40500b959c0802e5110200bb4580802ed3e0200bb5dc0802e5041680bb4103802ed040e00b94300802ed0c0200b948c0802ed0401063b4980802ed042100b94000407ed,0x100500b94403802e5010800a94142002e5110800b94582002e5100106394040802bd050200bf4101402f5400200bb4040802ed010200ab4140802ed3f0200bb4101402ed,0x160600bd404c402bd003480bb400f402f500001f3f4044602bd001600bf59c4602f5111180bf400f202f50101062f4140418dd011300af4006a02fd010800ab4142002ed,0x10b008f4580a027d013280af4043802bd001380bf4008e02fd010e00ad4004e02f5110e00bd4583802f5002380bd4041802bd0c0280b74041802b50c0280b54441802f5,0x105008d414140275320500ad4006402b5490500b94481402f5000900bd404cc02bd00001fbf4005202fd002400bd40422023d1102809f4003c02fd000f00b74001402f5,0x102809f4040a023d1d0280af4003a02bd2b0280bb4b80a02f5090280bf4001202fd000580bf400f602f50105008f41414027d001900af4002402fd010500ad404140275,0x46837f4007c0dfd000e037f400180dfd0011837f4013c0dfd0008037b400080ded00069ffb400060df9002180bd4041c02bd010700a74048602b5014600af4040a02bd,0x30dbb4040806ae050201bb8000831ee0103036f4140c0dfd0018837f400d00dfd000c837b400800dfd0000837f400020dbd0002837f4007e0dfd0005037f400220dfd,0x311bf4041806be0c0281b78044606be001601bf8043206ae050c81bb8003231ee0003113b4000219ae0002867b800320aee000c873b8000044ed010801ab8142006ee,0x3157f40002313e0000157f4040c0a3e0503029f8006406be000304ff4005206fe000004bf80422063e1102819f8040c68be00031abf8000c9ffd0103072f8000c27fe,0xc0203fa8041c06be010701a78040a06be0102819f8040a063e1d0281af8003a06be2b0281bb8b80a06f6000481bf8140c08fd0003023f4040c313e05030c5f8011c06be,0x106012b8300a04ce0111812b8005804ee010210ab8140842ee010283cf800120ffa0007823f404140f3e000784ff404180fbe0c0283f7804080faa050203fa810140fea,0x502029b8c8080aae0019012b800940aee000204bb8101413ed000204fb4005204ee0002123b80422042e1102811b804082dae05020b73804081cae000209fb8000846ed,0x10701238040843ae0102812b8040a046e0102810b8740a04ae000e812b8006005ee2e02813b8001204ee0502023b4000808ed00021efb804080aae0102029b804080a2e,0x1102841b804201cae000809fb8002046ed00008dab4000a36ed00050dbb4002236ed000e0dbb4000045ed0102810f8000808fd0102028f8000813fd000210fb8041c04ae,0x9eaf80000a1fd00008b0f800006bfd0000027f80422233e00009e6f80000a0fd0102840b8001210ee0008023b404200a2e0508029b8002012ee000804fb40422102e,0x8821f40002273e0000163f8000057fd0108870f8000247be000028bf4000246bd000891bf400001fbe010601478001809de000602374001829de0108830f8000269ae,0x1904ef4009213ed000904ff4000213bd000084df40002133d000284df40026a5bd0009a93b40026a3fd00001b3f4000059fd00001cbf40002293e0000920f8000a487e,0x5021f400020a3e0124828b8001480ed0109028f8006412be002484bb8001428fd000084af80002127e0000848f8000a127e002504bb8002428fd00000a3f40414133d,0xe822f4005608ed0017023f4001208fd0000822f40002087d0000820f400108fbd00041b7b400102ffd00042a3f400005afd000029ff80000a6fd010702878003a0a3e,0x29bbb4045c053e000296ff40412053e000e826f8005609ee0017027f8000a20fd0000826f80002097e0000824f8006009ee0000207f8001220fd0000083f4040a083d,0x892f8000241be00008aaf404c80e8e011203a7804820e9e01070aa7400022a9d000710e78000263be00009bef4000290ae0000aa6f8041c051e0000814f80456052e,0x63fe00001bff4000264ae]
def p10u2d4 := pageBank extraWords 8 899 42 #[0x7c040180b8420b40602e108031980b8688100602e10803010638530100602e100040181f84000c0407e100000181f84080c0421a50a030108794000c2e02e1020301096c4280c0425f10003108978400e00602e1,0xa032580b9408100602b10a040180bc400000607f102040180a9428100602e522040180b8518100602e100000181f9600100602e102040180b8408100602a10a040180b85f8100602e174040180b84b0100602e1,0x21601808d4b01406027502031980ad4280c6602d5003a1980bd409440602b500520180bd4088c0602b5002c0180bd4888c0602f1020301062d4280c0418d502260180ad400d40602f500161300fd4080c9602a5,0x530180bd448140602f100090180bd400240602f1000b0280fd4002c0602f500000580fd400e40602f500390180b5408e8060235740501809d400a40602f5021101808d48814060275001e0180bd400780602d5,0xb01097d400009802f5022601096d408084225a50a02108979400047002a500051c00b9400000407e5020e0180ad4083806029502050180ad40814060275020501808d4e8140602b5001d0180ad558140602e5,0x2039739401c00407e50205010849400240421e5000b01087940000e602e500006580b9400042e02a500050b80b94005c0418e500010b80a8400142e02e100175500b84005c0418e100170101f840814042535,0x2c260200b9408100407a50a040101f9400b40407e500400101f9400040407e500010101e9400140407e5003f0101f9400440407e500160101f9401740407e5003e0101f94008c0407e500020c01f9400980407e5,0x2205020099408100478a500043e80b8400780802e5001e0200b1408580802252c05020099408105a02a50a041680b14088c0802a5002c0200b9408100418a50a040106314b0100418e502260200a9400d40802e5,0x10101ed400140407f5020e0200a9408380802850204012769408140802a50205020099408140802253a050200a9400740802a500300280b9400240802e516050200b94002c0802e500290200b940844080225,0x5600bd40858460235001616009d40004049cb502050106054084404183522050106154085804183500011a808d400015602f5021113008d400446a027500000580bd408584c0235020502008d4002c0802f5,0x105809d40004160235000b4880b94002d5c02f500013f00ad4000452023500013e80ad402b43c02d5000b0f00b5400043c023500010f008540004d202a500013e00ad4000458023500000480bd40844460235,0x15780ad408380a0215000102808d408ac0a0225020902808d400741202b5002b0480b9400041202b5000104809d4000412023500300480b94082c0a0235001d0580ad400ac1602e500090580bd400041602b5,0xc0200fa400100633e900510200fa400108403e100000185fa400040c03b900050300fe400003203e900013200a9400048202b500012f00ad409901c028502410700a5409781c029500014800a9400056002b5,0x10200ee400140803f900010200eb400140803ed00110200fa4008c0803e900400200fa400040803e900010200ea400140803e9003f0200fa400101403e9003a0200fa400f80803e900041680fa400103803e9,0x10e00ef400004e03fd00002380fe400041803bd000c0280f7400040633bd0005018cf740004a203bd00002900ff400044603bd00001600ff400444603f900010800eb400142003ed00010192eb40014064bed,0x2980ff400240a03f900000480ff400001203f900010500cf4001414037d00001900ef400002403f900001c80ff400007203dd00011d00cf400e80a037d00001480ff400009003f500010880cf400440a037d,0x501887b408180602b10a060180bc400640602e1000101896e400140625f900001c00fa400041c03bd00010700e7400040a03bd00010280df400040a033d001d0280ef400003a03bd002b0280fb400b80a03f5,0x101862f400140618dd00011300ef400006a03fd02100180a9428400602e502040180aa428100602e9080a0180b8400580803e9081c0180b8460100602e1000401863a400980803e900000181fa400040621ad,0x90180be400001603fd020a01808d4282806027500320180ad400480602f100000f00ff400003c03dd00010b00cf400580a037d021c0180ad4009c0602f500470180bc408300602b518050180b5400581803f5,0xa040300b9400106202e50206010869428180421e5020501094f400009802fd020a01094d400016202f5020c01096d460140425d500011c00ab400147002ed00380500b9400040c02b500050300bd4081406023d,0x2c0503009d40818d002b500063500bd4088c0c02b5002c0300bd408180418b50a06010635408980c02b500350300bd408640c02a50a190300b9400646202e500010c80a9400143202e50019010639408100c02a5,0x3a050300ad400740c02b556050300b9400240c02f5000b0300bd408186202350a0618809d402380c02b5000118808d400a40c02f500000900bd408440c0235220503009d400780c02f5001e0300b5408580c0235,0x320300ad408183802b500061380bd408300c02b518050300b5400043202ad00050c80bb400641402e500190e00b9408400c02a50a100300b9408380c02b5020e0300a5408140c02b5020503009d408140c0235,0x90780bc4002c1e02f502260780ad408101e02a10a040780b8530101e02e1000f0101f84083c0421a50a0f0108794005c1e02e100010180ad400140602f500040180b8408140c023d020605008d42818140275,0x1c0b80b84005d5402e900190b80b8408141e023d00090780be408281e0235020c0780ad460141e02d502040780aa428101e02e9080a0780b8460101e02e100000080ef400000a03fd00000200fa408141e0235,0xb01fb400700407e5000c0101f94081404212d000901087b400001621ed00003980bb408280421250012010879400042e02ad00050b80bb400282e02e5001c0b80b9400042e02a900050b80ba400282e02e1,0x20c0200ab460140802cd020c0200a9460140802c52c0c0200b94088c0802ad002c0200bb408100418ad0a04010633408980802ad00350200bb408108402a50a042100b9400040407ad00050101fb400280407e5,0x290200bb400109002e5021102008b4881408026d001e0200bb400780802cd00040500b94085808022d2c0502009b408105a02ad0a041680b3408103802ad00041380bb408103802a500041380b94b0103802e5,0x300280bb570140802e500090200bb4002c0802ed00043d80b94081014022d0a0405009b400c80802ad02040500a94081014026502040500894281014026564040500a9400c80802a5004a0500b9400102402e5,0x2205080099408582002252c05080099408400418a50a100106314081408023d020405008d400108602e5020e0200ab4083808028d02042180a9408140802ad020502009b4081408022d3a050200ab400740802ad,0x21111808f40004f202b50205010607400240418dd00011a808f4081420022d00090800bb408401402250a10050099400402402e502100e00a9400404e02e50205080089400242002e5000b0800b940844200225,0xf80af408300a021d000c0480b7400003e02b5020c028085400301202d5000c0580b5400305202d5021106008d400303c02d5021606008d40004d202ad00013d00ad40000027cbd000116008f400001202fd,0x9faf4000452023d000124008d4001490027500010f008f400043c021d000105008d400044e023d00002c00bf400048e02bd000113808d40000b002f502110e008d4085838023500012380ad400588e02f5,0x4080bd4000416023d00005380bd4000424023d000509009f40838140215001d05008d40924140225021205008d400c82402b500490900b9400042402b5000109009d40004240235000509009d401282402e5,0x13180ad400052002ad00015480ad4000002b0bd020e028087400040a023d022b02808b408b80a0235020902808f400741202bd002b0480bb400b81202f500010480af4000412027d000104808f400c01202ed,0x108036b40014200ded000102036b40014080ded0001069feb400141a7fed000101836e40014060df900003180bd40004c802ad00011200ad400048202bd02640700a3408901c029502410700a740038860295,0x505035f40000640dbd000014837f40004220d3d001102835f40001660dfd000146834f402340a0d7d00010e036f400004e0dfd000106036f400300a0ddd000111836f40000580dfd00014f036f40001640dfd,0x134036f40000d40dfd00010c836b40014320ded000107036f400041c0d9d000102836f400040a0d7d000102834f400740a0dbd00000e836f400ac0a0ded002e02837d40000120dfd000049037f40004140d3d,0x2913b400001444ed00000e113b4081420062e001003023b400040c36ad0005030dbb400000c45e9020502018b800100c08ed0001020c4b800000855ed020503034f40004620d3d000518835f400011c0dbd,0x116018f800000c6bfd02050c818b800640c08ed00010c8c4b800003255ed000103112b400140c44ed000018913b400040a192e00000c823b40004320a2e00000c84fb40004321cae00000c91bb400000244ad,0x10304cf400140c137d000003167f400000028fd000114818f8000002123e001103021f400040c6a3e0000032d3f400040c9fbd00010309cf800000c57fd00010311af400003e06be020c028187800300c08dd,0x20503020f400740c08bd002b03023b400b80c08f5000103022f400040c087d000103020f40018108fbd0006041b7b40018102ff500000316bf4001862087d000103154f400140c557d000000954f4001814087d,0x40784fa40830080faa18050203f2800044806b60001030aaf408901c0696020e030aa7400040c2a9d020e028187800040a063e022b02818b800140c6eed022e02818d800140c5bf5000104818f800000c20fd,0xf812b808300a040e000c0202334000458042e0000021afb4081408422e000421023b400001e20f9000107820f400041e133d00000f83ef808300a0f1e000c07823740814080f2a000407823a40810140f2a,0x10204db4000408132d00050204db4001026a5ad000009ad7b40000086ced000002167b400000872ed000114810b8000408482e001102021b40814082d0e00041682334000408272e00000215fb400040846ad,0x41d3b40010102fed00000216bb4000008a6ed020e02028380074080a2e000405021b40004080a2e000125028b800001482ed000102048b800000828ed02040504cb400c80813ad00002504fb400040813ad,0x20e028103800040a042e000118014b800000a83ed022e02810b80014085bed000104810b800000820ed020502020b400740808ad000018023b400b80808ed000102022b4000408086d000102020b40010108fad,0x10e0dab400004e36ed000000916b400000a45ed000005117b400003845ed000102020f4000408133d0000021bfb400044804ae0001020aab408901c048e020e020aa340004082a8d000e0210e380004086fad,0x80a3b4000420132d00050804db40000206ced001108021b4000420272e00000815fb400042046ad0001028d8b400001236ed00000024fb4000414362d0005050d9b400002436ed0001088d8b400440a366d,0x608374000418081d00000616774000418291e000000a86f40000026b3d000000083f4000002093e000000a82f4000412102e000008083b4000420082d000000253b40000205aed001005021b4000420122e,0x5c04fb4000426a33d00005b84fb40000026c3d000000964f4000002723d0000029c9f4000090087d000000960f8000000b6fd00000095cf4000002a2bd000108918f40000004dbd00000f81478000418091e,0x125048b800002482ed0001090a0f400009428ed0000008a2f4000002287d0000008a0f400000a287d0000142ebb4000492132d00010904cf400041c131d000009ae4f400003a133d00000084cf4000426a42d,0x368bfb4000410a83d00005e023b400017608fd000000968f4000000ccfd0001050a874000414802d000124848b800002480ed0001050a0f400006428bd0000248a3b400041c121e00000e848f8000024087d,0x104880f400006020ed000000882f4000002207d000000880f4000040beed000115820b400045c083d000104820f400041c081d000004214f4000002083d0001041b4b400017a08ed000042023b40004102f3d,0x1028a87400040a6e2d00010296cf4000456092e0000049bbb400045c093e00000496ff400040a203d00000e882f400005620ed000017083f40004120e1e000118024b800001283ed000000a04f8000000bffd,0xa62f400041cc08d00010713a74000448419e000107262740004c82a8d0001120aa740004822a9d00001525e74000454969d0000218aa7400001c639e000000a56f400001c6f9d000000b36f4000448051e,0x95fd000000b02b40000024ebd]
def p10u2d5 := pageBank extraWords 7 677 50 #[0x510181f8400000c0e5ce10000700181f8410280c042125001203010878400002c0621e50000730180b9400080c2e02a1000a030b80b8410280c04253100004c0180bc400080c4225a1000a0310897840008e00602a1000a380180b840000000607e1,0xa040181f840000b40607e10002030101e8400280c0407e10000160181f8400000c3007e10000260181f840001000607e10000010181f840000040607a10000050181f840000fc0607e100003a0181f840001740607e100003e0181f8400000c6607e1,0x3c040180b0410b010060221580a0401809841020b40602a114082d0180b0410200c6602a11408031980b0401d0106602e104a2040180a840290100602e1040803010628450200c0418c1044c040180a8401a8100602e1002c260200f840008100607a1,0x41c040180a041028100602a1040a040180984102810060221740a040180a8400e8100602a10060050180b840298100602e10016050200f840058100602e100000b0200f8401c8100602e10072040180b0411d010060221e80a04018098400f0100602e1,0x40a0401808c40000040607b10000050181fc41028100602250012040180b8400002c0803e50052040180b84108810060221440a0401809841118100602a10058040180b840000040607a50000050181f940000440607e10000230181f841070100602a1,0x22901808d400002c3c03d500021e01808d4000878060215040a0319808540008e866023500025201808d40008b00602350000090180bc410280c04181500023501808d40000001603f5040a0325808940003040602e50012032580b8400002c064be5,0x20901808d40008240602b100020901809c40008240602310060090180b8400082c0a033500001d0580ed40000ac1603e50000090580fc400082c0602350000010580ed40000041603750000010580cd400002d2203e500023901808d40008e4060215,0x4c010879400081470022500000b1c00b940000040407a50000050101f940009040602b10000012f00ed412083806029100025e0700e5410701406021500020501808d411581406022500025301808d4104814060231003a090180ac40158240602e1,0x2700101e940002180407e500005d3800b9400082404212500020b01084940008142e02250000002f80b9400002c2e02e50002050b8088400017c2e02e100000b0b80b8400085c0407a1000a170101f8400082c04253500000126008d4102808422525,0x1e0101f14000858040725002c050101d940001800407e50000600101f1400097404072500ba050101d9400088c0407a500002c0101f940008083007a5000a020c01f140000583007e50002260101e940000d40407e500020203972940028080e5cc5,0x20e0101e940008380407850002050101e940008140407650002050101c9400e8140407a500001d0101e940000240407e500000b0101f940000ec0a02e500003b0101f940000007602e50000290101f940008440407250022050101d940000780407e5,0xb3880b940008a40802250002043e80a840058780802c500021e0200894000878080205040a0416808140008b0080225040a04010601410b010041825000235020089400002c0802e5042c26020089410281004072500022d0101e940028b40407c5,0x2050101cd40009780802a504bc0e0200a140008115e02a1041c05020081400081408022500023002808940000140461e50002090200894105814080225003a0b0200a94000014e202e50000300580b9400082c0802a500020b020099400082c080225,0x23004808940000240461e500022b058089400082416023500020b070085400082d22022500000b4c80b9400082d5c023500000b6100b94000ab43c021500020b0f0085400000412023500000156008d400000556023500000105808d400082c080235,0x41380fa40008300803a90018050200f240008100633a9000a04018cf240009440803a90000520200fa40008108403a1000a042100f840000040617a90000050185fa40008140c03390000010c80ea40000143203e900022b04808940008241c0215,0x2050200ca400e8140803a900001d0200ea40000c00a03e9005c050200f8400014c0803e90002040500ca40028101403690000320200ea40000e40803e90000390200f240008e80803290074050200da40008105a03a9000a041680f240008103803a9,0x90800fa4000814064b2d0000006080fb4000024064be90002050200ce400081408032d0000090200fa40000a40803e90002110200ca40088140803690002230200ea40000b00803e900020e0200ea40008380803890002050200ea4000814080369,0x10480ce40000c01203e90000010900ce400000472033d0000011c80c7400000452033d0000011380cf4000000b003f90000012380ee40000003e03bd00020c0280c7400081406331d0000012900cf400000458033d0000000480fe400081420032d,0x11200ed40000048203b90002240700e540009041c039900020e0280c740000040a033d00022b0280cb40008b80a03350000012980cf40008240a033900001d0480ee40000ac1203e900002e0480fc400000412033d0000010480ee4000004120379,0x350200fa40000040607a90000050181fa40000280607e100001c0181f840000300607e100020501884b40000240621e90000003980fb41028180602310002190180a840028640602e100020501894e40000009803f90000011c00ea40000147003e9,0xb0200fa410202806022114080a01809840190100602a100001e0200fa40000780803c90002160200ca400b01408036904081c0180a8400209c0602e10418040180a84c028100602c1002c0c0200f840008100618a9000a0401863240008980803a9,0x20503008d400000416033d00021201808c40000043c033d0000010f00c7400089c0602350000580180bc400091c0602b100001f0180ad410601406021500020501860740000046a033d040a1001808940048400602e100000b0800f94102810060229,0x219188089400081432022500000b0c80b940008640418a5000a1901063141028100c022500020418808941028180421250000730300b9400000498023d00000158808d400007c0425b504180501094540000309802d50002051c008b40008e0140225,0x21905008940008643802a5040a1003008941070140c021504560503008940008240c023500020b03008d40008a40c023500000109008d40008780c023500021e0300854000818d4023500022c03008d410281804181500023503008d41028640c0225,0x50200fa400082c1e0235040a0407808840058101e02e1044c040780a8400083c0407a1000a0f0101f8410283c0421250002170780a8400285c1e02e10002040180a840028100602e100020613808d400007c0c02b5041805030085400081432022d,0x585fb40008282e02250002050b808a400017c2e02e90000000585fa40008282e02210000c30b80b840008642e02a1000a190b80b8400007c1e02b504180507808541028101e022904080a07808841060101e02a1300a040780b040000040803a9,0x1d80bb4000828040725000a0a0101d940000c80407a50000010b01cb40000580a076d00021c0101e9400009c0407e50000160e01f940008300407a50018050101f1400082404212d00000105884b40008480421250002050b808b4000000be02ed,0x20413808b40008104e0225042c040e0089400007c0802ad041805020083400007c0802a5041805020081400602c0802c500181e0200b1410b03008022500022c02008b410281004180d00023502008b41028108402250002050101cb40000001607ed,0x41c05020083400081408022d00023002808b411701408022500020902008b400082c08022d041c04050081400e81014022500024a050089400081024022500022902008b400081090022500021e02008b400087808020d00020405008941028105a020d,0x20c048085400083016021500020c14808540000583e023500020c0f0085400000412023d000209010607400082420022d00021009008940008404e0225000209080089400082c200225040a1001060140008900802a504480e0200a14007010860285,0x22402808540008ac12022d00022e04808d40008241c021d00023004808b4000005020235000249090089400083824021500001d09008d40009282402250000012c008f4000004b0023500021623808d400007c0a021d00020c048087400007c0a0215,0x149034f4000004520d3d00000159834f40000044e0d3d0000000f836f40008300a0d1d00000116034f4000005640d3d00020508034b4000814080d2d000205069fcb40000019c0ded00020501834e40000012403f90002242080a54000038c60295,0x3253b40008140c362d0000004981bb40000040c45a900000503117a40008100c082d00000102154b4000004d40d3d0002050c834b4000004480db500022407036540008380a0d1d00000102834f40008ac0a0d2d00022e02834d4000004120d3d,0x1031acf40008640c082d00000003317b400000432552d00020503110b40000018806ed00000118910b400000432082d00000000317b400000432132d0000010c91ab40000040a442d00000000313b400000414442d0000010e112b40008400c082d,0x103080f40008ac0c082d00022e03020d40008380c081d00000604214f40000040c083d000206041b4b4000818102f3500000103168f40000040c593d000000008a0f40000040cb43d0000010315cf40000000c4dbd00001f02818780008300c081d,0x7936f400007c0a0f1e00020c07820740008101e08290002040784ca400007c080faa0418050203c280060101e08c90000010313ad40008380c4e95000224030aa5400001854979d00022402818580008140c2a1d000205031b8b40008140c5b35,0x12504cb400083808130d00000409ae4b400007408132d0000010204cb400000426b52d000001021b0b400000408592d000001021c8b40008105a080d0000010215cb4000000084dad00001f028103800083008080d000001021acb400081084082d,0x205020a8340000040a832d0002050216cb400000408202d00000118020b40008b808082d00020e020203400001010852d00000102020b400000410742d000204040bcb4000000e82fed00000102168b4000810142a0d00000105208b400000408282d,0x1090d8b40000044e362d00000102914b40000001245e900000105114b40000002445e90000010e116b4000004084ead00020e0213a34000890082a8d0000041525e3400000454c68d0002041525a34000010862a8d00000e021be340008900a040e,0x2934740000003e091e00000106080740000003e081d000001061647400000002203d00000108080b400000002942d00000000343b4000004205a2d0000000033fb400000420282d000001081b0b400000420572d000001048d8b400000002932d,0x1368bcb4000001082fed0000015e020b400000576083d00000109200b400000492282d000001090a87400000424822d000001250a0b40000041c281d0000000e8a0f400000450ba2d0000015c04cb40000056e132d00000000ad8f400000000873d,0x10293874000004126e2d0000010496cf400000456202d00000117080f400000448091e000001048a87400000412832d00000000afcf400000460202d000001070807400000440be2d00000063883b400000448081d0000015e820b400000508082d,0x4824e9d0000011226274000001342a9d000000318aa740000001c959d]
def p10u2d6 := pageBank extraWords 6 243 54 #[0xa031981f0400000e86607e100002510181e8400001480607e100002030397284000280c0e5cc100002700181e8400002180607e1000005d3800f84010280c2e0221000005f0180b84000002c0617e10040a03108948401028e006022100000010181e8400000140607e1,0x2050181c84000e8140607a1000001d0181e84000014c0607e1000003b0280f8400000ec0607e100000001d80f8400000e40607e100000390181f0400008e806072100074050181d8400001800607e100000600181f040000974060721000ba050181d84000080c6607a1,0xa2d0181f04010280c040721000000b0181f8400000ec0602e1000001e0181f8400000780607c100002160181c84000b01406076100002030c01e84000280c3007c100002260181e8400000d40607e1000020e0181e84000083806078100002050181e840000814060761,0x416050200c84000e82c0803a100000053880f840105810060221000020b0200e84011c81006022100472040180804010f0100602210043c04018080605020b406020181408031980804012901006022181408030106004011a8100602210040a040181c8400008b40607a1,0x452040180884011601006022100002050181c9400000240607e100000290181f84000084406072100022050181d84000088c0607a1000002c0181f8400009780803a1004bc0e0200e060e028100602010040a0401808840118014060221000000501987840129810060221,0x25f0b80884000082c2e02210040a170101c8400000ec2e02e1000024c0108494000082c70022500002050101c9401048380602110046009018088400000240661e100002090580cc4000082c1c0315000000b4c80f84000082c3c031500002050181cc40104810060221,0x5010f39000008ec0407250000002038f39000000047602a50000000010f39000008a4040725000021e0101c94000087804070500002600101c940000980040705000022c0101c94010280830070500002350101c9401028080e5c0500002860101c94000082c2e0225,0x20b610089400008140461250000205388089400008c0160225004160e0200814000082ce20225004161e0200814000082c0802250040a2d0101c1400000051002a500002880700a14010701404070500002090101c94000082c040725000023b028089400000747602a5,0x45c050200c84000094c08032900002390200ca400008e40803090040a041680c2400008104e0329000001f0200ea401060140803090040a04018cc2400009480803290040a042100c84000081406172900000002f80fa4000081432032900002090118494000082d320225,0x18050181f04010286406022100002051c00ca4000089082039100002240280c5400008241c031900002300480ca4000007c0a031d00002090200ca400008a4080329000022c0200ca400008900803a1004480e0200e04010701408030900002050200ca400008c00a0329,0x20b0200ca40000878080329000021e0200c24010209c0602210003e040180a860c028100602010040a04018602400008d408032900002050181ca400000007603e9000020a0181c84000282806076100000320181e8400008700607a100000270181f8400008300607a1,0x1701227a0000000416172900002c30b8088401028642e02210003e050780854000f8101e02a18300a04078080401058101e02210040a0f0101c84010285c1e02210003e050300854000082c3202250040a190106014000f814042515000020c2600854000f814060215,0x1f0480854000007c16021500448050200814000f81408020d0003e050200814010602c0802050002c1f0200894010607808020500000010581cb40000000043cec00002270101c94000007c0407a500418050101c1400000000489ec00000010585cb4000097c2e0229,0x1f078207400000101e4da90003e050203c2801060101e080900000064d0aa6400008140c4e150000224030205400000000c873d00000050313474000007c0c081d000020503114a400008900a0d15000001f028347400000001ad1ec00002240480854000007c12021d,0x64083b00000005082f2d0000000049347400000003e201d00000000821cb40000011342a890000001690aa3400000058c968d00002050213834000089008080d0000000429d0b40000004e82f2d00000000221cb40000014084d0d000001f020203400000141e4d1d,0x4124e1d0000001120807400000058e202d]
def p10u2d7 := pageBank extraWords 5 56 49 #[0x47605019080001d1d80e840000280c79c00008ec060721000006071e700000011d80e840000000c79c00008e40607210004720303808002600181c840013000c0e0210280c6607010004a4030390840a0303970040014300c0e42000814060721,0x4120303908002290181c840011600c0e4200081406612100040a710190840a2d0181c040010580c0e4200000c043ce000043c03039080021e0181c04205018600e020008d40607210000028801d08002880700e0420e0280c0e0200094c060721,0xf81408030100800000018f3a00011380c0e4200007c0607a108300a0303808002240480c4422402810060200f8140803090000000344f4000205010f0900000e80879480008080e3c24000002021e5200023b0b808840000b80879c0000824066121,0x2c81016000a04079342401f0203c101200f82c080205007c0a02038280021701224a3e050203c040200007c980215]
def p10u2d8 := pageBank extraWords 4 6 40 #[0xf814060701085c043c200814063c200074063ca0080c0e3c200004063ca0]
namespace Cp9u3d8
def R := chunk book p9u3d8 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d8 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0x22480b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d8
namespace Cp9u3d7
def R := chunk book p9u3d7 p9u3d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe Cp9u3d8.safe ok
theorem c0 : R 0 7 0x87605a1d80b8920000b43b0160000580001600235016 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk book p9u3d6 p9u3d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem c0 : R 0 8 0xa024020000b20100180900a00c01084006014010000b23580b80901201c048090102140280901010c1c80405a0000b = true := by decide +kernel
theorem c8 : R 8 8 0x112401816005004020210020100b0048a000010c018d600c1080387c05a0080202d0ee2ac1c00504400842 = true := by decide +kernel
theorem c16 : R 16 8 0x803124030210020180b0060010f810c3780001410c0200b00a0102c00b00a1e82185e02e1780b = true := by decide +kernel
theorem c24 : R 24 8 0x180b8760100b4370170021b81680202e1b8058000860100b00800c03021 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk book p9u3d5 p9u3d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem c0 : R 0 8 0x20040080100200400801002004018010060008f8010020045d80509a3504d8d50020082180500200c02801006014048090be0087980500200c0080300e02404807004374018030be17c0106f0be0001680100200021 = true := by decide +kernel
theorem c8 : R 8 8 0x42680500010c0400100e02404809006024058030043c80080900a0140006f00200400805002014268021620040080100200400801006004008010004240084d0021346180010a1340202d00600816 = true := by decide +kernel
theorem c16 : R 16 8 0x20140080300a0040180500a024028030020008f80500200c0080300e014048050060040010900a0140480500a0140180500a014048e70aa0109a80500a0240280700a0140480700a0040210900a0144904300639c0185f0041bc419391ce30c6100010a0040084d00000037 = true := by decide +kernel
theorem c24 : R 24 8 0x20b4040030041641c8090040082c003072004068050020040480501a0340680d01a0340680c2ee0040080100a004028010982c4008010020040080100200c008061ba004028010aa004118000002c40080100201c00803002018588010f600021 = true := by decide +kernel
theorem c32 : R 32 8 0x80801202404809002024040b0012024508040b201c0380d00e01c0300700601c0780700e0188f80900e01c0300500601c0780700c3740380701a01c0180701e01c0300700e0188480900e00c0380f00e0180280618e0240480800e334008010120040480900c0140280901a024048090106e40080100200c0180700201858 = true := by decide +kernel
theorem c40 : R 40 8 0x2e00c018a00281bc2f8a005a00c01013000164378000222ac1c012012308000c602601c0100f012020428040220140280915602003003072024118080184d0088050f63345583801e090050c700a0100600b00a0240280900a0240280900a0240280d01a0340680901e038f2 = true := by decide +kernel
theorem c48 : R 48 8 0x2004378a403e7100b8bb0a82c00f8011400502c803006014018050060080e804026004001090dc044008a50580748f8220343180e80601e00c0401810a0200d8070120240480100a00c048080184200d8090080280c06f0060140180202e000048010020086e = true := by decide +kernel
theorem c56 : R 56 8 0x100600c01809006004268040443181102005a00c0180300600c0780300600c018030063540080029600c6a80008600c0184d0041642680204010c01801006004028030060140285f0020040011f00a0040180100a00c0201f0120142f8010020009a = true := by decide +kernel
theorem c64 : R 64 8 0x8050080981280501201404805012014048050120140680d01a030d180700e0340380700e0140180701201c0780700c4d40087700410c0380701a01c0380700a01c0780500a01c0311f002004008020b20240380700e0140380f00a014030dd00a0140480500e024028050020106e83901200821 = true := by decide +kernel
theorem c72 : R 72 8 0x5e01c018091400a84280805a01c0480500a0240400d0120007902d0120140200a0542140080109a1340002810a134028000861340085e086020148090120040480b012020130dc0520240285f00009042 = true := by decide +kernel
theorem c80 : R 80 8 0x200c048020660080d02d0080c06303300a010210300300501505900600c01805006004038010020186e8030040b42f02005a00c0102f0be000378011060e01702c0523984d = true := by decide +kernel
theorem c88 : R 88 8 0x80300200c00803006014028070020040010900612c2a82c0640e46109a0720040485e0b200c0480206e0080f02f0080c0638d700212c1603606a08c110b006e01c018080b20201a8090120240480804e0040480a1e40d40485e04a00037 = true := by decide +kernel
theorem c96 : R 96 8 0x40480100a02400805012014028090060040402226a01400805002014028050ee00c018090084240480300a00c0280900a01401803012020848030121d81d05900a0101d0420762981680301200c0480300617c0102218e004018030060040580300200c0103900a1308f = true := by decide +kernel
theorem c104 : R 104 8 0x2024048070120240480100e024018010104245786007a0880d8221080f40387c030164028770040e82c80700e0340380700601c0380700e018798010000b40280501201402805006014048050aa0108480500a24821 = true := by decide +kernel
theorem c112 : R 112 3 0x10960b01f01f0aa1504280901201c0480901200c0403c07e00c018090100c0a503f01005021 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112)))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 8 0x100603c0180300600c018050060140781900600c0180301e0140180501e03c0180301e0140c80500a0640100500a0142a8030100240135b00a010048010060040180100a0040180100a0240180901e0080180300473c0180f00600c018030060140180501e0640180300600c0280300a03c0180300606c0281900a0140c80301a0140280f0260200380268a0140200700a0040080300200c00801006004038090060240780300e00c011e500200c009351900147689b0440006e00500a0340180300e16001803004374038010000040680100201c0580d0020040380100e04c0080700e0140280700601c0322600200403801012024008010120006e = true := by decide +kernel
theorem c8 : R 8 8 0x100e00c0001101a01c0180100e02c0180100e01c0180701e00c028010060040380642004400807012024018030042c40080100200400801002004008030020040080001e00400813000034008010022ec008010260040180313402c002d700200007801002004008010020040080100204c008010060040080300200c001fa01a00400801002004008bb00a26c470f300204c00801002004008030020040080100200409801006004008010520040080302a0040080b01600c068030020a1768070060000580700e00c0080701600c0080700e00c0380f0020040380700c7900580100e0244780300200858 = true := by decide +kernel
theorem c16 : R 16 8 0x10120200e01b01201c0480701201c0480701201c0480701201c0481701205c0b81702e01c1880706201c0a8310a601c03815028cbc008090000640285500230c028090023680a80100800008804318064048010020140080100a00402013004424008010020040080100200400801002004008011760040081300200c0080100005c0080102600402801006034068005da0040001700200400801006004008010020040080100208400803002004018010008440280100201401801002014028030020040282901a014048190060040680500204c008030060240680500a0140e2d700e0040001500e0040681300201c0080100e01c6180100201c0580700e01c018070020011e01500201c008080260040085918200079 = true := by decide +kernel
theorem c24 : R 24 8 0x9c0180d00a01c0280111c2c40084d00408c00883070094110150440808484d00a58c410030726180901e18c0940280d00639c018070b201c018021e60201180700e0240480301201c418071ce39c9c80718601c618060386e01180900a014e088327239c608c00343cc038010000840680100201c058070020040380100e04c0080700c0740280500a0190802100201c008090120040001f00006879 = true := by decide +kernel
theorem c32 : R 32 8 0x80300200c0080300601c0280100600c0380505e014168050460100380c02e0141121101200c01805006024038030060140180901a00c028080520140381900a01c0480d01a0140480101202401813012020168046320140202d00a0040080300200c00801006004038050060240780300a00c018010008440180300600c0280500600c0102300a0bc0282d0080ac028c31862ec028223ca0140202b0020040480900a00c008050120740180500a0140180500a0140280903200c738590060140229500a0140380500a00c038050120bc0482d01230c068bb0100a4048223720140202900a0040080100a00c0280903a00c0280300e014028050120640180700a004028044a60040184b05809c768db1b608863 = true := by decide +kernel
theorem c40 : R 40 8 0x8070020040280206a0040603300201c0280300e0540080100a00c0380100e0840380704600c0380104201c0280700c0718103500200c0380100a0240080900a16400825000068a58010000cc0080100600c00801002084008010020040082100e00400803002018fd8070020001880101a02c0080700e0040080100201c1080700e0140180500c7901880100e0240080112a0005880100600c0080300200c0180300600c0284d00a0bc0200900a0b40282203003c0282244e0240180300a00c0480701200c01805006024018090060140402b00a01c0c80500e0201302500a1540480900604c0480805e011978050080bc0080300200c0080500200c0080500a00c0480f00601401803002000fd = true := by decide +kernel
theorem c48 : R 48 8 0x80300200c008030060b40080300600c0080304200c008010060140103f0060001e80300200c0026807e0b400817012004008070120040b81702e05c0b81702c0ec0181701e01c0b81702e05c0b25307200c038030060081e8030003181e83900205c0480100201c0481700205c0b81702e00c0b80f02e0581d81700e05c0b81702c94c0180100200c0080100200c0580300a03c0080300200c0580207200c008030aa004008030140d40180501e004000310080818c039012004008050020040280100a0000f10900202c00801002004008030060040080101600400801006004008010160040003300603c018010000dc0180b01600c063030020001b80100200400803002004008010020040080104200401803002018f2 = true := by decide +kernel
theorem c56 : R 56 8 0x200c0180300600c0180500600c1081b00600c0180300a00c02803018124018050060140604500a00c0d805018b040380700c12c7a80100201c0080700201c0380c0920240381700e0182180300e03c0380700e01c0380652a0340180301a05c0180301a00c0680f0060340604701a014068030160240680d0188440180300e034018030060340780301a0302280d00a0340480c31a01c0380608e334008010020040380100e01c0604501201c0b80300e03c0380608601c0380700e01c0329500202c008010020040580b002004018010020040081300200400803002004008010020a40180f00200c0080b00603176801026004008010020040081304200c028010020040080301e004018010020002080302a0040181500a00c0080b006031818010001040080100600c0180100600c0d8010060040180302a00403803002018fd = true := by decide +kernel
theorem c64 : R 64 8 0x109a014008cd15626c1c89e0240786e84d00217c668aa0ba0e44f8591343702d80301a00c0105700e00c0080700c3cc04059012024008090160240405500e2ac0304607a0e40304f00e30c0301c3c8164048050be000298cd1560e02b04d1800688f8050081502980501201404805012014048050120140680d01a030218cd0622a81d839062094180504fe0240404e09a0240380900e0240380900e0240380900e0240380902e05c0b81700e05c0383100e02c0383100e0c16b80303600c0180300600c0280300a06c1b80300600c018050060140d80301812c018050060140604700a00c1480500410181 = true := by decide +kernel
theorem c72 : R 72 8 0x3780101217c7a8a40da0b02f8bb0b03cc018020d60040080300600c018010060140d801006014018020ce00c0281500015c0180100e001348080d2024048090120202a80101202c038a500c1281f82d00e47c0382300c190fd069012178298011ea2941606723e090311090120203206301201c0480701201c0480701201c0480701201c0481702e01c0b81702e01c1880701601c0c81500e01c188300a0cbc0181500600c01805006014018020c200c0180302a0140181500a00c0180300a00c0280300a0182780301602c0281500cc0c018020c200c0180300600c018030060540280300600c0205f00a0040181209a0040080247a0040084d09a0002c8ab07016c4f0151340808f = true := by decide +kernel
theorem c80 : R 80 8 0x100e00c0107701a00c0180701e01c018030120240480700e01c0280f00601c031fa0ee00c0380301200c010750120086e8010020040080100200401801006134018a50041cc0182d00627c0000e072088fd8030041cc0080300200c0080100a00c0080300a00c0280f00226c00801006000fd80100600c0180101600c008030041bc0284d00a3f40207100a70c0289e01a47c0185444e0140207100200c0080300200402803002010368090060040280a0ba00c008010008440180f00600c018030060140180501e0640180300600c028190060140780f0060083580503200c028190060102d80500602c04803024d6c008010060040006e0d0164018a50060b40106b004184008ba06a088dc = true := by decide +kernel
theorem c88 : R 88 8 0x41680300e00c008030060005883900601c018030042040180018c2041c80102e0240080100e0240b80102e05c0b81702e05c0281701e05c0380500a05c0b81702c9a40280300601401803006014078050120640180300a03c0207f00a00c0207b0060083c80500600c058080ee00c0280501e0118c07f00600c0480300600c048030001d40207c23e00c0107b00600c0180300600c0180f00600c0180900600c0280f00600c0188f002001138070060083c80301a03c0180700e00c0180900a014038030160240380700c7903c80300e00c0188f01200058 = true := by decide +kernel
theorem c96 : R 96 8 0x101a00c0180d02e00c0180d01a00c06815006034060890120240480d01a014068030260311e8010060040080100658c010870003740180300e0340180301a00c06815006034060850120240480d00a030dc80700e018440870020040080d002004038070182140480702e01c0380500e03c0380700a0140380700e01955803002004018030060040080100a00c0080100200c1480d0060140a80100a004148010020340180100604c0480c5ae00c0780300600c0180300a00c0280f03200c018030060140180501e00c018030360140208300a0640180901a0140781301200c0934500a01041805002004008050060140481d0060140180700a0240c80300a0140080500889c1680300a01c018030120140186100600c0008100a010b0 = true := by decide +kernel
theorem c104 : R 104 8 0x264008070020240080012c254000901e6024040921220240380900e0240380900e0240380900e0240380902e0240b81702e05c0382106214c038070620c047806606034018030120140681700600c0480501a0340180d0360340608d00a0340181b01a0340281b0060240680c1120340480d01020997801006024008030020043680211600c010870084d4018030120140380d00600c0480501a00c0681b01a0341280501a00c0d80d00a0340480d01821406809018aac0380700c2304580101a0040080700201c0380d04a0240381700e01c0280300e01c0480701e01c0380700caac068030060340b8030060340180301a06c0680d0120140680501e00c0480d01a0310880300601c0680300600c0180d0360340680900a0140280901a030d1 = true := by decide +kernel
theorem c112 : R 112 8 0x14e00c0680300e00c008061620040084d000284418381441d84c8220004242680500258c410a50701d04b9861b828c0180d0060084f8060ba00c008061e6020508070120240480301202c0180300e20c030881020e40309d00c24c038e63f42840480500a000438830702784d0911cc4240480813826c0480701201c0480701201c0480701201c0480701205c0b81702e01c0b807032064038070620c02880706201c0932f00e004000990020040380b00e01c0080100201c0580100e0184980700a018f2 = true := by decide +kernel
theorem c120 : R 120 8 0x20040080100e0040180100e00c5280305a008548000820045d80d0446e4040b700e0240480901200c0080501202c0384b00c2343082d00c2cc0382300e089080b70122840008b0960b05a0b104a090798090102c85880900e0240380900e0240380900e0240380900e0240381702e05c0b81700e01c1883011e01c038210621498180700600c0480415e00c060a900601c0480500e064018030120140380302a01c0280700c1940480700c2740180100e0240c80665c2bc0180500e00c04803012020568090041884d8041545840180215200c0280500600c0180302a00c018030060140180500200c10807002004032270021ec008fd0582983c00b1b60886e = true := by decide +kernel
theorem c128 : R 128 8 0x10020040080100202c00801002004008010002f43d80310600c2a8030720083d8021821546d2530060086080100200c008010060040580100600405801002004018021760104a1fb00a00c0180500601404803006014078050120640180500600c0180501c2e40280903200c0480214e014040710060205180300a0140280e6e200400801002004008010060040380314a00c1680313e0085f80002e034111e50060085f803002004018010060040080300200c0280300a03c00807002004038004220040280017a0005b80014212c160b815e3088f0bd0060243684b0b20b0560bb1803705c80300a034018090042d4038020da0004f8070082a8b0 = true := by decide +kernel
theorem c136 : R 136 8 0x1920140680301200c4b80618831c0380500431c0680700a00c0380f00a00c0480300a00c0380700e01c03809032011080c700601c0480500a024020c418e0340280501a05c0280501a01c0680501e0340481900a0240480d01a034061e50020140080100200c0209b0060540180300600c0a81b00a0240280300600c02819006014018050060141e80300e0340280302601401807006081768010020040280100a0042684a1860b03f01823c30c0180900602402803006000528050041f08f = true := by decide +kernel
theorem c144 : R 144 8 0x40180500a00c0180300a0140280300a0245780819e0243007f13e024118050447ec0480819e0040280300a00c0480100a00c0480500a01404803002024048190081f10880503201402805012014048050120641e80500a064048050120140481902a0186480900a03c040cd00a01c0281500e0140a809032021ad805008334008050060140180100a0140180512e00c018050120140280501c7940280300a00c02803006014018050122bc0486101032c0689f01208c028223ca024040cb01200c018050060140180300a00c0480500a01401803012024048190088440281900a0140280900a0240c83d012014028050120140481900a0240280701a0240c8210120140780700a0540380502a0240c80868a00c008b9160320630791da08863 = true := by decide +kernel
theorem c152 : R 152 8 0x41680300e00401805006008588090060240280900e0240180701200c0480900a054048090120140480900a02404809012024048081a4a5402803006024028030083405880301e00c0180300600c0280300a03c0c80300600c0180f00a00c0280f01e00c0180f00a0106980503200c040d100a15401809006049ad80500834c00801012014028030020140481d006014028050060140280903200c02859006014022681a200c0680500e0140088e1620040080100200400801002004028031220043080105a0041680105a014111e500200400801002014018910021840082d0020b40082d012088c6 = true := by decide +kernel
theorem c160 : R 160 8 0x10120240080904201c0280901201c028070020040480100a004098050020206a80900600c0425300e01c030d61aa0040680101a0040080700e0341280900e05c0380300e01c0380700e01c038064d20340280301a05c0280301a0340680501a064028090060140180d01a0340680501a0140723d0020040080100a0140109b00a00c0380d00a00c0680d00a0340c80501200c0280301a0340680500873c0180500a0140180100a0140280300a0244880905a0243082d05a024168050447ec028050120140180100a014028030122440482d0121841682d0120b4028223ca00c0289105a2c41682d05a08863 = true := by decide +kernel
theorem c168 : R 168 8 0x4048081be024018030120140180900e0f40280900a0240480100e024048030020240481901094c040dd00e01c048090020240480715e0186b8610c201c118060ca01c111ce1ba024020d515e2d06d8240c60906e80300a244258b90963f42582218e014028930960b0640d814c09c110dd00600c2582c1b0318058db0443186c80301a0140389700a008620c70120f40480701201c0480701201c1e8dd00e0240380900e0240383d01201c1e80d00e0306b80707a0240381502a01c0383d00e019a2 = true := by decide +kernel
theorem c176 : R 176 8 0x20140280500a0240280300a014028091220241780915e12c5280905e014111e500a0140480500a01401805012010728050120bc0482d0103885c06b0100ac028224203940186d0960b07006d0b2160638090120340480900a0240480712201c5781714a01c1780705e024111b900a0140480500e024028050020140482f0120b4040df01810404029012088f280500a014048050060106e801002024578090c2020710ae0c202461805044794048081c6004008070120240180101201c1e805012024048030103687080500600c048090120240c808154aac0480901201c02805002004038af00e184060a900c37c038c3012088dc = true := by decide +kernel
theorem c184 : R 184 5 0x10060140180300a0140280500a0140280905e0244880915e12c5280905e014111fb00a0040180500200c02805012014018010020241780905a020670c20e60200480504489c0180100600401803006008728031260140288300a0e4020cd0081c42a8550061510880300a0140280d00a00c0180500a0244880915e0241781714a02417805044794028010060040180700a024028030020040482f0120b4040cb0182fc0400700a08908 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 8 0x80101600400801002004018010020040080101600c0080100202c0081300200c078030020040580301e0080380301e0bc078c901c03c078ed1b626c118227be00c0180f01c03c0180301602c018030060540180503200c0280f01e00c0580300600c0180300a00c0280f0320cc0180b00600c0180301e0140180501e03c0180301e0140c80500a03c0c83b0060280280500a1640180b01003401812b860040980100200400801006004008010020040081300200c008010020a40080102600c0a80501a0140180f00a054178151920547683513605005823044f240180301e0380580301e00c0180300600c0580b00a00c0280f01e00c0180300600c018050060140781906600c0580300600c018050060140780301600c0181b00a0640280501e0641d8030160340280501e04c0400900604ac080301e00c0180300600c0280500600c0180300a00c0280f00600c0181d00a064028050060340280501e00c0c82f0323240c8ed1b626c1882302a159d98070060000380d01a00c0680f00200c0080700e01c0180100e02c0380101a4d4068870c2324068ed01a26c068230180098100700601c008090120240180100211c9a8c800a38c4d824000634038060040040380d00e0340380d02601c0580d00e0340380d00e0340380d02601c0580d00e03403811022044098110160440380d01a07c0681303e2b40680b01a07c0681f01a0740e80d01a07c0d80d03e07a94 = true := by decide +kernel
theorem c8 : R 8 8 0x8050020040280300a00c0080100a00c028030020040283f00600c0280903200c0080100a0fc08805006014048190060040880500204c0180503600c018090220140280f00a0142147900e0181102100e0340380d00e034098070160340380d00e0340380d00e034098070160340380d00e03408811026044058110220340681f03e3040681301a02c0f82701a07c0680d03e07c0681b03e034068290514fc0380603c0740380d00e0340380d00e034078070160340380d00e0340380d00e03407807016034038110220340880d01e0440580d01a07c0680d03e0340781f0760340d80d03a0a40680d0360a40681f03d44c008290020040080101600405801026004058030020000d8010020040080b00202c1482700204c3101500202c01801052004008010160040580102600405803002004058010520a45d8010260a45680105200c0d80100606c0689b01804c00828c0a0040001b0020040080100202c0080102600400801002004008290020040080100200400801006004008010420040080b0020000c80100204c008010420080b8010020045d80100204c0080300626808800a260040081302405400813002004008010160040580302a004008010020040080100204c0080b02609c018010020040080100204c0080b006004008010520040980101600c0a80100202c0580301a00c078010514a400801026004008010020040080102600405803002004008010020040080102600405803002004008010160040580302a0040080107e0040980101600c0a80100202c0580302200c0780909d2ec038060240440380d00e0340380d00e034078070160340380d00e0340380d00e034078070160340380d0220440880d01e0440580d01a07c0681f01a0340781f0760341480d0520340f80d03e07a68 = true := by decide +kernel
theorem c16 : R 16 8 0x100e00c0003d01a01c0180d01e0040180100e01c030370060040380b00201c0380701a20c068870c20e40682301808c068230180c9a203d00601c008090100ec0180006a004238830700e4120210480c0d18090100d81a80900e0240380900e0240380900e0240380900e0240b80902e05c0b81700e0c40383100e03c038311ce2240f8831ce4e40f8c103e3040f02e7be01c0303206201c0680701a01c0681300e02c0680701a01c0680701a01c0681300e02c0680701a01c0881102204c0880b01a0440680d03e0340981f15a0340580d01a07c0f02f01a0740e80d03a0340f4fd01a00400803006014018090080b4008160520040180301a06c0281604a00c0480501a0740080100600c028030120140080101a0a40180d01a30c0280d03a0340480d07a01406801052034068db01a0301180d0020a40480d03a0340600301a0300f80901a0732e02d00200c0280501a0040480700201c0102b00a01c0485900230402809002340108010080000e8044fe004000290020040080100200c0280100200414801002004008010020040080100200400801052004008011760040081300200c0080101600400027002004098010020a402801006034068009760140202500a0040080305200c0180500a0d401801002014018050360140180100201401805006004008050520340280300a0240c8030020340280102600c0082900600c0480d00a0140780500a07273 = true := by decide +kernel
theorem c24 : R 24 8 0x40180209e00c0080100600c008010020040180100600c0a80700a0040380300601c0286d00a0bc0282d00a0940200901809c0282468a0240404d012004008030060140180900600c018050060240383100a00c018050060240280d0060140404300a01c0c80501201c1e805012034068050120040480903a024018130120202580900a03a7380301e00c0180300600c0280500600c0180300a00c0280f00600c0181d00a0140e8050060240680501e00c0280b016064178190720641102402a0c4118150acfd40181500600c018050060140180209200c018030081140180503a00c0180300a00c0280300e00c0a80501e03c030370060741781d0ae1841681d18630c5d81d04502c0180209200c0180500a00c018030060540180300600c0180f00a0240280300600c0103500a11c0282f00a0b40204700a304608bb00a091b88050081140280300600c0280300a0540280300e0140180502a0140180700a00c0486d0120bc0482d012304068bb01010c0482465e01c008000820040680b002034068010020040180702a01c0380700e01c0280d0960344386105a0347680d1b60346d80d044c602080100e0240080301200c2384b0580fc718d11a2090b0 = true := by decide +kernel
theorem c32 : R 32 8 0x1006008338030060040180b00200c0180100602c0180300600c0d80100200c0080100200c0580300a03c0080300600c0a80100602c0180302a0103280300a03c008030b2004008030141740180501e004000570080c2aa80100202c0506300202c008010020040080301e00c05801002004008010160040580b04e00400803006004008010160040580100200c008010160040580b04e0040005b00603c018010260003080301602c0180ca7e01c0305e0ba01c0680701816c0382101a01c0681f00e0540680701a01c0682900e0840680701a0740381502201c0883f0220fc0681102213c0884301a07c0682903e1d40681f03e0940681b01a07c1487501a07c0681d01a07c0f02eb8601c030580ae01c0680701a02c0380b01a01c0680701a01c0680701a02c0380b01a01c0680701a01c0880b00e02c068110220440680b01a0a40f87501a0340f80d03e0340681d0360340e80d03d3440280100200c008050020040180100a024008030081540180901e00c028010060102480301203c018040800f40180905e024168080a60241102c034ecc018020aa004008030020040080100200c0180f00200c0180300600c018040760142380505e0100680505a0141202a0320141232f0120202980100201c0180301203c0280703200c0480300200c018050060240383100a0240180300a00c0480301200c0280808e0140381900a0240383d00a0201f03900a1640280901207404803026024040510120140756b0120040080300202400801006004068090020140404500601c0a805012034068050020140204f0060240780500e0bc0382d00e08c0b02900c131ce = true := by decide +kernel
theorem c40 : R 40 8 0x20340680c0f63340080100200c008630060340780101a004068030060340b07900e00c0180d02200c0680f0060340607701a0340680d00a03c068030160240680d01a0340644d0020040580a0ea00405801002004008130260040980101600c078010020040080100204c0988100202c008010060040080100204c0080b0020040180100204c0080b0020041480301e0040181b00202c0180ca52004008130241cc008130020040080100200c078150060540280b002004008010020040180f02a0cc0080b006014008010020040180f00202c018010020003880301e0541d80101600c0a80500606c0080b0060329f80301e00c0580300600c018050060140780301600c0780f07200c0580300600c0180f00a00c0780501e00c0580f04e00c0580301600c0580301e0140c80301e00c0106f00a0640180501e00c058040d601407803016014078030256b4018020de00c1680301600c018030060140180508600c1080301600c0580300600c018050060140d80304200c2180301600c05803086014278030860403680300a10c0182900a0403480503600c1f80508600c1f53e0d60e4008030060440380100200c0180d00e0040080302203c0181101e0040881102200c0880f006044080690220340681100a03c088030160240880d0220440840b00200405801002004008010160040580100200c00801002004008010160040580100200c008010020040981300204c0080b00603c00801026004058010020fc0180f0020140e80101600c084bb00606c0180300600c058030160140180501e00c058020ce00c0180300602c1a06300602c028030360140780301606c1380300600c058030160140180501e00c0580301600c0581b04e0140605f00a03c0e83b00602c068290181640681d0180cb02 = true := by decide +kernel
theorem c48 : R 48 8 0x4048081342640480701201c0480701201c0480701201c0480701201c0b81702e05c0b80700e0c41808500e01c108310a41f47a81f1481b41681f23e07c1281e12d02c0a81412824c0a81b02a07c0a81d02a06c0a81b02a0740a81d02a06c2184f0860742181d03c20c0d82704e0744281e5da01c008001220040080701601c038010020040380b00201c0308900e0140380d1560303d06b0720344f80c0460344d80c064c604880100e004048010002384680010e334558381162781089a06068c0480811021c0480701201c0480701201c0480701201c0480701205c0481702e05c0b8070420c42980700e0c41808500c1dc6681f2f41a41c81e10607c6081e05d02c0783301e03c0781501e0640781906622c0780f02a03c0c80f0320cc078150682040c87f01e064078360f6064070750320503932f01e03c0780f02a03c0c80f01e09c1980f01e0540781901e064078150681fc0c87f01e064078360f20641a819060b5c0181b00606c0d0810063d40180b00602c0180b00602c0181b00a18c0181b00600c0180300600c0280300a06c1b07f0060840180300600c0280300a06c0183f0181f40180503600c148050181dc0281b0060a40281b0041c2c0 = true := by decide +kernel
theorem c56 : R 56 8 0x100e018590b100e0340780701e0340380d00e0340380d00e0340780701e0340380d00e0340381101e01c0780d0220440880d00e0341e81d01a0740681f01e09c0683d01a07c0680d03e0340f80c9a201c030ae15a01c0680701a0540380f01a01c0680701a01c0680701a0540380f01a01c068070220440881502203c0681101a01c0683d07a0341e80d03e0340681f01a07c0c83b01a0540681f01a07a7380101600400801002004018010020040080100603c0080100202c0080015600c010a70020005080301e0040109101e2ac0783901c28c0789e036268338227be004000ab0020040080100200400801002004098030020040180100423c018f5006294010a90060b40189f0000603282460600c010a70020040180100200c0080b00200c0080b0020040080300427c0208d00a444028fd008294029bf00a2780b91f0061619780300603c070a300600c0580b00600c0180301e0140180f00a03c0780301600c0180300600c0280300a03c0c83300602c0180300600c028190060140780f0060084e80503200c0280f0320ec0180b00822c0281b00602c0481d00604ae18010420040080100200401801000284008010020040082100600410801002004008030020184d8010060184481b14a0684006f05a0684a82917417c113c900200050801002004008010020040082100200c0080100204c008010042784c0870063d4018a50060b40109d00424c008ba0ba091a2 = true := by decide +kernel
theorem c64 : R 64 8 0x100600c0780e18a00c0780300600c0180301602c0280300a03c0780300600c018030060140180501e0641980301600c018030060140180501e00c0580300606c028041860140781907600c0580901a0140781301207401812b0201400803006014018050060140283900200c0280f0060140280300a03c0280300a06c008010060140780300a03c0080500a0240c80300a03c0180300a03860805012064018050060085f80500a03c018030160205e8050060140280f00a014076041820b4008030060240281100e004008030060240280d00e0440080302210c01811086004088090221cc0281109e04401811086044088b500a0440681100610c0881100a10c0880307e024088101760340881101213c0880909d6585f82d00200c0181100e004008030060340380100200c0880f0060040580102204408803006044218110220340680900a0440280f01a00c05809022034088110210285e83900200c0181100e0040080300603403801002044088030220540181101e004088110060440a8030220405d80d01a024048090220440881100a03c08803026034084370060040080300600c0080100200c018030020040080307e0140280500600c028150020040080307e014018110060140a80100a0142780300202c008110060140d80100604c048108f20140e80500a03c0280f0120140481900a03c048050082e40280501e0dc4f80501e0240281d0120640280f03a0ec0480500a03c0280f0120140481900a03c0480501a06c060b30120640281b01e09c0683d0182bc068050360240e8190760240c60500a0105c80500a00c0280f0060140280300a03c0280500a0140e80300601401803006014078050120640180300a03c028050320205b8050120640180416a0240180502a0085880500600c0580815a00c0280501e012aa = true := by decide +kernel
theorem c72 : R 72 8 0x100e018700df00e0340380d01601c0580d00e0340380d00e0340380d01601c0580d00e0340380d00e04405811016034088110220340581f04e0340580d01a07c0f0dd01a07c0680d03a07a5280506e0140280500a03c0280f0120140481900a03c048370e60140280501e0140780900a0240c80501e0241b80500a03c0280f06e0cc048161b60240c8310fe0140780900a05c1a8161a60241b819066014078170620586780900831c048190120dc0c0c4c8e0140280100a04c0180300a00c0480300600c0280f00a0240c80301200c0080500204c0180501e014008130022240280102600c028890060040180300a0386c805012064018032220140280f0060206680300a0140280ead60140280500a0140780501e02402809032014078050360dc0280500a03c0280f0120140481900a03c0480500a03c0280f06e0cc048161ae0240c8310fe0140780900a05c1a8161a20240c80506e05c188161960240b8090320241b5ad01a034060da1b20040080100605c368030020a40080d0120043180501a07401803012014068161ae01c018030120140681101a00c0681b01a0306a80501a03406803036034068050360340181f012034060c901a0340680903a034040c2bb20340680c1a64440080100200c0b80f0060040580101a004068030060340b0d100e00c0180d02200c0180d0360340680d01a0240280d00a03c068030160240680d01a0340644d01a034060ce19a0040080102e004018010c600c0680f0020340180301a0586580700600c0681101a00c06815006034060c901a034048090120340680d01a0140780d00604c0680c8f200c010c7006004008030520140280500600c028150020040080500a0dc018030020040080500600c0080100200c148050060340180502a0040280105200c0080b002034018050360040181301203273 = true := by decide +kernel
theorem c80 : R 80 8 0x2004000ff0020040180300200400821002004008010020840380100200c008070061b4018a50060b4010f30001c4008bb01a091978090103f07d80900e0240380900e0240380900e0240380900e0240b81700e05c0b81700e0c40383100e0541080700e064188521aa1b40f84b16a0b40f0f903e0940f82486e01c030f61ea01c060f300e0540680701a07c0381901a01c0680701a06c0381501a01c0683d00e0640680702210c0884301a0440887302213c0681101a07c0d88501a07c0681d01a07c0f09701a0f40681f03c38c0681b0520340f83d1160340f60500e004000f10020340580100e01c008010020040382100e01c0280300a01c068fd0183485f82d0182cc0601301a36c068226303c400807012004008950024447e82c1dc2c0088d1048584038010003b40680100201c058070020040380100e04c0080700c39c0280500a01c068830183385e8390182bc060e101a08c060026883b400807002024048010003ac000e419a20c1c0e815837c12000346024040e61ca0240380900e0240380900e0240380900e0240380902e0240b81702e05c0383100e0c40381506214c0380702a0506488903e2085d83903c38c0f0dd03e39a1b = true := by decide +kernel
theorem c88 : R 88 8 0x200c008010060040080100602c0180501e0040180100602c011130060040110f0020040180a20a00c0280f002000788041da01441805072010858041700b46d3f42260240080100a00400805002014000eb1121288882c16c0a8c680100043c008010020040080100202c0080100202c00801002014008010020008189500622401883006164018390042d40110d0b2341ad80500842c008010060140780300a0140180501e0140180100600c0280300a0241b80300600c0280f00a0240c80300a00c0180300a0388080501206401805012074018021de014040a500600c058081d20340180500a06c0280501d6b40080b0020040080100200c018010020040580100200401801002004058010003fc0180f0060040010900602c0580301a03c5580f07203c4f8120e40a44d83504502c008002120040080100200c00801002004008010020041080100600c008070061b4018a50060b40189f00441c0002701a0918c8070020040280220a004060ff00201c0280300e0540080100a00c0380100e084038061fa00c0380104201c0280700c39c0684b0183686082d0183dc068c27bc4140080300e00402809002024021030003ec000e41b212c161001ea300e7 = true := by decide +kernel
theorem c96 : R 96 8 0x402805032060918050320140280501e03c048050120640c80900a0140280500a024028090320f43f80501e0240280500a024028090320140780900a01c068090320840480501e01c1e80502a01c028150120640c83b012062c08070060089080301a03c0180d00e00c0180900e00c0580500a01c0380d1720308c8611620308e80c1660347680d044bb09080300e00c028090120008b8b91604788d0b11c6090b080700c4708d80701a01c0680701a0640380f01a01c0680701a01c0680701a0640380f01a01c0881101a0440681902203c0680701a0f40d80d01a0740d80d01a07c0681f03e0340681f01a07c1e88b01a062898190fe0640e81907a0641e81907a1fcbe81d0320f40c83d0320f43f8191b84641e8190660f43f8191ba0748783d0384541e83c65e0140c80500a064028130322b402805012014048050120f40280f00a0140c80900a0240280907a0140780503a0140980905202444809042014078130a60140781300c45c0480501e0240c80500e0140a80900a05404808ad60340680c23045c0080502e0640280102605c0080101a0040080500a0340b82500e0140280d02201c0680501e0340481901a014078090120340680d01a0340680d0190840180302a0508a80302a00c0180303a0140c81d00a0740480f00a00c0180300600c0281903a1fc0180f00a0240280300600c0281900603c0280300a00c0283d00603c0380d00a00c0980503200c0a80700608294 = true := by decide +kernel
theorem c104 : R 104 8 0x801002004008010020240980100200400131002004008130120040980100204c0480100204c0080900a00c04815122054168210c20b41682105a184113c9002000988010020040080100200409801002004008130020040080900a00c9d8031220045a80105a0041680105a024123030020040080100202c008010020040080100204c0080100a004008010062440182d0022c40082d0020b40082d0c20897680301e00c0180300a00c0280300600c078050060140180302a00c0280425e0140180b01048402803016024018130322e40c8b10304a85c89f0463b4078227be0140212f00600c0280300600c0180300a0240180301601402805006014048890122bc0412d0122c05b89f01209402824606014028190304ac0280502604c0281d00a024028190120140481902a0140980500a014048050120140481907a1fc0280f00a0140c80900a024028090320540311f012014078082520140780700a0540383d00a054048190320ec04818b8600c0a80300600c0280300a00c01803006054018050060140180701a0140181300a0209380500604c038030420745c81d1620dc4f81c24608c76815044f240280424e0140180300a0140180300600c0280300e024018030160140180501242c048af0122c40412501a27c0482500a0918c = true := by decide +kernel
theorem c112 : R 112 8 0x5040180100200c0080100a0b44882d1620b41682d0485809f82d0020140181100e00400805006034038010020440880102201400813006044078110220140881900a03406809006014018110220440880d0220340280f0220140743700a0640280f00a014028050120140481900a03c0481907a0140780502a0140e8050320240d8050320240c8190760140c80500a0640480827a0240c80501e024028062760240c80501e0240c805012064028150120140a8090320240c8182717bc048090104f40480908e00c0082100200403801002024048010420140481d00600c0480501201c3480501200c038090060240480502a0140484f0120240280900a02404805012014048090120240480903a02404136aa84ec1680100a0040080d0d2014018030220240280300a00c0613434600c0180f01c4e40180301602c018030060540180500603c0280f01e00c0580300600c0180300a00c0280f0320cc0180b00600c0180301e0140180501e03c0180301e0140213700a03c0c83b00602c0413500a1640180b01207401812b860040080100200400805016004008010160040080b00200098803002004008050060040013300a00c0780300603c4881316204c1c8130720b464815044f24008002660040080100200400801002004008130020040080100a004008050064ec018910022c40082d0020b40082d00a0918c = true := by decide +kernel
theorem c120 : R 120 8 0x80300600c018070060140a80300600c0180300a00c0280300600c0280300a00c0380302a0140a80703a0940e82f05e2440e8af0962940e82e70e00c0380300a01c0380530a244258b90963f425824296004008070020040080100200c0381500e01c0180301a0940684b05e57c068b901a12c068fd01a1293f80300600c018050060140780300600c0780302a00c0280428a00c0580b00600c0780500850c0280301050402803016014018191220641c8191620e41c82d19203c1142100a010a280300201400801002014008130060040180100a0140280300a02423809122024168091620b41680905a0141230300a0040280300a010a18010120140280300a054028010120140080500a0140180500a00c028050120bc0413d0121806006f012181a280500850c0480501200c0080100a04c0280100a004098090020040280300201402805006024238091220241680916a0b41680905a0141237028200c038030020140180105c4ec3013e17e1809a = true := by decide +kernel
theorem c128 : R 128 8 0x80d01a030a5149002004008170020040680500204c0180d01e0140180d02c51c038050060340880d01a0140681900a034068090060140180d01a0340680d01a0340280f01a0140747900204c0080100200400801026084018050020040080100603c008030020040081d0060040180503a00c0e8010120340a85702a0e40a11418c1d40a823062159fa80901201c0480701201c0480701205c0483100e0240380900e0c40b80701201c0b80700e01c0383108e3e40f90b0da3d40f8470620941882e70e0140280501205c1881702e0240280900a0240481708e3e4089050221b4089110221b40b82502e1293f8030060140480300600c0180500a0640180500a00c0280500a0140280923a024178091220245784b14a02417805048bb4028030060140280900600c018050060140281d01a0140180d00a00c028092360244880915e0241781714a02417805048c0c028050120140480300a0140280500a0140c80900e024028090060140a80500a0248e8091220241780915e12c5280905e0141232f0120140280500e0140480501a0240280903a024048050120140281b00e46c0389100e2bc0b8a500e0bc0382f01209176 = true := by decide +kernel
theorem c136 : R 136 8 0x100a0740280500a0240280900a0240e83100a014048050120140481d00a0340281d0120140481d01a0240e8050120240e8310ac4f4168302a0368408310ae0741140b00a014008050260240180500a0240180100a00409809002004028030020140280500a0248e80908e0242380829c3647a80908e0141235b0120040481300e014048010120340080101204c0280900200c008050060040391b00e4ec0390b02e1b40386d00e1b4048246320140280500a0240280900a0140a81d00a014048050120140480501a0140e80900a0240e80d0120340480903a0c42386905a0c4120d60fe0c41281d05cf240483d0120f41e15101053c0482100e42c0482900e0a40483d00e0a4048210120240380900e0240380900e0f46e8250120640380900e0240380900e0f40484f00e0f4068070185340383d01207c0381502a01c1e80707a01c1e80707970c068030060340b8030060340180501a0740680d01a0140780300a0140680d02e1b09d82d02c4640b14b02c34c0b88701a0898c80100200c0080100a00cc282d08c458a491108e090a580300601c0680300600c0280d03a034068050060140280d02e1b43482d02e0940b14702c3440b82501a12955 = true := by decide +kernel
theorem c144 : R 144 8 0x4048082b856c0480701201c0480701201c0480701201c0480701205c0b81702e01c0b80706201c0580706201c1814d21607c578b516a07c1281e12e07c123de2b200c0b80f00605c0680701a00c0180d0060140681d01a0340280300a0140b86d05e2440b8b902e12c0b8fd02e12c0682263200401158280558901541e0100631570060340280700a004478470960b08f1521dc0fc1216100e00c0015501a01c0180100e02c0180100e01c0180701e00c028010060040380701a12c0614a27e0b40611d01804c068db01a089a215500201c0480900600c011490960b0a911a02234412161006004048030060040080500204c018010060040280500a014028050124740484701211c048891123d40484700a0917680300202401803002014028010020140980d00a00c008030020140180501246c0493b01242c0486d02e1b40486d00a09181 = true := by decide +kernel
theorem c152 : R 152 8 0x2010b780500a0140416900a0240281d00a0540e80500a0240280900a0240281d01a0140e80900a0240e80d0120140480906215c178910622bc258a50620bc0e82281600c0180300601401803006010b7804286010b68042c8410508040906e4028042da0040080900a0140180100a0240e80300a0140280300a01404819006010b580300a014048470120bc0482d0105888009d01011c0282473a0140280700a014018082d2020988082c20307f8082ce0202218d00a010b3805002004008050060140481d0060140180700a0240c80300a0140080500a0243680905e024168082be030388080860241235b00a0640280900a0240280900a010b28050105840280900a06404805012014048050120140481900e0240315d01204c0983d15e0f0a88610c03d84a83d1860741140b00a010b280500a0240280500a0140281900a014048090120140480300a03c0215b0020040414f0122bc048b50105887a093012304028246e2024041610120140280501201404819012014048070120140480500a0540080100e42c038af00e2d4060f300c57c038c101209197 = true := by decide +kernel
theorem c160 : R 160 8 0x80100600c0080300200c0180300600c021790085dc021450084b8890ab008150fd8050085dc0080300200c0080500200c0080500a00c0480f00601401803002004048470120bc0482d0104b0880a90100340282465e00c0780300600c0180300a00c0280f03200c0180300603c0280300a03c0780300603c028042da0140c80301055c02175006024018130320bc0c8390304a8850a20a403c078228c600c0117500200c008030020040180300200c0116b0060040180b11e00c02805112014418050720109480414a1642c8030b0c640180300600c01815006014018050060540180306a00c0181500a020b480500601c0b805006014041730060840a8050060744881d17213c5581d05e0bc1781504502c018010060040180300e00c008030085cc0213300849c021710184240204e3ca0140217100a0040080300200c00801006004038050060240780300a00c018010020243680905e0241680824a030838080120141234500603c0180300600c018050060140781900600c0180300a00c0280f00600c0181b00a010b380503200c0480d00a03c0980900604c0c82f0320e40c12306c1c82600b02a08a26 = true := by decide +kernel
theorem c168 : R 168 1 0x40180300600c078050060140180f00600c0780302a00c028042f200c0580f00600c078050085bc028030105640280300a00c0c8910320bc0c8b91062ac1782f01e08a10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (appendSafe (cs c112) (cs c120)))) (appendSafe (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))) (appendSafe (cs c152) (appendSafe (cs c160) (cs c168))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 8 0x80d0180981280d02e0340b02301a0a40b82b01a06c0b02101a06c0b82b01a0740b80d02e0340b86301a0a40b83501a06c0b83701a06c0b83101a0740b80d0a21c42887102e0ac288410a007c068410a22742885b02e18c0b86305619c0b83502e0ac158c102e0dc1585d02e0ac0b83105632c0b83702e0ac3186702e0ac158d102e0ac1501d02e0ac3186702e0c41585d02e0ac1500102e0ac1501b02e0c41585d41e0a41401802e0a4318290c619c148270c4054148270560a4318290c60a43184505209c3188105209c1a8290c60a4318670e212438013052124208710c6114318670ce2ec318810ce49c3186706a194318350ca0ac4d82a02218c335ad01609c0580b01604c0580f0160280780b01602c0900b0160380380b01602c0980b01e02c0980b04e03c1d81a00a06c1982f06615c308c90663b46d89b046089fa80100202c0500f00202c058010020040980100603c008010160040080b00202c058270020040080100600400801002004058030020040580101602c298010260041080301e00c0a80100202c0180f00400c0180f08e03c1780f1920380680f1c63444d82504997400801026048058010260040080100202c0580300200400801002004008010260040581304e00c0080100200400801026004058030020040082900204c0080b02609c0181500a0340280301e0140d8152b605417815192054718351360500482504986c0180301e0380380301e00c0180300600c1480501604c0180300600c0180300a0140280f00602c0782700600c0180300a00c0280f00602c0180303a0140c80500a03c0180b01a0140280f0060a40c95b0320bc0c8c903238c6889b0620940a856c0a00c0180f00600c0180300600c0280500a03c0180b00600c0180300600c0280500a03c0180b00600c0180309e0140581300600c278050320140280f00602c0880500a03c0182903211c0c82f0323240c8e31a226c4e82502a1a2cb80700c0100180701a01c0680701a01c0680f00e02c0680701a01c0680701a01c0680f00e02c068070220440880702203c0880b01a0340f80d03e0340f80d01e0340581f04e0340f82910e6ec159350d2324158e305626c15825054002e1 = true := by decide +kernel
theorem c8 : R 8 8 0x100a0740280500a024028090260140580901e0140580408e01402805010104028090260140581d04e024078300760140580500a024028090260140580901e0140580900a0740481300a06c0e03901203c1e83b00a06c0481d0180cc0602f00a06c1882f06215c3082d06208813018dc20140204700a014048010020140580301203c0080500a0140281d0020040180100a00400803002014028050320240380101204c0180408a00c0480f0060140a80500200c02037006024078030080c01680301211c0482f0120b40404301209012016c36024040410120140280100200c0080900a0240e80100200c0080900a0040080300203404805012074008050100d40180702a0140480d01a014008090260140203f0060240780500a06c0386d00e0bc0382d00e0940b02300c0f2cb80300603c0703b00603c0180300600c0182900a0840280b00600c0180300600c0280500a03c0180b01e09c0180300600c0280300a03c0180b00600c0e80500a0740280f00602c0480d00a03c0182900a02c058190ae064178190720641202002a0c4128150ad9740180301e00c0180300600c0180500a0140780301600c0180300600c0180500a0140780301600c0180300613c0282100a02c0180309e0140284f00a03c0180b0120440280f0060a40280b0160642381905e064348190480780989d04a054345ef02a0501c03702a06c0a03502a0740a81b02a06c0a81d02a0740a84302a13c2184f02a07c0d88503a0ec1d81e05606c2b8470ba0bc3482d0ba304608bb0ba091fa80700c0c81880701a01c0680b00e02c0680701a01c0680701a01c0680b00e02c0680701a01c0680702202c0380b0220440880701a02c0681b03e2140680d03e0340f80d01a07c0f80d03e0340e8870da0ac2586905a0ac7182b1a20ac6882b0498140380605c0b40380d00e0340380d00e034078070160340380d00e0340380d00e03407807016034038110220340881101e0440580d01a07c0680d03e0781580d01e0340581f04e0341480d03e0340f81f10e224158830d20e415825054074158250540a318 = true := by decide +kernel
theorem c16 : R 16 8 0x81d0382084081d06e27c0e83b0560741885d03a0ec1881d06e0741b83303a0ec1881d0621fc0e83b0620742d86b0b61ac1585b13a3cc2d86b13a074158650541fc1887f06e1941989905632c1507d0560dc328310ba1fc758310fd6b40582701602c0581301603c0580a0f602c0580b02602c1380f01609c0580b02602c0780b0260a03980f07602c0d06b0662ac190640b20e41989e032268288227ea0040080b0141ec0080b0160040080100202c018010160040580100202c0080b01609c00801002004018010020040080100603c008010160040580b0a6004098000f200c078020ee0040007100603c008020d203c6680f15603c1c80e0ea03c4f01713413c1265d042080390710420a41082904207c108290420a41082904206c1083f0420a41f84307e07837829036078330611ea1945205705a1903686717412c123b300e0183506900e0340380d01601c0580d00e0340380d00e0340380d01601c0580d00e0340380d00e04405811016034088110220340581f04e0340580d01a07c0f06701a07c0680d03a0782f8cd0565e82a83905627c1501d05626c15028bb203c1980f0660c83280f19a03c2980f0a603c298151a603c198190ea03c1980f01e03c0781501e064078190662283180f04e03c0781501e0640781906603c248150681840c87f01e0641980f08a0d82f8190660382e8190660502d5ad01e0382c80f07203c2980f01e0540781901e0643580f04e03c2980f0a603c0781501e0640781906603c1380f0a603c2481509203c358191e603c3581508015c0c8f301e0641980f0921682a8190d6038298190d60546356b0360682804f0360d40d83409a06c1382b0360dc3281b04e0d40d8350360d42281b04e0dc0d83706606c13835082104248410920ac2085b0d61042483508a0d4228651320dc1504b06e0cc2e8eb06a114158670541241585d0540a2d6 = true := by decide +kernel
theorem c24 : R 24 8 0x100606c0180300600c058030160140180501e00c0580217e00c0180300602c1a0b700602c028030360140780301606c1380300600c058030160140180501e00c0580301600c0581b04e014060b300a03c0e83b00602c068290182a40681d0182941b88306c2704683906c208138dadc200c010bf00600c008030160040180300200c0580300600c0181b002004018010020040180b0060140780100600c0181500200c05803006054020bd006014078010042ec008010060285880300a03c0080014e01051804136014418050720105c8041000946865d0020040580a16e004058010020040080100603c0180b0020040080100202c0080b01609c0080100600c0080100202c0080b0020040180100202c0080b01609c0080015e00c0780300204c000b500602c0580301a03c4480f15603c1c80f13e0482d0231360d41267300e018590b100e0340380c15e01c1080d00e0340f80702a0340380d00e034148070420340380d03a01c0a81100e0441f81107e0340881109e0442180d03e0341481f0ea0340f81e15a0340d80d03e0a43a80d03e0340e80d03e078500970da0ac2508b05a0a85582b181a7c0380615029c0380d00e034058070160340380d00e0340380d00e034058070160340380d00e0340381101601c0580d0220440880d0160341481f0ea0340681f01a07c0680d03a06c0681d01a0784a9110563f04482d0541fc1501105634415824c0a01c030a414601c0680701a01c0681300e02c0680701a01c0680701a01c0681300e02c0680701a01c0881102204c0880b01a0440680d03e0340981f15a0340580d01a07c0f0a101a0740e80d03a0340f0931120ac410870720a83e82a13e0ac1282a0018c40283700a0dc1b09d00826c0281300a04c0281300a03c2788900a03c098810120fc02837012064108fb00a03c1b83300a0140280500a03c0280f0120140481900a03c048370e42640281b00a0140280f00a03c048050120640280f0120dc0284100a03c0280f06e0cc0481612e0240c8310fe0140780906e0141a81706a0584a80906e0641980506a03c328170620584980906e0104880906e0641980906e06047a0f00a010468050720140980500a0140780501e02402809032014078090b60140d8050260140980500a0140780501e024028090320140780906e0140d8050260143880501e16c3580501e16c358090e20142d8090322747980501e16c3580501e0140785b0d60242808b0120644e8f300a03c0483700a104288410a02240485b0321ac0284101e1242889d0a021c0485b0082140485b0321ac0485b0321ace6 = true := by decide +kernel
theorem c32 : R 32 8 0x4098121be04c090dd0260840987302604c09821026084098150260fc098fb0e604c108fb07e1cc278150e60b47c8c512233c5a82d05a33c16869048ecc008001b6004008010160040580100200400811002004008010160040580100200400803002004058010260fc7d8010020fc0080107e00c008110320040580102604c08811006044168f908257c388b10e20b43882d0e20b434824b5a00c0181500600c018030060540180b00a0240280300600c0180300602c0180b00a0240280300600c3980502600c058050121cc0280300a13c0180b00e0440280302601c0a82103a3e40e9bd03a2d41c83903a1a43c86902a1a2cb80f07603c0a80f03203c0c80f01c364078141a603c0c80f0760640781501e0640781901e0f06681901e09c1e81515a1fc5c87e18e1845808313e08c76833044fd40180301e0386c80301e03c018150060140180f00a00c0180f00600c0780301e03c1d8030060140180500600c0180f00a00c028030060540181500a064020d700a0640180b01e14c040cb00a00c0580900604c0c0c50322e40c8b10303504089f04a38c07824cba00c0181502834c0181500600c0780f00a00c0280300600c018030060540180f02a0ec0280300a00c018030060540180f00a00c0280300e034028030260140c8081a20140c80302603c138070060840e90503a2e40e8b106e27c0e0cf04a38c0a824c3601c030cc19601c0680f00e03c0680701a01c0680701a01c0680f00e03c0680701a01c0680702203c0380f0220440681101a01c0683d01a07c0782701a0740e80d01a07c0680d03c30c8282b1722d45882a1920a83f82b1c60ac125ad0321fc0c87f0fc31c0c0c50322b40e9050322041e97f0321fc1e95d0322b40c81903a0641e81907a0641e87f2fa0940c83b03a0641e81907a0641e87f0321ac6e0c307a0641983d0fe064328dd03a43c1e87f0383041e87f07a1fad6 = true := by decide +kernel
theorem c40 : R 40 8 0x200c0780301600c018030060140180501e00c0580301e0387c80301600c0180302a00c0280301e0140780301603c1380301600c0980302a00c0780504200c0780300603c028041ea014078030160207880501e00c0580501e00c0981905e060758190c02302c8610c1a240180301e0387c80300600c0a80300a00c0780503200c0580301600c0580f0a600c018030060140180501e00c0180b00603c058530060540180b00a084020f700602c0580300603c028041e6014018081de0140180b00a00c0c8470322440c8390322c41c83905a32407824d6a014020f50083cc0281300a014048050120140484f00a0540281300a04c02805012014048050120740281500a13c028130121cc0284f0120840284f0220142780909e0140d80909e0440484f00a10c0481d0121387484713a0bc4e8b411415c4e868c343c07780100600c088070020040180301a01c008010060440780300204c088110020440180502213c0881101a0340880501e0340180b00a0140881101a040738470a20bc288b50a03b4280890a21a27380100204c008010020040080100204c0080b006014008010020040080100204c0080b006014008010020042780301e0540181500a02c0080109e00c0780101600c0284f00610c0080b0120440a84702a0bc0a86902a2d04205302a0944e868bde0140c805032060758050320642380501e04c568050260140980503a014098090520140c8090320845680501e0641980501e0140780500a0140280900a0240c80501e0240c83d0d20140780501e0140a80503a0140c8090360140c8090320641d80501e0643580500a064048081d20240c80501e0240c80501e0187380903201407809032014078090320140a8090320140a80903206419809032060729cd01602c0580b04202c0c85301602c0580a1c602c1080b0a60640585301602c2981302437c0781304036c0c80f02a0541d8910760e4568b10720e4168c90c2089fa80100202c050e30020040080b0160040080500202c008010020040080b00202c0585300200401801002004058010160040580b0a6004000dd0060040080100a00c008210003840281900603c0180301e604078910262c4098390260e4168c902a0930d = true := by decide +kernel
theorem c48 : R 48 8 0x81302604c09821052084098302160740981304204c1081306204c318131020540982110218c1886302a0c43a92908e3e43a90b0da3d43a8470ae091d98010020040080101600405801002004008162120340080100202c0080b0020040080102e0040080b00204c318810020043180100218c0180102e0640080b00204c0981700200c0b83f30611c7c83f20a0fc3683f2220fc368870496b40180300600c0180300a0640e88b00602c0280900a0740181300600c0180300a0640180b00a00c0281500600c0183100a04c0180b00a024188050060141880301601c0b80500604c038150420749481d1f20748288919a0742b81f0ae0542b5ef00603c0780300600c0a80300a00c0780503200c0580300600c0180f00a00c0280301e00c0780301e03c1d80302a00c0d8050320108380503200c0580f04e00c0180f00a010818050060207e8050060140181923a0644881905e0645c8831560bc1780f04991c0181500600c0180301e03c0280300a0740181300600c018030060540180f00a00c0280300600c1a80302a00c078150660140410100a00c0381700a00c028190104140281900604c0784500a00c0e91b03a2440e8b909e2ac0e82f05e0bc0a824c0a02c0580b0160a40581d01602c0580b01604c0580f01602c0581301603c0581301609c0781a1fe0707d83304a0cc1782f1220cc5c8831560bc1739c2060741b81c2020741881d0620707f84f03a1cc2783109e0c40e90906e584188370625848483106e0c41882f2520bc4892b15e12c5292b05e174123b21fa0340b80d02e03c0680f02e0340b80d02e0307d81701a0440780d01e0440881702205c0681701e05c1b9092c205c0b90902e05c8481702e05c0c81701e05c1b83702e05c0b81709660c1795f26e2e49b84b26e3f49b84b056092d6 = true := by decide +kernel
theorem c56 : R 56 8 0x101e0cc0780f01e0540781901e0641988b01e03c0a80f03203c0c83301e054078330320d88f81901e0c08a81906603c0c81421a22c2b0eb0722286309c0ca15c2b8330450dc0180f00600c0780301603c2980300600c018050060140c80301600c0180300603c0280300a0640180b00602c0180f01614c0181500602c0282100848c0180b01600c0180f00a0108e8050060208980501e00c028030260648e81908e0642381818826c6684708e03c1269f00600c0180300600c0181500602c0a85300a00c0281d00604c0180300600c0181500602c0280300a054018030060d40180b00602c0a85300a0208d80500601c0b80502600c058050260209080301602c0280303a46c0e98103a4142788903a2243695b02a0932e80f01e03c0781501e0640780f04e0cc0780f02a03c0c80f03203c0a80f0660641b11903203c181110320d40c83111611c348391160904c06304a0941982e7be0140e80503a0708f80423a0140980502601409808236014148090420140e80500a0140280900a0240280903a0c08c80502a0140280900a0240280903a0142180d00a0740481d00a06c0481d01a0240e80503e0240e80903a0c4170e905a0c08b0960c20c42b65d01a034061142260040080100605c0780300202c0b8010020340180301a0588880700600c068110060140681d01a0340680d01a0140780d00602c0280501a0340680d02e1287382d02c30c0b10f02c2540b886a5200400813024434008130020040080100206c0180f02a00c0a805016004008010020040080301e0541980101600c028010020040080301e004058030020040081d00603c0080b0060140e80303a0040580901a0542b81505e0541c8141802402e81504a0c42b65d0320640e81907a0641e81907a0640e8191160f43910b07a0641e81903c4241e81907a13c1e81d07a07c238f9196414448cd08e11c458251160b9ce = true := by decide +kernel
theorem c64 : R 64 8 0x80300603c0714100603c0180300600c0180b0160140180501e03c0180300600c0180300a00c0280f0320cc0180b00600c0180300a00c0280f00602c018030360140213700a03c0c83b00602c0480d00a03c0980903a00c0981911206417819072060678360b40f004815049ad40181500600c018050060140180227a00c018030084e4018050060540180300a00c0280300e00c0a80502a01c0e13f0384787a0df0384d0590730380e1e48030044f40180300a00c0180300600c0a80300600c0180301e0140480500600c0180423a010818041e60109d8042642c03880406cd1402804272014018030060140180502a0140180700a00c0281500a01401808236020808081ba0209880c15e0209b808068c0c0c8182684cc0c1310320f40c83d0320740c83d0320f40c83d0321cc2783d09e0f42783d11607c1e81e25e0f4568ac22e42c658af16a2d05506d1963042e8247ea01c008002560040680b002034038010020040180702a01c038030060309680c2283c06d80c19a0309380c152030192ec2560040380900200c048022243f077128194490530302c201c0312624a01c0680701a01c0680701a03c0380b01a01c0680701a01c0680701a03c0380b01a01c0881101a0440680f02202c0680d03e0340681f01a03c0f83b01a06c0681d0520340681b0520340f81e21e1b41584a1da0b4150c9054044158d105609323 = true := by decide +kernel
theorem c72 : R 72 6 0x80e2a203c0780f02851c0781901e0cc0782706603c0781501e0640781901e0cc0a80f0660641b13f03203c1812d03203c0c81511615c178911162e4418ab05e0bc1982286e004058010020040080100600400801002004058030020040080b00204c0080300453c0080101600c0113d0084ac0715101c3e40714b01c3605f07a08c039ef80300453c00801006004008010020040180301e0040180300600c0180300848c02107008534020f70083585e0790081118180300603c0714b00600c0580b00600c018150060140180f00a03c0780301600c0180300600c0280300a03c0c83300602c0180300600c078050060140780f00600c078050084ec0280f0320ec0180b0104a40214900602c0481d00604c0c8470320bc0c8390303505c07408403407824dee0040980100200400801006004008010020040081300200c008010020a40080102600c021390120340180428a050a38141c60506983416e050a0040014f240180228a00c0080100600c008010020040180100600c0a8070060040380300848402105008384020d100850c060b50080f98c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 8 0x1a4198e106419c1992b06622c190651c21ac6286b2561ac4583310a384dc88b36c18c458e1254184458e11162141792905e244da8b91062ac1782f1b2091ef80f01c17c0705d01e14c0780f02a03c0c80f0321ac0782701e14c0785301e03c0a80f03203c0c83301e09c0785301e31c0a8c501e1ac0c8cf01e1ac0a80f0d60642d05b0320cc078491381640c86b01e1240c86b0281582a8472f20bcbc8b406008c34868c8e14c290530a61482885319e14c798530a614c1385315a14c1d85304e14cac8ad18c13c1d8c719c1347986b18812c1c8f9366244d88b10720e4168c90d2091ef83b0741202383a08a0ec6583b0fe0ec1983b21e0ec3f83b0fe0ec6286b1961ac7983b19410c3f83313232c87926082414d78b916a2c01789f04a38c6c8247be06c0d03e07a06c1a81b0680ec0d82705606c1b86503609c1a81b06a06c1a84503609c1b81b06e0cc0d82706a10420849082124158410b61ac2084906a1141a8450ca2641b82a0720dc1985d1d60d42282b0ce0a81b82b0ba0a81a0331123dc410310723d81700f1a1a24138260580ac1384504e19c1385d04e1141384504e2041383304e114248670921ac248810cc0a4198eb08a1901302519a364550230723644f00d134084123df03a0700f01d03a0dc0e01b03a0c42e81d04e0c00c81d04e0dc0e83703a0c40e831102074138310660741383703a2742d8310ba16c2489c02e0742483106e1741888106e1942e0150620cc658eb06e1941885d05404c1501106e1942b8471ca0bc3482d1ca0900700cd1209c1300a01209c2282600e0980282708a09c2282710209c1982708a12463848006124408451320cc758640021942b8471b20bc348c91b238c6889b04a091ef = true := by decide +kernel
theorem c8 : R 8 7 0x80b04e02c0580b02602c0780b0142640580b0160484980b01e02c1380b01604c0580f01604c0582701e0684681c10a0c84d8320fc178298320900f81601e014fd4008010160284c80101602c0080100204c0080300202c0080b0020040580101602c13801002004008030020040080100202c0180100202c0080b01614c008130020840180f00425c0080101600c0108b00820c0707d01c1a40705d01c254070460780a80e008cba0040081302424c008130020040080101602c01801002004008010020040081300202c09827006004008010020040081300202c01801002004148010260040581304e00c020890120340180f0082440a07b02819c0a0510281141a03b0282380d006c360540a08c1160540d8141120540e8150360540d81503a0540e8150860542784303a10c0f81b10a0744281e0ec1bc2e0620b413c2e0860700a42e01476601c0308410601c0680701a02c0380b01a01c0680701a01c0680701a02c0380b01a01c0680701a01c0880b00e02c0881101a0440680b01a06c0f88501a0340f80d01a07c0681b0341d03682a0c01602682a0860a84082a06e0a8095ad01e0cc078330641fc0707d01e14c0785301e14c0a07b01e1140c87501e0cc0780f01e03c0a80f03203c0c8331141e40782701e03c0a80f03203c0c83301e1240a80f0660641b0770320cc078450601d40c83301e19c0c8330281cc4582e0aa0e4450400640942b856d1214c298530a609c228ad102228388330a614c138530ea14c4585304e14c998ad1f41bc1d8530e81b4458d31081ac9392908e3e493905112334238470ae091ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x209c1301c03609c2282603209c2e82708a09c2282710209c1982708a124638490ba124408451320cc320170b8050090111b00380600b1b002003004004001ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R := chunk book p10u2d8 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe noNext ok
theorem c0 : R 0 6 0x4490171240580089202c00000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk book p10u2d7 p10u2d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem c0 : R 0 8 0x4020170ec05c0286e05a014e702c0020100b87602e1d80b = true := by decide +kernel
theorem c8 : R 8 8 0x180b8760080b00300405a0100102c0040580001600224cab87b1241b800 = true := by decide +kernel
theorem c16 : R 16 8 0x100805c020160000000087602e0100b = true := by decide +kernel
theorem c24 : R 24 8 0x43b0170ec0580080402e1e80b = true := by decide +kernel
theorem c32 : R 32 8 0x87a02c0180b8920080b0010080580000b8010ec020210091a80b000 = true := by decide +kernel
theorem c40 : R 40 8 0x21dc0000a0861ec4902d12405805016016248160000020000b = true := by decide +kernel
theorem c48 : R 48 8 0x1124058000010ec05c3b00b00010c4987a05800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 8 0x43d86e05a004008bf17c000378bf002010218bf002010218d71ac0002186e0000b40200100a0102c00100a1e821 = true := by decide +kernel
theorem c8 : R 8 8 0x24028052ec164048040580180b0070080b0028040580140202c0061b81600300a1e821 = true := by decide +kernel
theorem c16 : R 16 8 0x20140200e08601402805008040078081360140202c01a1e81680500802c3d05900a0140280401802c0286e1620100b00901201021 = true := by decide +kernel
theorem c24 : R 24 8 0x88040040400780c9301340000e02d00a014028040b00840202c03c0700d0420320100b04202a1dc9887b00a5dc500121600400b = true := by decide +kernel
theorem c32 : R 32 8 0x560101602b0080b014016052010160220000982180500808c028040482100a0170121d816 = true := by decide +kernel
theorem c40 : R 40 8 0x1a8040580a8198be0840cc0202d17e0101804205c05c0280405810c028050080b81680410a0100b = true := by decide +kernel
theorem c48 : R 48 8 0x20243d80101202c048080582c43780006810c048d70000202c80000c0b40480205410c378000501081a86e0580d00b = true := by decide +kernel
theorem c56 : R 56 8 0x6e1d81686f0080b01b8050f410c0480206410c0201700004016809002024058090100384d86f0000b821 = true := by decide +kernel
theorem c64 : R 64 8 0x760101680402e0100b86f0000882186f000000218000721d82103900a1e82180900008021 = true := by decide +kernel
theorem c72 : R 72 8 0x10000f0168000740b01f8d60580f80b03c02e0140203d00a0103780402c0e80b = true := by decide +kernel
theorem c80 : R 80 8 0x20002002c08005c3b80405a1b80b8bf00a000218010f40b4370170000f816 = true := by decide +kernel
theorem c88 : R 88 8 0x4008010020040080b0020040080317c3cc0080300600c0080b0020140180317c3cc01044000108228010f41082c86f1ae000218010dc0b43700100010800 = true := by decide +kernel
theorem c96 : R 96 8 0x43700d00010c0487b0120200580101202858800076000218090040ac010580520001680800a0082186e006000218010022f821 = true := by decide +kernel
theorem c104 : R 104 8 0x981280d043010060220480b01200b0420840502302c08e24ce68930f80c00909b0000f40004205e00016809012020168010120284d = true := by decide +kernel
theorem c112 : R 112 8 0xd40002c04c058120170dc08c000430000fc000430100cc0104203c1301686e03812821 = true := by decide +kernel
theorem c120 : R 120 8 0x20043702d0dc0e4000430dc0d81686f0021d8218010dc0b40487a05a0243d02d0021b816 = true := by decide +kernel
theorem c128 : R 128 8 0x10120001680002c0040080117c10c5f80009c10c00017000104000430022f816 = true := by decide +kernel
theorem c136 : R 136 8 0x2024008000860000b8090120240180901600c010b100005c000160a20001605100600021 = true := by decide +kernel
theorem c144 : R 144 8 0x20040002d00005c000160a4058290160a60001680002e0000b = true := by decide +kernel
theorem c152 : R 152 8 0xae014490430de000000420000002a0520581500b8010000b4008bf0001402c = true := by decide +kernel
theorem c160 : R 160 8 0xac16c5f04317e2482e04301016c028090101bc0280500810c028040581680b05b00a1e82105900815821 = true := by decide +kernel
theorem c168 : R 168 8 0x20243b86f0001643b80005a0243b80901200c0480b006008638000b61b82105f0de0002c0580be0043b8000ac1bc0480205a0000b = true := by decide +kernel
theorem c176 : R 176 8 0x21b8008000860040086f0041640086f00010c008770dc10c000160c20001606002e0045f8bf00017837 = true := by decide +kernel
theorem c184 : R 184 8 0x1945004e0860040080100200405801002004008010061b88f801002004008010160040080818e004008010dc1640186f00418c0006e0c4058310170021b816 = true := by decide +kernel
theorem c192 : R 192 8 0x20240002d0be24c5005c0b21d82d8000841982c80008419c3b0570001642f8a009c10c0280100010c018030020040286f17c19058 = true := by decide +kernel
theorem c200 : R 200 8 0x2004008010020040080317c2c40080300600c0006900a2f8588000a40b4008550020883105010a004008000d01982f0840d20043b0430021b8168010021d821 = true := by decide +kernel
theorem c208 : R 208 8 0x8030080b402805124108000010060081685e02e0002a02d006004008050de2f842 = true := by decide +kernel
theorem c216 : R 216 8 0x8020d600c010580d80583606b04418c1106e0d405c0280205a0000b97402e1d80b = true := by decide +kernel
theorem c224 : R 224 8 0x20041102d00a5d01680900e01c048770102140001700a0140487700a010428050120140180500a020360b100a014048050101ac2a8041621dc0106d00600837 = true := by decide +kernel
theorem c232 : R 232 8 0x1bcbb02d00405c02803006014028090ee0105880500200c028050121dc01801000374018050ec10c0480500a0140487610a0000b80100200021 = true := by decide +kernel
theorem c240 : R 240 3 0x40001700a008168050001b821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (cs c144))) (appendSafe (appendSafe (cs c152) (cs c160)) (appendSafe (cs c168) (cs c176)))) (appendSafe (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (cs c208))) (appendSafe (appendSafe (cs c216) (cs c224)) (appendSafe (cs c232) (cs c240))))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 8 0x680101200400800014020000c71aa130030040b2134028a008602003809012024048080042c0038091422800006f0100140480901202404002160014048050bc000378050080080080501201404805012014048050120140680d01a030d1 = true := by decide +kernel
theorem c8 : R 8 8 0x1a0320140280501a034060b002c054048050120140680d0183180901100803c0280501a0240680d01a030848030061342684c00c0304d84d0060200505909a00c040080b21340000b00228037809002000068010020240580901200400809010008a5 = true := by decide +kernel
theorem c16 : R 16 8 0x80501a0740280900a024028050081040280501201404805012010d104608a014048050120102103f00a0240202d01201012020034058091b80841001f8050080a8118090120101e03a03c054040390100d81a0323720140280900a0240280500a0106380500a0101802f00a0140202c056014048080384d4028050080a0138050120140280404808c04805010038b080500a014048050120140280818c0800f01d0120140680900a0340680d01a0208f = true := by decide +kernel
theorem c24 : R 24 8 0x18c0405f0120142f0840c017c048050120140680d01a02406808212024048040ba0240480501014c0404e0944202e0510101340405a0b026c028050081582a805012014028040a4144048082681382680900a0240280d01a034040dc0941240280500a0240680d01831c028050120140480501201058 = true := by decide +kernel
theorem c32 : R 32 8 0x1a404800034160348090000602c067012008270580ce0240104c0b01943d8090001283706501217c000480de17c0687b0081640480900818c048050120203080501202084 = true := by decide +kernel
theorem c40 : R 40 8 0x10120203785f002024058090101506e809012024040700de0240487b00202405809010148a58090001402106d0001802106d0121bc0005e0dc1ac038090000803706b0120246b80003c214008070100702c = true := by decide +kernel
theorem c48 : R 48 8 0x1f83e07b0bc1603c8090120082d06e0ee1bc8685f0be0240e8090de358040f20ea000180430120203980101202c0480805c31c048090120203a07301201c008090160240402c26a024048000541603885f0001582c = true := by decide +kernel
theorem c56 : R 56 8 0x404808112024048041160040480b0120202211f0081dc000420b201c378000801604406c0d4198420800fc1e48680001a0283105c07c528438040fa0001e06f01202404809002024058090100e86e08500a0004185e0dc204048090000e037 = true := by decide +kernel
theorem c64 : R 64 8 0x8090020004905813a004000900b027404805000238378090120104d80901201404095012020488090104d04d0930120204c8a010a0140209700a0240280900a014020941260240413412023c0280500a0240680901a034060f211021c0208d00011842 = true := by decide +kernel
theorem c72 : R 72 8 0x10f600051043012024020a301201404809012014048090120209a0a30120240285e0de004000a109a0004d084142014008001301bc268090041084f8050002582c8090120004f80101200c0480100202405809010250a5 = true := by decide +kernel
theorem c80 : R 80 8 0x84d00a0002180309a01c010660de004268010001903784d002178218010021342684c018214268000160002c84d0000282184d00002021 = true := by decide +kernel
theorem c88 : R 88 8 0x10020042680013c1b8528010bc10c008010021340007010a01c008010020005280100e02c0080700c1bc0380500c5840080709a1340006a10a0040302d002004000680b20042680100027037 = true := by decide +kernel
theorem c96 : R 96 8 0x15617c008010081bc038010060083c84d1a826c0007605a1b80b0a9000294268011aa0042684d0f61348610909a004040a60b2004008010001d0378070020040080100201c0580100e0183980700a018a5 = true := by decide +kernel
theorem c104 : R 104 8 0x200400800142008378050000b0000b10002bc008030021342684d0983705780015a0002c8010022305507e0de1340007c0862340085f00200037 = true := by decide +kernel
theorem c112 : R 112 8 0x40008a05a004008001602a4000881360040084d09a000430850002140080111a230428070020004005810a0040088c1541bc2680500010c468050020002c = true := by decide +kernel
theorem c120 : R 120 8 0x16e17c508000b2004008030020005a800164010630b50020242f0590102cc0480901202404003002024050f21660242f0010001bc0280005a0004602d00a00016 = true := by decide +kernel
theorem c128 : R 128 8 0x2004058010020040180100204c0080301e0040080017e00c010bc174030e78010002fc008010020040080100202c00809002004008020146340180217a00400803002004018010160040480100a00c0100831a024018001760240480300202405803002024040022942ec008090060085c0001360085a8d408600400801002004018030002dc0184c1e63505b0070042c837 = true := by decide +kernel
theorem c136 : R 136 8 0xc30f404c000581860242f0110001bc2f87a01c10c0180300600c018010064340180509a0040180a26a00c0280500a00c0780300a014260c10082f08f8010020040080100200c0080121a00400801014300598020186340080121a00400809002008050c61820040480100002042 = true := by decide +kernel
theorem c144 : R 144 8 0xcb012000478000dc3240380809e024010841920240480209a00842807012010210c6096000210c70101240005818a0200b8030101b86280802a0082c = true := by decide +kernel
theorem c152 : R 152 8 0x2024040d10120202a80101202863809012024040d21a20240380901014c008090144d4048080a20002c0cf0bc0a4000590120206685f012020138010120286e809012024040ce19a0240487b01202012801012028a5808046000210ca12200021 = true := by decide +kernel
theorem c160 : R 160 8 0xe501016c010581c43801b0de0b037404034170368370d90de4342f80101200c500580662386b1081aa0004b8000b2024048081aa024048090120204a8010120288f808126000210d20ae00021 = true := by decide +kernel
theorem c168 : R 168 8 0x1d02c8760470001bc048090103a4048090103ac0480808a0040480a2683602180008601c37041000160740c8188398720e21ba4304d05c07e0005d80a2682c87003d00016404809012024048090100ec008090143c8738001320002c = true := by decide +kernel
theorem c176 : R 176 8 0x80300600c0480300200c100c900419c0110900601c04043002004000f1002008630641603c4008090bc160788010121e82c0ef006178318000dc3bc00061000160778080be0002c = true := by decide +kernel
theorem c184 : R 184 8 0x3d40485e0860040080100200c008010003504f0dd002004008010020240409a1e60242f0430020040080100200400803002000780d20e047c008210020040080100200c00801002004008021e601868801006018371cf002004008013543bc0106c162004008010020040080219427063 = true := by decide +kernel
theorem c192 : R 192 8 0x80100200400801002004008021cc280798001f60207c07e0dc3c4008010101f0370fb0121783d0581f217c008010bc1bc008010020203b06f0021b8168001ee018798010403d4009ab0120087284c0f2430a5 = true := by decide +kernel
theorem c200 : R 200 8 0x40185f0060005180010a00400808118164008010102282c801002004048010120204d801002004008030020007b0e811037400801006004000f0164218588010003f4018001f02104d0fd0020240085e1060004d = true := by decide +kernel
theorem c208 : R 208 8 0x7f8010121782c8010020040080100600400801006004011090020040180300600405801002004018021e60105214b002004008010020040080300200c260f30020040080101600400801006004010f30020040080100200c00802162004018030060040580300200c010f100a1308f8010061e821 = true := by decide +kernel
theorem c216 : R 216 8 0x20040080100040c00801002008570dc206004000ad0001bc008030060040180a1f200c0280300202c0080300a230b08010003e4008001542140080300600c0180300202c0180100600c010f70082a0b080100600c0180101600401802202014261082020040480014c1bc000ff1aa0002c = true := by decide +kernel
theorem c224 : R 224 8 0x42c0480500816404801000424038010020240580900200404809012020b010900202400805002000830b020a0001680900c414038070120140480901600c0110820a024028050001bc008010020040080100200c0080100200c4611f0020040080100200400801002004018010042c09a = true := by decide +kernel
theorem c232 : R 232 8 0x8a8090120002c113010444018000dc44404803000160878070120002c10f0120240005821a024008000b0434048000860208580901200837 = true := by decide +kernel
theorem c240 : R 240 8 0x8090120240480301202c0180218c46c0002d0120208c80901200c0480b0060086e8090120240411a2320240480701601c0480900602405803004634008090120140006e22e000161170120002111501200021 = true := by decide +kernel
theorem c248 : R 248 8 0x4908b11021c4808a11e2384288280221202c0180229448c028050001640480301202404809006024058030043c8908050020082c11f00a0082111d012024008000de0188a80700e01c02807026014018081e600c0480301200037 = true := by decide +kernel
theorem c256 : R 256 8 0x20240480225a0040380b0060240180901200c0480b006008bb80101200c028000dc4ac008030001609580900a0002c124246010948000de01c0412500e024021270120240180901600c0113500a0140004300e00016 = true := by decide +kernel
theorem c264 : R 264 8 0x2134028010001640080109a1308406f09a000838000b2134011060860000b8050044bc028020dc4bc028010060003712d00a00021 = true := by decide +kernel
theorem c272 : R 272 8 0x101200016131002004001120dc4c40280111a0008808500201c2680021c1bc008010004302c80109a0040012a0de134028000860040084d00841037 = true := by decide +kernel
theorem c280 : R 280 8 0x9a8022660040188d0061342684d006008841330020040105900e00c0180700e01c008030060086e8010020040011a0de01c008010020040380100e04c0080700c4640280500a018bb8010021340012c0de004001150021f03787d01200021 = true := by decide +kernel
theorem c288 : R 288 8 0x8070060040011c0dc4840080311a2303784d00a0002188d00a0040005911a00c000430060040280425e008428050000b000 = true := by decide +kernel
theorem c296 : R 296 8 0x4d89402d00a00016136270498218050004e02180026e004001350004904d801002134001220de000908010022303780111847821 = true := by decide +kernel
theorem c304 : R 304 8 0x109a000838000b21e89e8000860240313d00e02404805012024058090100088f13d0120142f8000002142613a05a1340202d0104ec03809012024048030043189d80900a0102c = true := by decide +kernel
theorem c312 : R 312 8 0xa880900010c0480900853c048062960140480828850404809012020b014e2920209f1430085304d809010528a48090120240280828c50c0680900a0240416028850c0280900a0340680901a034060f2282014048190084fc0280d03a0140680d01a0140680c2c200c0184d0984203784d00441821 = true := by decide +kernel
theorem c320 : R 320 8 0x159012000a20582b202404800286178421570105543d8010005004d1550120043b80027c2143b80d0f60102c153012008211530120082115101200021 = true := by decide +kernel
theorem c328 : R 328 8 0x57c048090ee17c0008500c5640380100e02c038062960240480821201404809000520378090120040480b012020a30b02ba1dc00043012020ad8770120240180901600c010f3012024048082b856c0480900e0243d80901200c0480b006008c680900a00021 = true := by decide +kernel
theorem c336 : R 336 8 0x161002134008002ac210b0801002234468002a826c0184d00e008a906f002004001500b200c0084d09a0009e08509a014018000b2134008010bc160aa1522b05789e80229e00058 = true := by decide +kernel
theorem c344 : R 344 8 0x20043d80008601c0088d0021340015f0f42c40380100201c038070020085888d002004008002b8214038010022340080100e0040381300201c0315b00a0140280631a004001590021f4260850fa0240004301200016 = true := by decide +kernel
theorem c352 : R 352 8 0x84d0000b4008002c60140082300213058801002004008010060040080618c59401801000160b2163000108b10170020140085500208c0013a1620040080100201c0080300201863 = true := by decide +kernel
theorem c360 : R 360 8 0x40380d01217c0380700e004030c700200400167002004001690002c89e0f22d20042f85e0b059c0080808459c0002d0021ec009180b20040080100e0040080613600c6a84d00200837 = true := by decide +kernel
theorem c368 : R 368 8 0x801002004008010020040180100c374008010021ec0006f00e0040080100217c0080100e0840380700a00c028062c217c3d02d0020001680300c598218010f60002185f0f646021 = true := by decide +kernel
theorem c376 : R 376 8 0x100e0340485f00e01c038030020186e85e02e00c3d8000860040087b000164008010dc10c0080005a01c001691aa1e83780100200021 = true := by decide +kernel
theorem c384 : R 384 8 0x202400801012028b68090020040480b01200400809016024048090106e0b68010120040085f0020085880810e0240480101202c048080043704380900a17c0000010a17c3d02c2d60043d8010001b8b58010de0002c80116e17c788230004104d = true := by decide +kernel
theorem c392 : R 392 8 0x48c0480500a00037803002004011710061304d80100200400803002000b816f004218791710020242f059002020168090105bc04809012024048080060240480a23c5bc0485e002000378030063540287a2da0004d = true := by decide +kernel
theorem c400 : R 400 8 0x5e400809002004008010bc2c0bb801006000ba8001085dc0186f0045cc000842e6014009ad0020889109b0020040080100201c0080300200c030f22ea000b90422e60001680824601c0480901200c0480b00600879 = true := by decide +kernel
theorem c408 : R 408 8 0xc180501200c0080010a0040080100200400801002084008010020540280100e00c0318d00600400803002004008030160140180501e00400803016008c0803002008be16c2f20888425230200c01801012004008050bc418bf0f3002000be8010020040080100200405801002004048010020040185e372004058010020040180300202c0080100200c008010005ec0180b01601c031e5002000bd80100200405801002004018010020040080b0020040480101073c0480100e02c0017900201c058010120240080501600404809012020dc = true := by decide +kernel
theorem c416 : R 416 8 0x100c058c480830e020a080010861c0487627e00037805006134018091aa0042680218e00c0180300600c0780300600c018031aa004011830045f0bb80300600c018030060040182100e0040181423e0040480109a008c18002da00c11802210424268010120040285e20c61058 = true := by decide +kernel
theorem c424 : R 424 8 0x2134008090ee0142f14c3182c40380831601c0480900e01c1080700c52c0080701452c04809012000a480010a0240480901051c008090142c4048090120241182301201c048070120240180100a024051770120001618b00e000a28000dc62c0485e28600037 = true := by decide +kernel
theorem c432 : R 432 8 0xc88010020043b06e326000c88010f41bc00803002014008230004a85880300a018b3823006000a90b10021540080500208c001501620040010a08461c1118a31e130b780029e0086318f01200021 = true := by decide +kernel
theorem c440 : R 440 8 0x4008090be08c0085422826c00801006000c580100c3c0ac0c7002004008060b06640085500200c008222e84486319900a0042a8010445c8880b10020040080032e000c9801002004001882ac47c0080032e004008010060040019430c550841950021d821 = true := by decide +kernel
theorem c448 : R 448 8 0x10020040080700200c0080616200400801002004008070020186380100a00401801046000960b100200400801002004008070020040180100601c0514b00064402803002154008230005706e807002004028030006440285500e0040382100e01c1180300e0041080700a01c0315a44e0040080100e0040180100c2c40085500208c0080500045858 = true := by decide +kernel
theorem c456 : R 456 8 0x20040119b00a0042a801046000920dd0020140085500208c001221620041180100a004788002402c4008010020188f06f00200c0080500208c0012e16201c001950085a0c71702bc2c4008070020040380100e0040180100c3cc008010020240080300201058 = true := by decide +kernel
theorem c464 : R 464 8 0x8070060140180500601c0380701200c0080623e00c0285f00600c2f8010042c40080100200400801002004b98010020040184c26a004018030060040580300602c008030085a4018050985840280500a5cc018050020140516700a0108480100066c008010004a04d80100066c0080024c214008010020040180702a0040080300201c00803002018b0 = true := by decide +kernel
theorem c472 : R 472 8 0x40080033e00400801002004018010020040188c26a00c0119d00200c0180301600c018030006540288c2960040080b00200400801006004008010020088f8010060040580300200c0180300600c0119300a130a580100602c008010060040080100200c01801006008c88051186340080100201400805002130588030065cc048030021304d8030020045b8050021304d = true := by decide +kernel
theorem c480 : R 480 8 0x10020040080100200c0080416200400801002004008070020186380100a17c028010020043e0b10020040080100200c008010060043e0f3002004000430060040180300200c00803016008d080300200c2a80100200c05199006014078002ec5ac111304d0684028030020040286f1182c400801016004008030060040080b002000cf8030046740080032e00c078002c858108 = true := by decide +kernel
theorem c488 : R 488 8 0x100200c0580300600c01803006008d180300466c021362c200402801002004028011182c4008010020040388c10a0040180100068c0280100a0009a0dd00208c00803002014001321620040080100200401801002014008010020088f8010020040080100200400801006004031090020040080100e0040080100e004008030020189a = true := by decide +kernel
theorem c496 : R 496 8 0x200c0102d0060089104300a134008020b2134008023481640301700c05c008030004e02c8010020040080100e0040080100600400803002010a5 = true := by decide +kernel
theorem c504 : R 504 8 0x40280605a00c008020860040180208600c0102c34e004008020b069c018020860040102d00600816 = true := by decide +kernel
theorem c512 : R 512 8 0x401802208108d401635005c001a90060082c8030040b4018020580040080100a1302c = true := by decide +kernel
theorem c520 : R 520 8 0x100200c0404300601c001aa0b201c00800086020d580700e024028021346ac048030081640280512410c028050120140380900a014020c700600816 = true := by decide +kernel
theorem c528 : R 528 8 0x20140081300200446805006004048010060140480429601c0680701a0243e80700e04c038050060188f8030080b40280500a014468050060140a8050460140280426a00c0181500600c0187d00600c0180300a0040180229601c0388d00e01c0380700e01c0380f00e0188f88d0040b40280100a2482c = true := by decide +kernel
theorem c536 : R 536 8 0x40280205a004028920860043e80808601c0680701a0240380700e04c0280500c4243e807002088d506f00e284008040b201c0387d00e01c0380700e02c0280700e01c0313500a0140280900a0140280300a024098051e20109a = true := by decide +kernel
theorem c544 : R 544 8 0x40280512410c0080500410c028010060040180700a024028030020008487d00a248211b10fa0144905835e00c018040b2004011ae35a088d316b0442c0d680500a2482c = true := by decide +kernel
theorem c552 : R 552 8 0x20140102d00a014490432e200c49043006160d980500a2484280802e014028920860243e8760861d80b = true := by decide +kernel
theorem c560 : R 560 8 0xda80100010c001b50020002c80100600021805002024021b60de004aa1b4366088d482213600c0180408600c0002d0021e816 = true := by decide +kernel
theorem c568 : R 568 8 0x7040180237a00c0108500235c001bb000700df8222ee08c110f237e008dc8030041bc0280500a024021b900a014018050126b40211f00a0140280900a0140380900a004020f23764b0de8610445d41109a37620c1c1b90445cc1109a37200016 = true := by decide +kernel
theorem c576 : R 576 8 0x20140080501200402807012014008050020140213500a01404805012014018050aa0106e80500a020e380500a0140487d0120142a8010084d40280438a0240280300a0240280500a020de11f00600c028030046ec021c500870c0282233065c028222c2014021c300a0240280500a024028083721540213500a0140480500a0140280900a014020f300a01016 = true := by decide +kernel
theorem c584 : R 584 8 0x100a0140480500a01c0280900a01400804212024028050120140380500e024028050020108f80501a01c04809002024040b100202400803002004008021620140280900a01c0480500a004020dd0120240380901201c008070120206e80500a0240180500e024028010083740280500a014008050060140480500a01084 = true := by decide +kernel
theorem c592 : R 592 8 0x80500a0240280500a00c0280900a15402109012024031cb012024038070107243e80901047c021c9008108e480101a0102c80500a0240180500a01402805012154021090020040080700200403801002004020f30120240480900e014028050020006e8050020140080500e0240280500a01079 = true := by decide +kernel
theorem c600 : R 600 8 0x40480500a0240280900a00c0080500a0241180500452c0280500a0240280300a014118010003cc028010aa08c0106f00a0040280500a004028050120140280500847c02805012014028050120140280300a3c40211f2e2014028050a81bc0480500a0242c8050087340280300a0240285500852c0480901201c03809012018e580900a02084 = true := by decide +kernel
theorem c608 : R 608 8 0x80100473c0080300208c010b100a00400807002000428070120040480101204c04807012024048083a84d40380901201c03809012024048083a074c0480026a0040480100074400085002004008010020040080100e0040080101047c028090020140180500a0040180701201c0280100852c018092a8738e682233608858 = true := by decide +kernel
theorem c616 : R 616 8 0x100e00c0480301200c038030160140180100e01c9814b00600c008010fa0040180b11831c0280511a0040280b006014ab8003543cc018032ae00c0280210a01c4680100e0040380b00e01c980dd012024988050060240209b11a0044904239e0040180104600842 = true := by decide +kernel
theorem c624 : R 624 8 0x40280301e0140080900200c028090083cc008010020040180300600c098050043cc018010260040080410a01c0080300200c0380700601c098050060040013500200400801002004078070060086e803006010eb8030060143e80300a04c018050004d40180500a00c0180300602c0280500a00c0080500a558b080100200405801002004018010020040080100a0040580100202c0180100a018fd = true := by decide +kernel
theorem c632 : R 632 8 0x200c0180f0060540180500876c0180b01e00c0180f00a010e2805032008e01af00a00c048024a600401803006004018031ae010ed8043b2014111a033e0141118d00a010ec8010060140180500a0243b8030020009a80300603c0180300a0140280f03200c0180f00a010e1805032008df1ad00a154018090060492980300603c0180100200c0280300a0140180023e0140080300a0040180500a024028030020008f80500200c028010060140280301204c02803002000a58010260040080100200402801002004078010020140080100201401803012038fd = true := by decide +kernel
theorem c640 : R 640 8 0x40280100a0140080500e0140480500a0140211f012004028030120140380100601c0280900a00c008002c20040080100200401801002004000dd01200c0280300a0240280700600c0480901c47c0480301201c04807012024008090120140411f00a0140480500e0140480500a004020f300a0040180500200c3e8050120140180100047c0180300600c078050060140c803006008eb80500871c028030106c40280300a02108 = true := by decide +kernel
theorem c648 : R 648 8 0x40280100a0040280500a1dc018043ba02402805024528ee80d00a0082c80500a0240280500a00c028050120142a80423e014018051241640280300a00c0280300600c0280300a0140711f00a0040180100601c00805006024028030020009a801002004008010020240080100200c008010020040216100a0140280500a0140480300a0140380500a0389a = true := by decide +kernel
theorem c656 : R 656 8 0x100600c0280f00600c0280300a014008030020009a8050020140280500a0240280100a014028050084d40480100a00c0480f00878c0080300a014048050060040017701200c02809006014048043c200c018090120389a1e100a00c011de0de00c0180f00600c0180300a5d40180300a008e680436600c0180034600c0180500600c0187d0060140980300a0008f8090060240380900e0240187d0107740480900a020a5 = true := by decide +kernel
theorem c664 : R 664 8 0x20040180300600c01801006028f2801006008e780436a0040018d0060140280300600c0180500a0140180500a0509a8010020140105900a004018050020140180900a004018050060040014b00a014028020b200c009543c878c111a30442c401805012014028050120140180100a01404805006010b080500a014028090060140280500a0141180500a050a5 = true := by decide +kernel
theorem c672 : R 672 5 0x100200c008000b20140080608601c008090160240480900a020ea8070dc6dc02808296004008010020040080100200401801012004008042960140480100a004028050020040180700a02400803002000bb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))))) (appendSafe (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (appendSafe (cs c104) (cs c112)))) (appendSafe (appendSafe (cs c120) (appendSafe (cs c128) (cs c136))) (appendSafe (cs c144) (appendSafe (cs c152) (cs c160)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (appendSafe (cs c192) (cs c200)))) (appendSafe (appendSafe (cs c208) (cs c216)) (appendSafe (cs c224) (appendSafe (cs c232) (cs c240))))) (appendSafe (appendSafe (appendSafe (cs c248) (cs c256)) (appendSafe (cs c264) (appendSafe (cs c272) (cs c280)))) (appendSafe (appendSafe (cs c288) (appendSafe (cs c296) (cs c304))) (appendSafe (cs c312) (appendSafe (cs c320) (cs c328))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c336) (cs c344)) (appendSafe (cs c352) (appendSafe (cs c360) (cs c368)))) (appendSafe (appendSafe (cs c376) (cs c384)) (appendSafe (cs c392) (appendSafe (cs c400) (cs c408))))) (appendSafe (appendSafe (appendSafe (cs c416) (cs c424)) (appendSafe (cs c432) (appendSafe (cs c440) (cs c448)))) (appendSafe (appendSafe (cs c456) (appendSafe (cs c464) (cs c472))) (appendSafe (cs c480) (appendSafe (cs c488) (cs c496)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c504) (cs c512)) (appendSafe (cs c520) (appendSafe (cs c528) (cs c536)))) (appendSafe (appendSafe (cs c544) (appendSafe (cs c552) (cs c560))) (appendSafe (cs c568) (appendSafe (cs c576) (cs c584))))) (appendSafe (appendSafe (appendSafe (cs c592) (cs c600)) (appendSafe (cs c608) (appendSafe (cs c616) (cs c624)))) (appendSafe (appendSafe (cs c632) (appendSafe (cs c640) (cs c648))) (appendSafe (cs c656) (appendSafe (cs c664) (cs c672))))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 8 0xc01702c0540a418027060094180230620dc188360400780e01a34601c0180203200c0180701e01c0380700600c0380601201c030103440640180700600c010160280480300e1e60240401001e0240380b01202c0380900e0240380900e02c0480b00e0240380902e02c0b80b02e05c0b81700e0c4180006060180680700e01c0380700c02403806008420068070122380500600426c0480801001c0480701201c0480701201c0480701201c0480701205c0b80702e01c0b80700e0c41800052a024040040060240380900e0240380900e0240380900e0240380902e0240b81702e05c0383100e01c188300020196b = true := by decide +kernel
theorem c8 : R 8 8 0x10120240480701201c048070120240380101202c048080445d82c05700e024038090120140b81700205c0581702c0f40b80702e018dc0540a41440380902e01c0481702e05c0081701605c0381702c0840b80639c138268090120240b8070620240b81702e05c0081701605c0b01e3441282480701201c0481702e05c0181701e05c0b03502e018bb04608a0202180901205c0b8070620240381702e05c0b81700205c0581702c0c8fd8090101001f80900e0c40481d00e0240380900e024038310120dc0380900e0240b03d0120dc0b81702e05c0383100e0c1818090100e81c80900e024038310100dc0380900e0240380900e0c40483700e0240b81702c0d40b03302e05955 = true := by decide +kernel
theorem c16 : R 16 8 0x8090102204380900e024038310102140380900e0240380900e0c40483700e0240b81700e0c40b08302e05c0383100e0c18180901201c0480701201c048070120040480b0120201816101205c1880900e0240380900e024048080f60240480701201c0480701201c0480101202c0480805c9f84007f01201c0480701201c0407c0f20240380900e020328070101702c8080a81382504700e0800885300e0182003a05a0198c07c0f41e4048080c416c038070101d83a0560a4124030730120dc0307100c1b83606b00003c0503e0700a95580901201c0480701201c0480901202400809016024040282ee024048080d019c0480900e0c4048090101903180701201c0305100202405809010099138090120203005f0120240383101201c048090101702d80700e02403043002024058090100d929 = true := by decide +kernel
theorem c24 : R 24 8 0x14e00403801002000520a21400386e80700e0204f80701201c038070120040380b00e0184e80100e01c0380639c27c0380900e0244a8001342c40480813826c048070620240e80701201c0480701201c1880906e01c0480701201c1880906e05c0b81702e01c1880706201c18807060d6c0380100201c040990020040382100e0240309100e0040080611a0040382100201c0308900a0193409900023c038010120040080612c2540008623e0240409301201c0480100e18c0480300e0240480812023c0380100e01c0080101202c048081089a04608b012024048070120040382102e00c0381702e0040b81700205c0581702c20908 = true := by decide +kernel
theorem c32 : R 32 8 0x2c400807012004000af002000450dc15e0045e8000b02b4028070060082508415a0140190300e0082409a1560045e807006004038010001186e0ab00201c008001520040004418c2a4008bd000108378070020005380100201c0580700e01c0080100e0180880700e018d1 = true := by decide +kernel
theorem c40 : R 40 8 0x403807006004038061742e40380300201c0580700e00c008bd00201c0580100e0182e80700a0193480100e00c008000b42105b0b500e004000541082dc0380100e40c818000a42c40080016a01c000501082cc0080700200027084166004038010020040004c1602c4008bd0020040180100023063 = true := by decide +kernel
theorem c48 : R 48 8 0x100e01860801002004008010020040380b00201c0306700e014031a300e01c0380100c3086080616a00400807016004038060ca01c0280637201c03801000188370bf0020240080015e000490b100e01c0080100c2fc0080100e02c028070020045e80100e02c0080700c2440380500c89c008070020040008e1082ec00801002000548000c02c40380617200400801002004000bd00201c0580100e0182f80700a018dc = true := by decide +kernel
theorem c56 : R 56 8 0x1ce01c038010001c0420e41c41cc008001c2000670b01be0240080100a004000970043186e0da1b20006b80906e0040380b00601c009032042880b1761a834c008001a20006706e16033403807006004038030041b00a88e1e4328640c70002f06280100e02c47805002408508941281a8bb0c3002004008010001a04d = true := by decide +kernel
theorem c64 : R 64 8 0x8001d83ac00801002024008001e83cc0008023e0040080701601c030ed0020040380b00e01c048010003c07780100e02c0080700c1fc0380500c9a400801002024008001b832c0007c1ba00406801002004000da1920003d0dc1da0040080016e02c000ac1d2004000e70143906f0d81a83306380014e02c0009e1301e00c8040189f875801002024008001c434c000761ba01c0080100e02c0380700e004008010020040380b00201c0307500e014031e41d2004048000e6004008001c03406e = true := by decide +kernel
theorem c72 : R 72 8 0x414018061f62383780100040c008010020040080100200400813002004018030060007f8020147940180300e0002c80700a0088080700e01c0280300e03c0280300e0180480700e03c0280700c3e0fd10100601c478041fc01c010f618e0041080100200400801006004000fd00200400801002084018010420040080100200c00801002084030f900200c03004606004000fd002004008010020040080104200401801002004098010020087d8001ec009138090103e07b80900e0240380900e0240380900e0240380900e0240381702e05c0b81700e01c1883000201c0382106214981 = true := by decide +kernel
theorem c80 : R 80 8 0x20040011500200400801002004058010020040080104200400801002004018010020008980100204c00801016008880f70040399780300600c0180300200c0180300200c0180300603c0080302e00c0080502e00c0280f00200c3126901614c0581301603c0580a21e02c0980b0a603c0585302602c0780a210040f280100202c0510f00202c0580100202c018010160040580100202c0080b01614c008010060040081300200c0780100204c0010d00603c0110a20c039d980100204c008130020040080102600405803002004008010020040980101600c0080101604c018010c605c0b80301e0141a31900600c0780301e00c0180300a0140280f00602c0180300600c0280500a03c0180b00600c1b80501603c0b81700a03c018626320240410820e0240380900e0240380f01202c0380900e0240380900e03c0480b02e05c0b81702e03c0b80b00e0c41800060600c0180100a00c008030044140180100440c01101006004010fd008030e7 = true := by decide +kernel
theorem c88 : R 88 8 0x9112100e0240380902e05c0b81702e0580e80302e03c0380702e0c0dc11e23a0208d80901205c0381700e05c0b81702e05c0b01b00205c051b900603c018030060140180500600c0180503200c028030060088c80500845c0280301603cce1000320140111501c439768030044640180300600c0180300601c018050020088980300805c008030147940280422e00c0180500600c0280301e00c0380300a0100a111008428dc80100202c0599d002004008010020040180100200400801002004018010020040080022600c078030020040180f00223809319002004058010020040080100200c008010020040080100200c008010020040080b006004008010260842980301e00c03806632004108010020040081300202c01801000454008010020840081300202c10853006004108010020040980101600c008061f201c0380f00c041c3 = true := by decide +kernel
theorem c96 : R 96 8 0x20240480701201c048070120240480901202014801012028bb80901051c0480701201c04809010510a180901201c0380901202042801012028fd809012020a013f01201c048090104f09d80900e018948090100dc00809014794048090104e09b80900e024038090120209a13300e0240311b01202012801012029088090120240380900e0240380901201c048080460040480a2ec4c0978090120240381700e05c0480902e05c0b8161060040b80a3444b09512900e0240b80701205c0b81702e05c0b03500e01c0b83100605c0781700c840931250120240480702e05c0b81702e0581980102e028b0 = true := by decide +kernel
theorem c104 : R 104 8 0x2d2004008162ce0040404216201c03809006000b280701201c0380300201c1016301200c0080100e01c03041006004038204a4594008062c200c038090062501f8001e4588b080701201c0481702e0040b80700e05c0080702e0040382102e0581e80102e0291380901201c0480701201c04807012024040310020240516101205c1880900e0240380900e024048082b20240480900e0240380900e02403809012020178010120294a15e2ba0240380900e024038082b455c048070105140380827a01c0413500c4c09612624447c038061100e81680700e0808485265c568ac157012020a113a26601c038082a85489512100c5440314f00c530a514810c0e01580020e0293f = true := by decide +kernel
theorem c112 : R 112 8 0x8010005cc008010020040080100200400801042004cf161004158d1801002004008002e20040080100200400803002004008010044c0461b9002000b8801002004008010020840080100200400813002004018010020089708a42200c01801006008b78022da00c0080304200c0080225a00c0004b006004018203f600c0116f00601c0080300600c0180301200c008030404ac010490046e4018022da01c0112901026c008010020040016b002004001670020041080100200400801004498231cf002000b58010020040080100208400801002004008010045a400802248110f2 = true := by decide +kernel
theorem c120 : R 120 8 0x801002004008010020840080100600400801002008a108e2ee00c0180300200c0180100e00c008070060040117a2960040017b00200400801002004018090020040080100200401809002004008010060040082100201c1880700601c182ed002000bb80100200400801002004008010020040080300200400801002008b41400c089c00801042080ba8010020040080100200c008010020040080100200c00801002004008022f20189f8010060182f2d7002084008010420040080100200403821002004101762ea0040082100200400821002004008002d859c0313d00200c0305c6320040080100200400801002084008070020040113a0b4584008010020040017300200400801002004008002c600400803000160dc = true := by decide +kernel
theorem c128 : R 128 8 0x40080032a0040080100200400803002004008130020040118a2a81d8dc801002084008010020040080104200c0082100208400801002004008030020040080100200c008062a6004018060e8bb400800326004008010020040080100204c001910060040080230c1c8dc80100063c00801002004008010020040080102600c00801002008a809639c6340018b000624041870101b8631843046040080100e004001790020840017f00e0c40080100267c0480229c2503606a44e0040017d00200400801002004008010060040080102600400803000518491e5002084008010420040080100208400803002000be80100200401801042004008010420040180100c5140080300c24176 = true := by decide +kernel
theorem c136 : R 136 8 0x201c03809006000cf80701201c0380300201c0580701200c0080700e01c0080700601c0780100e0840380613a00c00807014c60cf80100e00c0380900625401800136000848010020040080100065c00801000654008010020040080100200c0080100200409801002008ce15e100a540080100200410803002084001970020040080100208401801042004008130020040119b00c5740080300c1f9608030060040380300600403821006004018210060040380300201c01801004660fd801002004008010020040180100200c0080100204c00801004610ad07c39e0040080100200400829002004008010020040080100600400803002000c11580f4844001970020040080100200c008002e6004008010045bc0080100064c0080031e008c61802c855c008021301e160 = true := by decide +kernel
theorem c144 : R 144 8 0x200405801002004008010060040080b0020040080100202c018023460040080100200c07801002000b580301e004010aa606004001a50020040080100200400801002004018010060040118d00200400801002004001a50020040080100202c0080100208400801006004011fb0020040080100202c0080100200c0180100447c0180234600400803002004018010160040180101600400801006008b48041507ec0080300200c0180300468c0080300602c0180100600405801002004018022ce0145e227002004008010020040080b0020040080300200400801000680cf8010020040180013c898d080100e0040080100625058 = true := by decide +kernel
theorem c152 : R 152 8 0x80100069c0080100200400801016004008010020040180100200c0080239e004008010020040080034e004008010160040080100201400801002014008023f600400801002004008010160040080300a0040113500600c008030060140180100602c0080300200c0480300200c0180037200c018030060140280501e00c0180301e00c019a100a0140a80f00a00c0580f04e00c0116f00a0640280500601056805004c640180300600c0080300603c0280300200c0580300200c01805006004018010060810880300a00c0180300600c0080300a0087980300a0140280100a00c0780500a014018022da02401801006018d1 = true := by decide +kernel
theorem c160 : R 160 8 0x200c011ab0020040180100200c0080b002004008030045e4020bc3460040580101600405801002004008010060040080b00202c0081300202c0180f00602c008010020040580300468c008002ee00c078010042e9c380b04e02c0580b02602c0780b01602c091ad01c6ac098282ea03c1d80b0342e0fd801016004008010020040180100202c008010020040080b00600405801002004008030020040082100603c0080300cbb4018010020040180100200c0580700200c0a80100200c008030160040380500201c0222700202c008010020040080300200405801002004058010006a4018010160040080100200c07801002000b880301e004010b0632004001a9002004008010020040080100200409803002004018010042b8e780100200400801002000d48010020040580100200401801002004018010062f0fd = true := by decide +kernel
theorem c168 : R 168 8 0x4008030060040180300600c0180300a00c028030060040580300200c011830083210880301600c011b700600c018050060140d8030046ac05827006008da80236200c058030060140180502a03c0180434060402117004410660c670e00c011b50020040180100200c0080b00201c008030046cc020c43446c4008070006bc4780013600c0080100600c0080100602c018030060040080100200c0580100e014008070088440080b00200405801002004008010060040080b0020040080b00603c0080100202c0080035200c0080b002000be80301e004010be68a004008010020040080100202c0080100200400801002004008002f600c018070048440080035a004008010020040080300200400803002008b0 = true := by decide +kernel
theorem c176 : R 176 8 0x8010020040080100200400801002004008030020040080100200c008021b47940080b002000e08010020040082900200c008010160040080037e00c0080b0020040082100200cd0801002000c7802232004010de1b0d6c0080037e00400801002004001bd002004018010020086b1770020040180300600405801006004058010020040180502a00c01802376010dc803008634020d44d200c011a30020040180b00600c018030020040180300600405801006004058010020040180231601069295006008dd80100200c0080100200c0580030e00c0281300600405801002004018041a0898dc80100061c04801002000670c70020040180300200c0580100602c0180300600c028030060140180300202c0080300202c0080100200c0118500832976 = true := by decide +kernel
theorem c184 : R 184 8 0x2004008010020040080100202c008070020040080100200400199006014038023f60040080100202c018010160040080b0020040180f0060040080b002000e08030046dc0080032e00c078010043b16b80101600400801002004018010020040080100603c0080100202c0080035200c011a3002000ca80301e004010ea5ae004008010160040080100600400801002000c980301e0040080100603c0080100070c0180237600874295002004008010020040080100064c0180100200c0080100070c008010046e4008021c889c008003520040080101600400801002004008010020040080100200409803002004018010043893480100070c00801002004008010020040980100200c00801006004008021c079400801002004008010160040080b002004008010020040080300200400801002004098030020040180100437160 = true := by decide +kernel
theorem c192 : R 192 8 0x10020040080b002004008030020040580100202c0080100202c01801016004058010020040980301e0040080100600401808632004008010020040080b002004008010020040080b0020040080102600c0080100200c008021e89a40080100600c008030160040180300600c018010160040180101600400801006008ce8041e494c008010020040580300202c0080b002004058010020040580300202c0080102600c0780100200401803006021608010020040580100200400801016004008010020040080100204c0180100200400803002008782690020040180b00600c0180100602c0080300600c0180300202c0080100200c018023360107725300202c0080100200400803002004058010020040080104200c00821002004008010060040080104200c0780100601976803002004018030020040180b00e00c008010020040180b00201c0280100e010fd = true := by decide +kernel
theorem c200 : R 200 8 0x7740480707a020ed80d01205c1880902e05c0481702e0d40b81702e05c0b80302e02c0b8164a4760eb9a300e0240b80701205c0b81702e05c0281702605c0380500a01c0b1e43a874c0480901205c0383101205c0b86302e05c0b81702e05c0181701605c0b1fb012020e81cf01201c0480701201c0480701201c0480701201c0481701201c0b81702e01c1880700e054032ab012020e61cb01201c048070260240580701201c0480701201c0980901601c0481702e05c0981701605c0b8070620c40383100e0c1a28063920340680700e018e380700e01c0380b006008a51c900e0240480838a0004d809010718e280900e0740480701201c0480701201c6e80900e0240380902e0dc0481702e05c0b8070620c42980702a05181 = true := by decide +kernel
theorem c208 : R 208 8 0x10320501201c0480701201c042023fe0240380900c7cc048070107a0f28083c0770ec1d500c744031c700e050e685300e01c0a814688809001ff012020f81e700e01c041fc3f4788ed1d700c7e4048363bc7dc0483700c7d0e71c500472c05803004b040480900e0240380900e024048090120240480301202c0180231a01c031f23e200c0480300a01c048063dc77c0b80700e01c038070620140381300a00c038084a6024048083d87ac0480900e0c40480900e084048083d079c0380901201cd180901200c0480b0060093f8090120240380900e0240380901201c0480900602405803004630f21e300e024038090120140b81702e05c0181701601c0b81700e00c011ce3c077c0480701205c0b81702e05c0b80700e05c1880502e04c0280300e058f2 = true := by decide +kernel
theorem c216 : R 216 8 0x80700e0210b8070120340380701201c0380300e02c0380700601c038030047910b80701201c0480900026c0380500601c0421501a0140180702a01c0480641e0140180641601c0380500e0640180500a01c0281500caa90a80241a01c02809012014018064260140111f0120210880900e024008070420240180706a0240480841c8340380900601c0180901200c0480b0060094a20a4120240480900e024008170c60240180702a05c0b81700605c0b81700605c058030048f40480900e0240380900e024038090120240180901600c0117701205c1880900e0240380900e0240480840201c0480701201c0480701201c0480901200c0480b0060094a = true := by decide +kernel
theorem c224 : R 224 8 0x22700201c00801002000e90b044a0045e80300a004008004143191280100e02400800446004002081b888c008bd000164038010008840680d0020040382100e0040080700e0640380638e0140280500c7e91080100e004048090020010f8043883cc038010008740680100201c0980700e0040080700e01c0380700e018e61ce43a004038010120040021a4307286e = true := by decide +kernel
theorem c232 : R 232 8 0x8cc0080100e000f08030008b86323300e004038003be00c0023018c8bc0b80302e01c0b83102e05c0080700601c0580300458116806456004028010007705822b00201c0280114e000ed0b04522a4038010007604222900e004039030007584d22700201c018010007504d = true := by decide +kernel
theorem c240 : R 240 8 0x11c801002004008003d826c0380646e004008010020040080700201c0980100e018f580500a014031cf00e01c0380100c8e11b80700e0340e8a900201c00807026004038063d20140280500c89c0180700e024008003cc2691a80101200400223000840588030060740180300a0040180300e0040182100a004028002ee01c038050020191a80301a0740280100e02c0280117a01c008070260040380641e0140280500c9a40180100e0140480100083058 = true := by decide +kernel
theorem c248 : R 248 8 0x49e01c03803002000fa09a498928fc801004921238021609140480300a00402804426008632424808fc0123d0120dc0080900601c058a70064090f219006008d180d002001198010020340680101a0840080d0187cc0480500a0340180100e02c0680c4748f402807002014038010007c4008041ba01c038010020040080100201c00807026004038063de0140280500c6e4038064760140280301200c0380706201c0380100e00c0380b006008dc = true := by decide +kernel
theorem c256 : R 256 8 0x20340080100e02c0325701a0040080701601c0425b0020012c80700201c0980100e0190280500a0140329500200400809012004002430008086e80101a004008010009040020018c95c0080045600114813000949192510020012780a4989111f2210008740980042c850ff80500a010e42944aa004008090120040024b0007f06e80700a0040080701601c038010020040080700201c0980100e018fd80500a014032104a6004048003f2004028010009206e2510120040280048c7d84d = true := by decide +kernel
theorem c264 : R 264 8 0x13980300e00c048030049c1371ca1ba0193680d00e01c038064d601c0380700e02c038062949b403809012251348001360240426a4d20240381d01201c0480701201c048071ba0240380900e0240b83701205c0b81702e01c188310a601c18830000c640326701a01c0380700e01c038064c60140280700c529338070120213226010a024042624c20240380900e0240380900e0240380900e0240380902e0240b81702e05c0383100e0c40383100e01c0a8146060012b255002004008084be0040025d0008188f = true := by decide +kernel
theorem c272 : R 272 8 0x201c0329c5360140480901201c04806530a340b80700e01c1880100e02c038064f201c048090109a404809010a594a80901201c1880901201c038090120214929100e0240480650e0240480301202c01802528a394680900e0240b81702e05c0380702e0c40081701605c0b27700e05c0b8163f4a2c0480707a0214428701205c1880902e05c0481702e18c0b81702e05c0b80102e02c0b8164e89a14228300e0240380902e05c0b81702e0140b80f02e01c0280502e058dc2804fe0240680901205c0b8070620240b81700e05c0b81702e05c0b81700605c0581702c8f4048084f89ec048064f20240e80701201c0480701201c1880906e01c048070120593b8164ea05c0b81702e01c1883100e0c41832f00e00c0127301a00c0180701e01c0380300601c0380700e01c0380700c730f2 = true := by decide +kernel
theorem c280 : R 280 8 0x2ab00601c018025082115580300640c038025042695480100e00400807002001400c6552004038010020040027e16201c0180054e0340180100e084038070060040380704201c0326b00e01c028063f4a9c0080700602401800548a8c002681e601c0380900e02150807018a740480700e0240329251ca294228100e01c0326b00e01c0a80700c9f40380700e0816b2a0534a44032885060214680900ca79348024f6000a5 = true := by decide +kernel
theorem c288 : R 288 8 0x100e01c038010020195c2b700e01c0680100201c0580700e2f40080100e0040381300201c0329300a014028065820040380101200400290134ad40180100e00147801000ac0632b500e0040380051a004002b21503715880102e05c0381706205c0b80100e02c01806268abc032ad0022f400801000a28632ad00201c0080114e29c0028818e29c008bd010a1837 = true := by decide +kernel
theorem c296 : R 296 8 0x117a0240480300e29c812a44e20006e2bd00e01c0080100e29c002a3000a7c4a10901a004012b50020040680101a02c0180d018a740680100601c0580d018aec0380700a0311e80900e00403801000a6c0080418e01c03801002004008010020040380b00201c0329900e0140318d00e0195d8050020240480100e01c1880700e0040380b006018c62b914e004008010020014b0b100e0195b801002004008a70020040380100e04c0080700ca540280500a018f2 = true := by decide +kernel
theorem c304 : R 304 8 0x16480258e00c01803002004000c658e004012c50001bc03801002014012c30020316080100e0140180702a0040080500601c0080704201c0380704600c0380104201c0280700c9898c2c300200c0380100a0240080900a16400825000980a5801000b040080100600c00801002084008010020040082100201c008010060040321100e004002bf0020340580100e01c008010020040382100e01c0280300a018f22bf00201c04801002254000b055a009552b50062f15e2a7004a81398004d89989a = true := by decide +kernel
theorem c312 : R 312 8 0x5aa004038090020044a80123031c008005a6004008010060040080104200400801002004108070020040180100c7ec03803004b440180d01e00c0380700e00c0180700e0140380704201c0380700e051082d100601c0180311cb3c0080218cb1c048030a8b34018225860095f2661e4b3404801002014002c500a004128004c84240180300200c0180100600c068030020096080300a00c00802596014061cf0020016580100200401801002004008010020041080100600400803002018f2 = true := by decide +kernel
theorem c320 : R 320 8 0x17180100e0040089500026c0380d00e0017080d00e0316f80100e01c0489500201c0391900a00c028063c8b844a80701217c008952302c4038065be254068030120340080100e0840485f00201c0380100e00c008063ca004108010020a40080100201c008005ba004008290020040082100e00410801026004008005b2004038201f200c0326a606004002dd0020040080100200400801002084008005ae00400801026004008065b60007b2684a4b616b80900e0040b80300205c0b80102e05c0b81700205c0180702e0c0e78070020016a801018b4c0080700e0040080100201c1080700e4640280300a018fd = true := by decide +kernel
theorem c328 : R 328 8 0x2004038000860017480112a018372e900e17c038940dcb9c0080100201400800134b9c0080701200400800134b9401807004b640180100c2c1728030060196b06e5c60042f80700200042 = true := by decide +kernel
theorem c336 : R 336 8 0x2004058010020040080100600c0080100202c0080100200c0080100202c008005a600c078030020017780300602c0180c604bc40080101200400800136004002ef00200400801006004008010020040080100208400803006004031e500e01c0080100cbc40080c5de004028070020040380100201c1080700e0140180500c89c008070020002c2ed0020040080112a0004d80700cbac008010020040080112a0040080704201c03805006014031b900e01c0180100e019762eb00e01c062cb00e00c0085f0020040382100e01c0280300a0191e = true := by decide +kernel
theorem c344 : R 344 8 0x15f8010120040085500026c0380100a02c0080700e01c008010020040080100e0840380700a00c028063c8bdc0080900200400894134bd40080900200402800134bcc03807000b6c47894136034008030020017480101a0316f80d01a0340480301a01c0480c3460140380100e2503780700e00400807002004008010020040382100e01c0280300a018d1 = true := by decide +kernel
theorem c352 : R 352 8 0x5fa0242f80102e0040081702e00c0b81700205c0180102c5dc03803000bec0680301a06c0080700e00c0080300201c1080700e01c03805006014032265f600c038090060044a8001620017c2bf002004008090020042a8001e60040680b00201c032f90020340580100e01c048010021540080100e0840380700a00c028064a6004008090020042a800136004068010020043d800134be400801002001722f7000ba4058005ea15179953002001702dc5a8b44028030089b113 = true := by decide +kernel
theorem c360 : R 360 8 0x80700e004008010020040080100201c1080700e0140180500c634003065fa0182c30700e17c038940dcc140330300217c0180100e004000dc606004038010de0004280701a01c00807004c0406807018bfc0080700e00c03815010bf4008b700601c0382300e0041080700a01c031c65acc044a80300e004598090be024038df04a000e213500e0197f89501a0240180d0020040382101217c0080700e00403803002018f2 = true := by decide +kernel
theorem c368 : R 368 8 0xc440180700600c4780300a251868001e60240430e61a0240380900e04c0480b06214c0380900e0240380900e04c0480b06214c0380902e05c0381302e02c1884502e05c0383100e0c403831060f24038010003ac0080100e02c03807002004008070160040380661601c028063c83ac008070020240080015c2a4003081e60240430a6120240380900e0240380900e0240380900e0240380902e0240b81702e05c0382106214c038070620c000806604c0c1180260e151802fb046014001c81e6034008030020018380101a0317f80d01a0340480301a01c038090186e40280700e2502c = true := by decide +kernel
theorem c376 : R 376 8 0x1002004a98010020040080102600c008010060044780215c5d98e80300600403801002004013190042a08480300200c0380100200400317000374008210020040080100208403801000c6c00801002004008210060041080100200400821004c5c0331500201c0a30a5da0040031b0020040080100200400801042004008010060040080102600400802630c4c013084a4c5c0080102e0040081702e01c1880100205c0b81701200c0b81702c6e404808628c4c048070120c40380900e0240380900e0241880701201c0480702e0c40b81702e05c03831060004038310621498c80700600c0380e62201c0180300e03c0380700600c0380f00e01c0380661e01c0380700e08129 = true := by decide +kernel
theorem c384 : R 384 8 0x201c0380100e01c013290020319380100e0140180702a0019280700a4040380100e0840380704600c03806640b019480100601991805012004048052d60041231e26a004003270020040080300600400801042004008010020040080104201c00801006004018064a4c94008070420019181700205c1080102e05c0080700605c0381702e05c0b1e500e0040025501a0040080701601c0080100e0040381300201c0332100a01402806420954008070020240480100088c0031e1e60240432063e0240380900e0240380900e0240380900e0240380902e0240b81702e05c0383100e0c40381506214c0380702a051978010020040080b0020040080b006004008012a600400801014c740080063600400801014c44018050083a955 = true := by decide +kernel
theorem c392 : R 392 8 0x1002004058010020040580101600400803006004008010160040580100200c018010260040180f00602c0081300218c0180b01605c0b35b00a0140080100a00c028030020040280300a00c008050260040180500a00c0283702e05c0280102600c0283502e05c0280501e00c018626e20240433065e0240380b03a14c0480b00e0240380900e0240380b1ba09c0480b00e0240380902e02c1b84501202c0b81702e05c0383106201c18807060f240132b006024008bd0061540032900608c008044a852c5e80900201437805002259110c7002004008010160040080100202c00801000c9c0080100202c068010020a40080100206c028010060140280c580cb40180065600c003250002c19580300200c3780264600058 = true := by decide +kernel
theorem c400 : R 400 8 0x803004d140180300600c0280300600c0180300e00c0280100608403801006050fd80700200402803012011a1801018cf40080700a00c0381501201403819002004028030120140380700e0840380661e00c0381500e01c1180700e0140780700c7320534300200c02807002024008086820140180867e0018680304a008e51b90020019e8010020040080300a0040080104200400801002004008010020041080100204c0080102a014008070060197680100200400801002004008010020040080300a004008010c6004008130020040580500205c018164fe00c0a80300602c0180b00a00c0280f00602c0133b00600c0581a66a00c058050060540280f00602c0a85300602c0180b00a00c0280f00602c0330f00ccc40382300c7321b803004cec0180300200c0580100600c0080301600c01803006054008010060040080100602c0280300a03c0080100602c0180301e0119c80300a03c0080266cc3197824395134008010160299a8010160040081300200c07803016004008010160040580b0a60040080300600405801016004008030020040980066600c0580b00e019e4 = true := by decide +kernel
theorem c408 : R 408 8 0x20240480904a0940480900e01c04809010d59aa809012019a780901200c00805012029133526a2021a780701205c0b81702e01c0b81702e05c0b86302e0593b80102e028fd34d01201c1e8086960240b83101205c0383101205c0b81701205c0b81702e05c0b27500205c0526900a00c0180500600c0180501e0140481900600c0280f008d2402803008d1c0180525cc416880300a02c112726860119d30269201401807004d040180911e0013880221200c0134700600c0180300600c0180f00600c0180700600c0188f0020099f80266c8440180325e004008030020040080300200401803014d040180501e0040080100602c0180501e0044a2cf12c9b96080301e00c0180300a0140280300603c018030060140180500600c0134500a03c0780301603c1380d01a0140133d01ccd181 = true := by decide +kernel
theorem c416 : R 416 8 0x1b480300e00c028065ae094018005043c9b38010aa01c0080100a004803165003c9b380100601c0080100a164008050020940027e26a01c008006ca0040080700e0040080700601c0082100200c0080700c740e736500e00404801012000e70b100e01c04807010d8c0380c6ba02403807012019ab8066a4d341190100e0198a80700e01c1080700e0193e80700e051763626b4d540334b048d44048066c0d79898004f6008a580700cd71ad80701201c0380900cd640435102e01c0380901201c0382100e0193c80100e02929 = true := by decide +kernel
theorem c424 : R 424 8 0x37900cddc0085500e01400803002089921dc23cddc0080300e01400859002091911da1e60040037500200400801042004008006e6001b68010020040082100200401801002001a628a4a600400373002004008010020041080100200400803002001b834a5106e40036f02cdb404801002001430c66d6004018010020140180100a00411800414479b580100601c048010020140180100a00412800410529b480315201c018045b208c0180050a01884 = true := by decide +kernel
theorem c432 : R 432 8 0x20040380100e024028006aa001480dc7020040180100600411801002014018003c8479c080100601c0085900209400805000788848006fe154008085fa01c118010047807937f00e0040485f00e094008583bc37400801002004008006fa0040037b00200c01801002004103530020040180051c7ec008006fa0040080104200401801002004103510020040316851868c00801002001bd801000d3858 = true := by decide +kernel
theorem c440 : R 440 8 0xe2c00805012004008050060041280042042400800712004008010020041080100600c00801002084008010020040080104201c008010420040180100601c102d700e01c0080100e0140138b002031c480100a00c038150020040380500601c0080704201c0382300601c0082100e0140380641ccbc0080300e0040280900a004128004183c9c38006de014018010020142c80104a0014b11f00e019c280100201401801002014018006de0142c80700201c1080700e094018070020840380500e0194a2ab002001c180100200c01801002004108010020040080104201c00801006004031fb00e01c0380100e00c0338670a01c0380c706019bd36d1521540380100e084038066ae00c0380104201c0280700ca4976 = true := by decide +kernel
theorem c448 : R 448 8 0x801002004008010020040180300e054008010020040082100e00400803002018fd80100207400803002004008010020040080100200c0380100201c00803002018fd80072600400801002004018070020040037d002004008030020040038f018d7406801000e340381504200c0629c5ae0040080072200400821002004008030020040080104200c018006b600401800534844008007060040080300600400801002004108070020040180100c68c0080104200410801002004008010060040080100200400801006004008010020040180100cd640080300ca6160801000e3c0080100600c008010020840080100201c00801006004031b9002001c680100200400801006004008010020040080100208403803002018f2 = true := by decide +kernel
theorem c456 : R 456 8 0x73600401809002094008050020140294f0007e09a3990020240080100201c028083ec371cb80900200402803002014008250008488439500e01c00371008b69b031853c3740080100200401801002004008030020040082100e00400803002018dc80d00201c04807002001bf80900a0340680c5fe0340680d0460340680064e0340680700e0540480d0187c95580500e0040480500e0144a825002008f810900e01c0080100a00c0080100a00c0080100a00c0380100e0840380704600c0380104201c0280700c7b94a = true := by decide +kernel
theorem c464 : R 464 8 0x40080273ce740080300200402803012001d28050aa0041180040c68c0080c7420040380500601c0a39f002031c980100e0140180702a024003a300a1540380100e0840380704600c0380104201c0280700c811b8801000e8400803006004008007060040080300e054008010020040082100e00400803002019298010020140180100a0240080900a15400823000808a58010060340080100a00c0080500216400825000800a539f00200402802702004003766e6011b4823004e6c0037e6f8e61cb8050a8e542a365000c016e8226c608c01329000c696a804428a80ff37073a0040180100a0240080900a154008230007f09a807002011c880100e0140180702a01c0080100a00c0080100a00c0380100e0840380704600c0380104201c0280700c7e981 = true := by decide +kernel
theorem c472 : R 472 8 0x801002004008010020041080500200402801002008a5801016004008210020040080100201410801002084058270020041082904e004008210020040080100a00c008010420141080f006019ad801002004008010160040080100208402801006004008022ee0140280100a011d380500a0140280100a02c028050020116c80500a0140080300c8440280474e014028050020140280300a014b780300a0040280a5ae014021cf006004028010aa00c00823002004008050060010b14b00200400801002004008010020040080101a00c008010020040180d00200c0080c4220040080100200c008010020040082100600c008010020040082100e0040080300201913 = true := by decide +kernel
theorem c480 : R 480 8 0x40180300603c00803016004018050060040180b00a0044a803006254008003ca01c033af12a00c00805012004008030020140180100e0840380701200c0180100c8440180300200c01803004eb400803006014002fd00600c00895002000dc803004eb40080100602c0285f00600c0085f002008a5801016004008010020040280100200400801008e9c0080101600405801000eac02802752004002dd00a02c0780254cbb40080075600400801002004008010020040081300e0040096f002004008025487ec0180275200400803002004018010160040180301600400803008b6c018045447ec0080b00200410801002004008210020140080101600400829002014008210020040080100a004008010420141080f0060198c = true := by decide +kernel
theorem c488 : R 488 8 0xed401801002004008050020040280100a0045e135002004008010020040580100200c0080100202c018010020040080b00201400801002004012530060140280300a0140180501e011d98050060140780300a06c01805008e99b4805012064018025ca00c0280b010aa9763b300600cb7809006004810b10060040080300200c0080301600c0180300200c2a80100200c0580300a03c0080100200c0536700601407801000b8c022a863200c018010060040180100602c0180516e00401803006009d680276200c008031e0c040180501e0017d804440b01d8809006004038010022cc0280043c3cc0181b00600c0180500601401803006009d680300a00c0280301a0317f80502a03c0280c75e00c1082101a03160 = true := by decide +kernel
theorem c496 : R 496 8 0x40080100202c008010020040080b002004003bb00200400801002004018010020040080247a00c013b700200c0580100200c00803016004008010020040180300200c0136f00a29913801006009dc80100600c0180301600c013b7006004008010020040180500600c0136d00a2f129803002004018010060040180b00200c0180100602c008010060040080100602c0380300a03c0080100e014032c1006004008010060040180b00200c00803016004008030060040080301601c0280100e00c018044d200400801002004008010020040080b00e004008010020040081300201c0180300a0140323d0060040080300200c0180100602c003b50060040180b0020040180b006014078010020040180a6d600c0280f00200173804448cb9da809002004028010020140080500088884 = true := by decide +kernel
theorem c504 : R 504 8 0x80300600c013c500200c0580300600c008030aa00c0180100600c0080100602c008030060040180b0020040180a6f200c0280f000cb182822458e740180278a0040180300200c0280f0060040180b004f0c0180100615400801006029bb80300a03c0032a606089152d678601401801002014378a6162004058010160040580a7820040080100200405803004ee40080b0020040080b002004018030020040080101600c0080b002001ba80301e001642ae7660040580a78200400801002004018030020040080100a02c0780100202c0080077e00c013bd002001b980301e001632ac606004003bf00200400801002004008030020040080314c5840180277a00c0080300600c0180b00600c018006e201453177002001dd801002004008010160040080100600400801002008c6 = true := by decide +kernel
theorem c512 : R 512 8 0xf2c0080500e17c0280100e01400800460424018010aa0040280712a0140080700a0040022e26a004058010020040080100600c008010020040180f0020040080b002001be80301e00c0080079200c141a3004ad16b801000f240080100200400801002004018010020041080100600c002b239e004008010020040080100202c008030060040080100202c00803002004008003f60040180300200c0180101600c018010160040180500200400803014dec0280078e0040123d0020040080100200405801000f1c0080100200c0080100208400803006001581fb0020040080078e00042 = true := by decide +kernel
theorem c520 : R 520 8 0x2004008010020040080101600400801016004008010020040080102600403803006014028064a600c0180100200c00803002004013bb00600c0280f00200c00803016001da80300200c0580100200c0538b00601407801000bc4022346b60040d8010020040080b00206c0080100a00c0080100202c0080100200c0180100206c008007120140e8030020017780301602c0180d038dc40080100206c00801016004008030020040080b0060040080100a004008010047ec018030060040080300200c0180100602c0180276e0140180300a03c008030160040180b00600c0180100615400801006029c380300a03c008005da0115c3df00606c0180300600c058030160140180501e00c0580300600c0580276e0140180501e00c2a80301600c0581b04e0140638500a03c0e83b00602c06829018bac0681d018ada2680101600400801002004018030020040080b002004008030020040080b002001c180301e00c008005de00c0580b0060318180300200c018010020040180b0060140a80100200c013ad004dfc0180502a00400306796004018550108c955 = true := by decide +kernel
theorem c528 : R 528 8 0x2004008010020040080100200400801000e3c00801000f4c0080300600c0080100e01c0623d0020017780100200400803002004008010020040080100208400803006004031fb002001e980100200400803002004008010020040080104200400803006004031fb00200400801002004008010020040580100202c0080100200c038010020040080100208400803006004032ab0020040e80100200c00801002004008010020040080300e0040080100200c00806422001e88010020040080b0020040980100601c0080100202c0080102600401801002001e6801000e340134501a00c0380b0060315d345002004003cf002004008030020040080300600400803002010c6801000f3400801002004008030020040080100200403803002018d1 = true := by decide +kernel
theorem c536 : R 536 8 0x1002001ea8010020040580100200405801002004058030020040080b002014008010020040125300600c018030060040180303600c0180301600c01803004ef40180501e00401803004ea1ca803008d1c0031c5e61515e30300200400801002004008010020040080104200401803002018c680d0060040380900a01c018010020240280301a0040680c75e0340280d046034008030360340280700602c068010520340280d0188e9ad8090020140280512a01400801002010798010020040081b00600c0d80100202c0080b002004008030060a4008010160040039300603c01801000f440180b01600c0631900202c008010020040080b00200401803002004008010020040180100200405801000e440180f006004003cf00602c05803010cbc0080b0020040080100200c018010020040580100200401801002001c780301e00c008007a600c1082100603160 = true := by decide +kernel
theorem c544 : R 544 8 0xe6c0080100a004008047ba001ed8050aa00402800498581da80300200c048010020140080100a00402800494529ee8090020140080100a00400805000920843db00200c00801002004008050120192310900600c0080100a00c048010020140080100a004028004845dc0080100a00c0080100201400805000900848027b20040080d00a00c013d7002009ea80100a00c0180b002001e13bf00e011d9823006004003b0754e5c0234904600c5e8012a4bd4022451788f9d93d70020940080100a00c008050008f079 = true := by decide +kernel
theorem c552 : R 552 8 0x801000f840080100200c0080100202c0080100201c00801002004008010420040180300201929803002004018010060040180b00201c01801006054008010060040080100602c0380300a03c0080100e014032c10060040080300600c00803016004038030020040080100200c0580700a004038030060111e801002004008010020040080101601c0080100200400801026004038030060140280644e0040180b00200c0180100602c01801006009ef80300a03c0080300200c058027b200c008030aa00400803014e7c0180501e004002f9008959c3803002004018010020040180b006014078010060040180b004ed40180100615400801006029ce80300a03c0080057e0112a3190060040080300200400803014e6c0180501e0040080100602c0180501e00400803016009ee80300200c788005ee011293030020040180300200c0080b00200c0080b002004018030060140d8027b600c013990089411e = true := by decide +kernel
theorem c560 : R 560 8 0x40080100200400801002004018010020040080100208400803006004031cf0060040080300200c0180100602c008030060040180b006004008030160240180501e004008010060040080900a0217680100602c0080300600c0180100602c00803004f7c0180300600c0080b002004018010160040080300600c0180274a0112f31900600401803012004008050020040280100a0012e14b00200c0580100600c0080301600c0180100602c008030060040180b0020040180b01200c0280f0020040180300200404805010cbc00803016004018030060040180b00200c013df00600c018010060040580100200c018027c600c013a30089696080300200c018010060240080100a001f1805002014002582ee004058010020040080b00202c0080103600c0180b03609c008010160040080b002004018030160040080b002001d080301e00c008007c200c0580b01a031ef = true := by decide +kernel
theorem c568 : R 568 8 0x100e00c003ef01a0340380300201c0580300201c0380300e03c0180500200c0080700c899f780100e024048030060085880700a009f680d00e0140180702a0140180700e0140380f0060140080300201c0332044cfb40180701202402803004c786380700a009f580d00e0140180701e01c028030120240380700e01c1080700e01c0381444cfac01807012014023e9002008638067ce0340380700e01c0380700a0140380623cf9c03809010f9037 = true := by decide +kernel
theorem c576 : R 576 8 0xfe400807006008373f900e01c018020dcfdc033f500201c01801002008633f500201c018020dcfcc0180100600400802134fcc0180701200c00802134fc401807006008373f100201c008030060084d = true := by decide +kernel
theorem c584 : R 584 8 0x100a01c028070060084280700e00c0080300200c0080700e00c0380f0060140080300201c031b87fa004018090060040109b00e01c03805000ff40080d01e0140080701601c0180300e01c0180701e00c02801006004038064d20040080701200c010847f6004048030060084280700e01c003fb00e0340380300601c0380300e03c0180500200c0080700c794038090060082c = true := by decide +kernel
theorem c592 : R 592 8 0x409006001fa803001011fc40280200c013ff0a8fb9f68027d603c0180500200c002547cc8f2038010120240180300426c0380500e00c0080701601c018010060040380700601c0780300a0040180100e01908405002024018050060084d4030120140105880200c0480100600402222160ffc03801008f903780d006001fc8030020340680d0060340a80d01a0040280101a0340681b01a030fd = true := by decide +kernel
theorem c600 : R 600 8 0x822004018070060004241100e01c018070042140380d00e00a0780d01a01c0380300e0540480700601c0380f00a0040180100e018e322681e00c0380901201c0180238831c0040880e00401801011034018030043cc068070060040380a8120340380300201c0580881600c0180700e00c0380f0060140080300201c0327f0060040480900600c0109b0020340180100600842 = true := by decide +kernel
theorem c608 : R 608 8 0x100600c2582c82a089f62d504431a0a80501a014038050062385880300600c0380500600c0282f00a0b40282300904c062d300a088d180500904c0280100200c0280300a0240e80300a00c0380501203c0180500a00c0280444d0442a40f046010e408501a00c004110060040680d01a00c0680f01a0340680700e02c028010060040680c4220240380700a00c0180013601c03807006004018010060040380700601c0780300a0040180100e018e7 = true := by decide +kernel
theorem c616 : R 616 8 0x100a0121480500a29c0280500a014028050320140280511a0240480501200c0242700a094028050089fc0380684a29c0280500e0240280703201c4680500e01c0380701201c0380702a01c03226846234028170120140b80502e05c0b81702e0240b81702e5340b8163720040184b0590820e3ee5f63c0634210060340241f00a004470b100e00c0141d0060340d80301a01c03803006024038030160140280700e01c03418421074018070060140441b001058638090110620b80900e0240380900e0240380900e0240380900e0240b80902e05c0381700e0640380701e01955 = true := by decide +kernel
theorem c624 : R 624 8 0x201c0343312e0140180700a0140381900e1f40280700e01c0480700e01c0580500e01c038064a600c0180300600c0187d00600c028a300a0b4024310090a1802dd00a2d8e78050090c40080100a29c02805006004028050120740180500a014018050110bc018051be01c028044fe01c068090fa01c0380d14629c1680c84a0317f80c85a0345b18d00e01a1689701a004008070060340280d03a00c0487d00601c0381900e0140180500c89c3e8a320e0b2112fc8562d85842b0121f40181700a00c0b80102e05c0b81702e5340b8050060140b1b900a0640280700a0240280900a0640242900a01a128050120140c80900a06211805012014048050320240c80700e08c0c809032061a2 = true := by decide +kernel
theorem c632 : R 632 8 0x100200c2543f05a089f92e704431a1f80301a0140380300026c5084b0590f21b40e5c23c05843d12e0321d80500e2384d80701a0245080700e00c068a312e0b4064330190e4062df01a2d8d180700d0e44b80d00200c0380301a0140681d0060240380300e01c0780500a00c0280644e01c0380500d0dc0380c8660140680700e25c0280700e01c0580500a01c0382300e01a0c23c86e25c0387d00a0221a8010490586e = true := by decide +kernel
theorem c640 : R 640 8 0x11240687d00e0144708500601c0089700e0084287d0960b4113f860d11c110b088e0343e80700a2384280300d0ac038040dd10c0080100621a22861044fd9828221e510c008030960b2208227e8c0c110dc8820040080500a24842 = true := by decide +kernel
theorem c648 : R 648 8 0x20340180301a05c0180304600c0680c85a0340680d01a0340e80d0120340680c3f600400897008162268030020140380300026c02804896014008010060040180100200c0080700a00c0480f006014018030020010880100200c2582c89a089fe2f1044374018010060040180300e00c0080300a0bc0282d00a08c0244b018bbc028223ca014018050081645084b05a08a084485d208858 = true := by decide +kernel
theorem c656 : R 656 8 0x8a6014068090061f44b09a8a20044b8970001ba2780101a014038050022385880112e0240005901a00c0180d02e00c0180d0060340643901a0340680d01a03c0280501a030f28010020044b8020de00c0780300600c0180300a00c0280f03200c018030060140180501e00c018030360140241300a0640180901a0140780301200c0934500229816 = true := by decide +kernel
theorem c664 : R 664 8 0x859019174018048b601411805002150794550060340280700a0042a0b08ba00c0380500e0140088e16116c0180700623c048001361640180300a01c028010a82c40080100600c0680500a2485845900600c2c45700600a2080d00600c0243c8610820a4530aa0242a80300a0142a451349139298048aa024068090062584d = true := by decide +kernel
theorem c672 : R 672 8 0x40046700200c174648b208a042f90443cc008030960b22a82280cafc110c700600425463059172022f704431a3180300e00c028090120005880100212a3082c8b608a0182218d184008070120044a0850060040184a8be0b4114005ea0886e45f006014038030020104d = true := by decide +kernel
theorem c680 : R 680 8 0x4028048ee014008010020140280300a0140481d0060140280300e014048190060140080500894a3a8028e645c968610c2089928221b91cc019491060e238824646090634670020040082f0ad1bc3082281a088798028ca00c0380300201403805002150798008ce0040080105e15a3646b04502c111090065b23280300e004018008d6014038050021509a80100203c008010020023480100202c008010020040080100204c008010060240080100269929 = true := by decide +kernel
theorem c688 : R 688 8 0x4048050060240780900d1ec0280301203c048030120140447900a00c0480f00e014028550120240280900a0396080900a00c0480f01201c0280301203c0480d00a0223b8050060240780701a02404801012024028090060495547d0020040047500215a3f861044cb41182223d1f4008d70011cc008830711ec1132b0460888f47b006004014710060084d80300600a398030060140180300a45c028390091e402822650c6c0282239e014024790020040480500a00c0080500a0240e8030091c4028050060140280903200cb580300a0113f80500a0140280700a014049170120e404823018c9c04477012088d1 = true := by decide +kernel
theorem c696 : R 696 8 0x80300600c0148700a00c0180300a00c0147500a15c0248900a184028226f0dd40282244e00c0148700600c0180500600a398050960141680490a014113766e6014111e500a01242805002004008050060040281301201402805012014044710b2010f280300600c0280300600c0180300a0bc0248300a0b4028226d45c40282239e01402483002024028050060140481d006014028050060140280901e00c028050060140223d00600c2582c902089b282304431a4080d00a01c0280700826c02805352004028050ee0040280500a0240180300a010b0 = true := by decide +kernel
theorem c704 : R 704 8 0x200c018030060040180500600c0180505e014168049220141138a2fa014111e500a0140280300a00c0380500a004028030120bc0482d01208c0638901123c048224220040080900a00c008090060040080500a00c028050120640280300a010e780300600c0280300600c0180505e01246805046014113802e6014111b900a01246801002004008050060040480501200c028030060142c804372014028050fa014028030120bc0482d012089bf37d01122c048223460140248b00a0240280903a00c0280500a0243e805012064018050b2004028043f60140280300a024028050060140a80500201402808856014048190060140280100a01113 = true := by decide +kernel
theorem c712 : R 712 8 0x2014008290020040280900a0140280501201c0480500a0240e80500a01c0480500a0040223d0092740280500a0240380900a0241249b00a014048050120140482300a0340642d011254028088ee0340681d03602404492632014008049320240180500a0240180100a0040080300625c0480500a004021e50120240180901201c0280892e0240280d01201c1e80501202400809012020f2809011254048090060240280501201c1e8050120140480700201c04809010794028049260140180300a014018050120740180300a00c038050120640180500201108805009244008050060040280300a014018050060140280901e00c028050060140221100a012478050020040080500a00c018050120740180500a00c03805012064018050060140080500a0114a = true := by decide +kernel
theorem c720 : R 720 8 0x100a0140280700a00c0482f0120b4044a3018e3c0449f012088c680901128c0480500a02404805012064048050120240380900a01402815002000fd80300600c0180300601c0280300a0bc0282d00a08c024a1018e340282239e014024a100a0040080500a00c0280300a0140180700a0240780300a014018050088440480900e094048050120140680900a0224f80900e08c0280901a0040e80900a0240422700a0124b80500a004028050120140481d00a00c038050120640180500a004028044220140249f00a0140080100a00c0280903a00c0280500601c028090320140280100a0111380500a0241280500a0140280900201c0480500a0240280300e014048190060140280100a01129 = true := by decide +kernel
theorem c728 : R 728 8 0x8090112b40480900e024048070120240383d00a0240480700e022548050fa0240480844d2ac008030b2012548050002c40280494e0140280300a0240e8030060140280500a0140280903200c2c8030087ec02805002014018050060040280300e014048190060140280100a010dc80900a0140380500e014028030120bc044a501208c063930112740482239e00c0280300600c0180505e01416805046011c88089320141118d0020040481300e00c008010020040480314e0240280703a0240080300a00c011fb00a0140380500a00c0482f0120b404823018e0c04497012088c6 = true := by decide +kernel
theorem c736 : R 736 8 0x80500a0242c80500a0140481d00a014024b70112d40480500a014048230060142a80300a011298050092bc008050120140280900a0140481d00a0140280300a014048190060142a80300a011298050092dc0080101201402803002014048190060140280501206402805006014a780300a011294b500a0140380500a0142c809010374028050121640280100a0140280900a02402805012014028050060140280903200c028550060140227f00a0040080100a02400805026014028050120140480500a0240e80500a0140280300a024028590089fc024b300a0140280900a024028090b12c40248d00a024024850120140481d029204024310112b4028088f10525585500a024044a668a00c04807012024038050112bc048090120140280901201c1e8050121640280901202113 = true := by decide +kernel
theorem c744 : R 744 8 0x40280300600a6080300a00c0180300a0bc024bf0092cc0282273c65c028223ca00c01803006014018030060141780505a01257805044e70ca8050446e40180300600c028030060141780497a0141680496ce68c980504468c0280497a0140280900a0140280500a06402805012024048050060140780504a0040022700600c018070952ec164b5044e64110f29760040180700a0240085904a0086e80300600c0180300a00c0180300600c0282f0092e40282d00a089cb18f00a088fd8050092e4028050060140180500a0140280300a0140480f0060140280300a010fd = true := by decide +kernel
theorem c752 : R 752 8 0x20140280100a00c02805002014028090060140180700a0241b80300e014008050088440180298201c01803006024178569a2184113a504452c0280100a02402805012014024bf002024028050060140a8050020240280100a0140180500a0241180300a15401805008c0c01803005304038030060241785699d334113a304452c0480500a024b68050092fc0080900a0140180502a014028010260226680100a0140280904600c02855006014022d7002004004c50020040081301204a65801002002528010020040980900204c008010260226480100204c004c700a00c0430300a024018090060140280300601c028070060244380898a0241180c7420226180904489c028049860140080500a024028090020140280300a0540280300e0140482300601c0280100a01134 = true := by decide +kernel
theorem c760 : R 760 8 0x200c0180300600c018029ba00c0180300600c0080100a25c00803015348e78030053740180300603c018010020143e80100602c4616100a0640280700a0240280900a0126d80500d35c0280900a0640480503134c0280900a0240280900e02c04806830b5c028049b6014028a700a0140280500a0140c80511a0240480100a02c048030093640041647a01c034d714e0140280900a01c0c88d00a0040380900201c0580900e01a6a1e49a62340280900a0140b80102e024008170160240b8173485dc028030060140280501200c0280f0060140280500a00c0180501200c0480500a0240480500a1540227f00a00c0180500a01404803006014028050060340480301203402809012014028050020111e = true := by decide +kernel
theorem c768 : R 768 8 0x100603c018030060140180500600c0180f00a00c028030053740180500938c0280301603a7080883a00c0580b0120226d30300a012718030060140180300600c0180501200c0180b00a01402803002014024d84220040080b01538400801002004008010060040080100200400801006004008010020040580500202c0080101600c00804834c640181b00600c018050060140180300600a6e80300a00c0280301a03401813016014064df0060a40d82701a0326b2d700600c0180f00600c0780300600c0180300600c078010020044b80100602c531fb00e01a6f89700600c0280900600c0180301200c0380900e00c05805006004038069a889c0180f00600c0a80300600c048150060140180301e00c0181b0060140181500600c0480500a00c0480700602c058090120618c80300600c0180300600c0a80300601400801002010a5 = true := by decide +kernel
theorem c776 : R 776 8 0x100e01a74897002004018010060040080300201c0380300e03c0180500600c0080042200c0d80300600c0180300a00c0281b06e00c018030060140180516e00c0680c85a0140d81d15a0340680503606c068029ccc640180100602c02801006014008030020040180112e00c0280f00600c001cf002002738010020040080100204c008010020040081900e00c011a30020040180300600c008050020040180300a014008042c20040087d14200c5180307200a6e80275a00a728a716c584018029ca00c0280300a03c008030060143e80300a03c0180500a000dc8030060040180300600c0180100602c008030060121580300a03c0180300a000fd = true := by decide +kernel
theorem c784 : R 784 8 0x100600c0080300600c0180100602c008030060140080300a00c0280f00200c0180100a0011e80100600c008010060040180300600c018051460127980505a012713b07560145b21100a012798010060040180100a0040180100a0140180901e00c0280300e004001fb00603c0180300600c018050060140781900600c0180301e0140180501e03c04804862014078189e200c0442100a3c4018090053b1a280300603c094f100600c0180300a00c0280300600c0180300a00c0280300600c078050060140180883e0140182100a0227731900200276801002004008130020040180300600a7580100a00c001a30020040180b00a0040080100200c018a700a01400897006000c68070020140080500201c0380700200c068a312e0b4064df0193a4063af01a2d8fd = true := by decide +kernel
theorem c792 : R 792 8 0x100a0127d80500200c02805006014028090ee00c008002c200c0780e9f200c0180300600c0280300a03c0c8030060240180501e0640180301e0140248500a0640147a8820142a80301200c0934500600a7b80300200c008030160040080300a00c02805006000c680100202c008010020040080300200c0184b0060b4014f700608c013bb00a088fd80300200c008030060040180300200c0580100600c0080300e00c0280f002004008010060192980301e00c0180300600c0280300a03c0c80300600c0180f00a00c0280f00600c0180f00a0124180503200c0443f00a03c01809006049ad8050093d40080300200c0080500200c0080500a00c0480f00601401803002000fd80100600c0080300200c0180300600c0282f0093d40282d00a089da1a900a088fd = true := by decide +kernel
theorem c800 : R 800 8 0x40180100600401803006284018010060141780505a01411804a04f29e48050447ec02804a0600401801006004028010060043e8050060240780300a00c018010007ec0180f00600c018030060140180501e0628080300600c0180f00a00c0280f03200c014e500a0124580503200c0444700a15409809006049b88050060040280900a00c008050160140080300225c0280301203c0180500600c0080044e00c01803006004018030060040180b00200c018050060140180501e0040180100a0111380301e03a7f80300600c018150060140180f00a00c0580f00600c018150060140180f00a00c0780300603c028049120140c8028fd11402803012009d980100202c0080100600c008010160040980100600a7e80100202c0180290d1f22180e9fe03a7c80f044f11e0823044bb4018029fa0040180100600c0080300635c0284b00a0b4024fb00a089e13bf00a08908 = true := by decide +kernel
theorem c808 : R 808 8 0x202404507012004008010060240180301201c1e80501201403809012004048090320240480501e0213f80900202403805006004048050060340480700a014045050120240080501a0240081244e0140250500a0040080100a00c0280903a00c0280300e0140280903200c028050020140223d00204c0080100200400801026084018050020040080100204c00803002004004e70020840080300924c0181d0160240630300603c0180300600c018050060140780300602c018030053dc028050160140780f00600c07805009244028190060222680501e00c04803024e1c0181b00600c018030060240180501e0dc0180300600c018090060140780300600c0d80500923c0281d0060240680b00a03c07809012049b880300200c0d80500200c028010060040080300200c0280500600c0080039e00400803016014008010020040180300600c0480500600400805006000e7 = true := by decide +kernel
theorem c816 : R 816 8 0x809011424048030060140180500600c028030120140280700600c0480901c7940180f00600c018030060140180501e0640180300600c0280300a03c0180300606c0280493e014078190120340281b0260240181268a0140180300a0140482500600c0280500600c0280493e0340280501208c0180301a0140480501a0040280500a0396b80300600c0a80300a00c0d80501e0640180301e00c0181b00a0140280f00600c0181b00a0124e80503200c0480d00a03c09809006049ad80500a0140280900a0240280f0120140280506e0240449b0120f40280900a01c0b8090320840480500e0140a80900cbb40080b002004008010020040080503200c008010020040080100a00c008010160040049900603c008010020140581300600c0932f00603c0180300600c018050060140781900600c0180300a00c0280f00600c0181b00a0124b80503200c0480d00a03c09809006049a2805032014028050120140481907a0240280500a024028090320140480500e034048190420240281b00e0140a80900d41981 = true := by decide +kernel
theorem c824 : R 824 8 0x200c0180300600c0180700a00c0282f00a0b40251100943c063cd00a088e78050094440280500a0140280500a0140280500a014048070060140580500e0140280e44e0140280500a0140180500a0140280300a0140250f01a0140280904600c0480d00a0340180500a0393f80500943c028050020140280300a00c0280500a00c0380501203c028050060140221100a0040180100a0140280501201c0080900a00c0480100a0040180100e0140180901e00c02803006004002ab00a0041480100200c0280500a014048070120140180901e0140080300e01404805006004002530094340280500a024038090260140480f00a0140280900a0240980501203c028090193a404804942022848050120740680d01e01404813024e1c0280100942c00805002004028010020040189700a02400803002000dc = true := by decide +kernel
theorem c832 : R 832 8 0x80300200c0080300200c038030060040180505e01416804a2e0128a80c7a60141121100a0128b80500600c0280500600c0180300a00c0380900600c058050060140280e42202400803002024028010060040680900a0228a80900601c0a80501200c02801012014028050020013f80500912c0280500200c008010060040080300201c0280301203c0180500600c0080044e0140251500a0040080300200c008010060040380100a00c0480f0060140180300200113801006014018030060040380300601c0180100601417804a2601411804a1a031e88050448f40180300600c0280300200c0282f00a0b40282300942c043cf00a088dc801002024018010020140280300a25c0280900600c02801006010d1 = true := by decide +kernel
theorem c840 : R 840 8 0x80500947c008050060140180100a0140180512e00c02834a3a0140480500a014072110120040480700a00c04801012014028030120240380500a0228d8090aa0128c8090020491e80500946c00801012014028030020140481d0060140280500601402805012064018050b200c028044fd4640180d00a01c0180500223863801026004008010020040081304200c028010020040081300603c0a803002004004ed0060540080300929c018550020222731900a014018010060040080300201c0280301203c0180500600c0080037200400801016004008010160140581d0020040580100202c0080094a00c07801002004028130060040051300a00c07803004c640181500600c018050060140180300600c0a80300a00c0280300e034028030260140451700604c0780700608160 = true := by decide +kernel
theorem c848 : R 848 8 0x8030060140280501200c0180300a0125b80300a0140480500a0140480500a014048230060142a80300a0140281a5ae00c0180302a00c0280301e014078190b200c0180f00600a9280500a0140780f00600c078050092cc028190060222c8050aa00c04803024dc40280500a0140c80900a0240c83d0120f40280500a064048089620241e805012014034570120140780900a01c0280900cc0c0180f00600c018030060140180501e0640180300600c078050060140780f00600c078050092bc028190060222a8050aa00c04803024d6c0281900a0140280900a0240c83d01201402805032024028090320640480500d14c0451f00a0240252300e0140a80900d4818c80300548c0080100600c0180300600401805036004018030061f40180501e0040180506a004038004fe024045210020040380301203c0480300200c0480707a0140480701200c3e808a3a014048090320240480501e0216b80500201404805006004028050120140180501e0125580501147c01805006014074510060042a80300a02155 = true := by decide +kernel
theorem c856 : R 856 8 0x20140280500a0140180500a01402804a5a0240280500a0140180500a014048230060140280300a0140d29500a0129680500a00c0280300a0140280901e014028050060140280300a010f280500200c0080500a0140280900a004048050060240080500a0040180100a0140180901e00c02803006004002c100a0040180500a0140280900a0240280301203c0280500200c028050120140180100089c0252b00a0140280900a0240980501203c0280500a024024fb01204c0280901e014048049e6024024b90114a40280935117c0480f00a0240981273a02404529006014018050060240180500602402804a4e00c01809012038e780300600c0780300600c0280300a03c0c80300600c0180f00a0125b80501e0640180301e0140180501e0540445d00a3c401809006049ad80300600c0180300a5c40180300603c0180300603c048050060142a80300600c0280296a0122d80300600155 = true := by decide +kernel
theorem c864 : R 864 8 0x2014024f500a024008050060240080500200c0080500200c0080500a00c0480f006014018030020013f8050094e40080300200c008050020140180901e00c028010060040280300600400210a6e0140280500a014018030060206e8010060140180300200c00802a6a00c0180300601417804a5601299805044f60e08050448f40180300600c0180300a00c0180300a0bc025310094b40282c7ac6fc028223ca0140253100a0140280500a0140280900a00c0280b00a0140280504a014028143f60040080100200400801002014008030060bc0183900608c013d50054bc048223f600c0152f0060140080300a03c008030060140080300a00c0280f00200c0180100a00113 = true := by decide +kernel
theorem c872 : R 872 8 0x80300600c0a80300a00c0780501e0640180301e00c0a80300a0129980301602c0180301e014024bf00a064018088ca0140180b012009ad80301e00c0180300a00c0280300600c078050060140180302a00c02804a7a00c0580f01118c02803016024018125ae00c008030020040180300a03c0080300200c0553b00200c2a80297600c0280f0011840080100a0113f80100600c0080300600c0180100200c0180300a0bc0253d0094e40282c7b870c0282244e0140253d00600c0280300600c0180300a0240180301601402805006014028143f6004018030060042553aa6e0b4113db0444229d80300202400805002014010c700a0040180100a0040180100a014025390114dc0080900a00c0280500a00c0480f006014018030020014a = true := by decide +kernel
theorem c880 : R 880 8 0x40280500a0740280900a06404805016064048050160642980500a064048089960241e805012014034690120140481900a01c0280900d511b880100a04c02805012014048190020040281300a0140280100a02c024c701200c0080501669c018010060215580100200405801016004058010160040080b00a0040580100202c00801016004004c500603c0080100201409803002002a180503200c0180270e00c0180100a00c0180300600c0180300e00c0080300a21c0254300a08c02541018f84028224a60140254100a0040180100a024008050060040280b00200c0080700a00c0480f006014018030020013f80301e00c018030060540180b00a00c0d80500602c0780300603c018030160140280500602c01803036014024c300a0640180d01a0140781301200c093c90060040180300200c018070060040180b00200c0080300e00c0280f002004008010060191e80100202c00801002004008010020829a80098119c019550054fc0152500608c013df04608929 = true := by decide +kernel
theorem c888 : R 888 8 0x100a0040180100a024008050060040280b00a00400803002004028050060240780300a00c018010009fc018150060140180f00a00c0180f00600c0a80300a00c0780500603c0180300a0140180b0160240380500602c04803024c0c0080301600c0180100602c01802a7e0040180b00600c0080301600c008030155240080300533c0180501e002368010020140232f00600c0080700200417856a9151c113e304447c0480100a00c0480f0020140480100a00c00805016012a380100200c0080500a00c0480f00601401803002001608010020040a80100200409805026064008130020040a8010020040980500204c008010260040081300a04c0780100201401803004d140180301e0040180301600c0180500200c0580100600c0d80300600c0080300204c00801006014014cd0091ac01803000c0c0180100a02c0480500a0140480300a03c0080900a0140280100a004098030020140180500a0240280300a01160 = true := by decide +kernel
theorem c896 : R 896 3 0x201402801006004028050060040080300201c0280301203c0180500600c008003f600c0780300600c0280300a00c0180f00600c0a80300a00c0780500603c0180300a00c028030160240380500602c04803024c640180100600c0180100600c0153f00200c058030060040180b00200c05803006004018029a200c0280f0011bc0080100a0118c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))) (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160)))) (appendSafe (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))) (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (cs c216)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c224) (appendSafe (cs c232) (cs c240))) (appendSafe (appendSafe (cs c248) (cs c256)) (appendSafe (cs c264) (cs c272)))) (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (appendSafe (cs c304) (cs c312)) (appendSafe (cs c320) (cs c328))))) (appendSafe (appendSafe (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))) (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (cs c384)))) (appendSafe (appendSafe (cs c392) (appendSafe (cs c400) (cs c408))) (appendSafe (appendSafe (cs c416) (cs c424)) (appendSafe (cs c432) (cs c440))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c448) (appendSafe (cs c456) (cs c464))) (appendSafe (appendSafe (cs c472) (cs c480)) (appendSafe (cs c488) (cs c496)))) (appendSafe (appendSafe (cs c504) (appendSafe (cs c512) (cs c520))) (appendSafe (appendSafe (cs c528) (cs c536)) (appendSafe (cs c544) (cs c552))))) (appendSafe (appendSafe (appendSafe (cs c560) (appendSafe (cs c568) (cs c576))) (appendSafe (appendSafe (cs c584) (cs c592)) (appendSafe (cs c600) (cs c608)))) (appendSafe (appendSafe (cs c616) (appendSafe (cs c624) (cs c632))) (appendSafe (appendSafe (cs c640) (cs c648)) (appendSafe (cs c656) (cs c664)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c672) (appendSafe (cs c680) (cs c688))) (appendSafe (appendSafe (cs c696) (cs c704)) (appendSafe (cs c712) (cs c720)))) (appendSafe (appendSafe (cs c728) (appendSafe (cs c736) (cs c744))) (appendSafe (appendSafe (cs c752) (cs c760)) (appendSafe (cs c768) (cs c776))))) (appendSafe (appendSafe (appendSafe (cs c784) (appendSafe (cs c792) (cs c800))) (appendSafe (appendSafe (cs c808) (cs c816)) (appendSafe (cs c824) (cs c832)))) (appendSafe (appendSafe (appendSafe (cs c840) (cs c848)) (appendSafe (cs c856) (cs c864))) (appendSafe (appendSafe (cs c872) (cs c880)) (appendSafe (cs c888) (cs c896))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 8 0x1282480300a0340380300a0340380300a044078110220440181101e0140881002e0440680d0120440680c554118228070020002180700e004008110220340f8070060342180102202c0880d03e0440181101600408811002044058010220400a811022041c380700c1001f80701a02c0380b01a01c0680701a01c0680701a02c0380b01a01c0680701a01c0880b02202c0681101a0440881101a0340f81e0120340f80d01a07c0f42100e0181e03b00e0340380d03e01c1880d00e0340380d00e0340380d03e01c3980d00e0340381100e0340f8070e6044088110220341481f04e0340681f03c0e40680d04207c0681f01a07c0681e9a201c0303606a01c0680701a07c0382101a07c0303301a01c0680701a01c0682900e0840681f00e1cc0680702201c0883f0220fc0681f0200c40881101a0a40f87501a0a40681f03c0bc0680d03a07a7302c0540a01302503e0c40f02303c0840f01f03e1cc0f87303e1c80e8720340600b01503e1d00493303e0780901001e0798180700c0300580701a03c0380f01a01c0680701a01c0680701a03c0380f01a01c0680701a01c0880f02203c068110220440681101a07c0f00301a0340f81e010fd40380600c0140380d00e0340380d00e0340380d00e0340380d00e0340380d00e034038110220440880d0220340f80d01a07c0f00301a0340681f03c001e4 = true := by decide +kernel
theorem c8 : R 8 8 0x1002004058010020040080100202c01803016004008010020040580101602c1380100200c018010020040580101600400803002004058010160040081f00603c018010260041f80301e00c2180301939c0380700c1c03780700e0340f80700e0183606b00e0340580d0020002b80100201c0580100e0181180700a0196080700c1a40380d00e0040683f00201c0580501a06c0380700c1983280101a02c0080701a034008010020002680100e02c0080700c0cc0380500ce740380700c1883080700e0340f8070060342180100e02c0380d03e01c038060bc1740180d0160040380d002004018000860040380b00201c0302100e014033df00e01c038010020340380101a02c008070160340380d00e01c068010020040080100e02c0080700c07c0380500cb582d05900015c0680700204406807022044058110220040880b0060340681102006c0880d01a04406809020aa82a05300e0040080700e0040081101a07c0381102202c0880102202c00811020064088110209482804f00e0040004d00e01c008010220340380101a0a4008110160140684f0220040880b00204406811002044058010220401881100a041b8 = true := by decide +kernel
theorem c16 : R 16 8 0x4d80300600c0180300600c0181101a07c0180302201c02805002044088030020441f81102094c0380613025c0380d00e0340380d00e0340c80701e0340380d00e0340380d00e0340c80701e034088110220340880d0320440780d03e0780180d01a07c0f83b01a0640681f03c2423c821040250498210520841482103e08414821052084148210360841f8210520fc2183f0520a43a81e1220a40d81e000bb4038070020040080101a01c068070020340580100e02c0680701a01c0080100201c0580100e0181680700a0196080702207c0380d00e0040680b00201c0580d00e0340380700c2240080100e02c0380701a01c068070020340580100e02c0680701a01c0080100201c0580100e0181580700a01a3108e11a01c0680701a02c0380b01a01c0680611421c0380d00e034058070141b41380d00c19c068060be0340305b0141540580c0a01282380d0141041380d0160340603c06c0a40600d01a0340e0069cc2284408700e01c008000d60283205d01a03403084106004008000b202c0004901820403873002034058000fe02c0607c0f41e4060760e81cc0003f0160001d03404c02c020048c601c0380d00e0040680b00201c0580d00e0340380700e01c008010020040080100201c0580100e0181280700a0196b = true := by decide +kernel
theorem c24 : R 24 8 0x203c1d80f02a03c0c80f03203c070bb01e0540783b03203c1d81901e0ec0a80f03203c0c80e1300340c81a1620e8552ed00600c0780e17600c0780f00600c0780500603c0280301e00c0780300603c0180f01e0ec0180300a00c0280300600c028190060140180302a0085c8050320105b80503200c0580e168258058050042bc070a8a5200c0181500600c018030060540180f00a00c0280300600c018030060540180f00a00c0280300603c0a8050060140180d01a0140183f02a3ec0281901213c0281900604c070b28c60140281900a0640280500a024048090320140780900a0140280500a024048090320140780900a0140287301203c0c80900a06408811012064028430120105681814a0240c8090311e4108201602bc108290420a47d8210a607c108290420a41082915a0842981b0420fc1f83f1f60fc690ad07e0784881f03e0ec0f00868a14c290aa15214c3a85311614c1385315a14c1d85214e348528d2144020e780303600c0180300600c0680300a03c0180b0042840180300600c0181b00a00c0d80501e00c0581b04e00c018030060104d80501e00c0580300606c06099006014078030520684a80d03801a5d8030042840180300600c0180100602c0180300600c0d8030020140180100600c0181500600c0209f006014078010042740109700600401093008011d9 = true := by decide +kernel
theorem c32 : R 32 8 0x801042004108010020840080100200400801006004008290020840082900208401843002084008210520040080100200c0080100200400803002018638010060180f42100208400821002004108010020040080100201c0080107e004108010420a43a801042004148010420040f8010020a40080100201c1081b002004008010220440387300200c038728f2004000f10003bc008010020041480104200400803002004008010020041480104200400803002004108130020041f8030020fc080d90020041480105200c2180107e00c0801c8c6004000ed0003ac0082100200400801002004018010020840082100200400801002004018010020a40082100610c0083f0020fc0080104204c01843002040628010060401844d006008748021ce00c0180300600c020e500a06c0182100600c0180300600c0281100a06c0182100600c018030860441f84302030c0880508600c1480502005c0281b0060a4218748f2004000e30003840082100200400801002004010df0020840082100200400801002004018110020fc14875002084008290020fc0083f0020040081107e10c080c1002044080148c601c030dc1b601c0681f00e0c40680701a01c0681b00e0840680701a07c0387301a01c0680701a06c038210203640387301a0440881102210c0883f01a0a40f80d01a07c0f01301a06c0682903e1d2730d61a8348680cf03c3340f0cb03c3240f0c703e1cc0f87303e1cc0f0c41843005f0bd03e0781701001e07c0f8741464c981 = true := by decide +kernel
theorem c40 : R 40 8 0x4008210420040080100200400803002004008010020040080300200414801042004148010420041480104200c0d8010420040080100200c008061ae0040180605902c0082107e1d4008210020a4008210020a40082100607c008210020841080022600400801002004108030020840082900208400829002084008290020840181b002084008010020040180100c3540080300c0aa9411a232084148210520808b820228444108290420a4101001fa0807a0f10420a0760e81c4370698290340d8142c10020008a11222200410821002004008001fe00c000f30020a4008010520041010e21a0040080100200c008001de0040080100439c00801052000858211f60041480021200c0d106208368688010040d013513002084008210020a4008210020a40082100607c00821002004108010420840080100200401801002004008010020040180100200400801006004030cf00200c0302484200410801042000818010420041480104200c0f80104200400821040404000ff002004148010020840980303e0040080100200400801006004008010020840080300201866801006018194a50060087e80300600c0180300607c0382103600c0180300600c0180500e0140d80304207c3a80300600c018050060140d80307e0340f80d00a06c0182900a0340f80503600c1f81e1f523c00821002084008201f03dc008210020841487500208400829002084008010420807a8001e6004008290020040080704206c008010020040080100600400801002000720df00c32c0080300c08268 = true := by decide +kernel
theorem c48 : R 48 8 0x200c0280500603c0280500603c0280300a0140213100a0140e8050120140480f00200c00805006008728090060040180660600405801016004058010020040080100600c0080b0144bc0080b00202c008010020040012b0060089280101602c1380101600414801016004008010020140580f0020007180301e0004d0469760040080b0144bc00801016004008010004a4018030160040580101602c138010020040080100200c0080101600405801016004058010260040580301e008938010020040080301e004008001c200c078010041129f8010020040012d00200405801002004008050020040012b0020009480100200400803002004008010160040080104200400803002009ad80100600c011270020040580300602c0080300202c0081100200c0112500600c0580100600c0180100200c0080b0020040080300437c0204270e0041480100202c0080b0020a4008210020040180100048c0080101600405801052004108010020a4018010520040580101600414801042004008030020308f8010160041082900606c008290060301e4fd0020009180100200400801002004008010020040082900200400801002004058010020040180100202c0080104200400829002004108010020089011d002004008030000ea2680700c4788e80701a07c0383101a01c0680701a03c0380b01a01c0681f00e1cc0680701a01c0680f00e02c0681f00e1cc068110220440880f02202c0681f01a07c0681f01a0a40f80d01e07c1d80d05207c3a80d01a07c0f03901a06c0682903e09b0d = true := by decide +kernel
theorem c56 : R 56 8 0x80101600405801016004008010020040180100202c0514500202c0080b002004008010005040180027a004058010160089c8010160040080101604c01999002004000ed00603c008020a129400801016028a280100202c00801002004058030004ec0080b00202c05827002004008010020040180100202c0080b00202c0080b01614c0081300050c0180f00202c008010020040180f002004000eb00603c0080209d5ac00801002000a180100202c0080101600400801006004008002820040080b002004008010060040080100200c0080100200c00802098d6c008010020009f80100202c0080101600400801016004008010020009e8010004ec0080100200c008010020040280100200402801004d6c0180227200c0180300600c0180500a0140780301600c0180300600c0180500a0140780301600c018030060140280b00a03c0180b00600c218090e60140280f00602c0280d09e0140d8030512ec0180f00600c018030060140280501e00c0580301e0389b80300600c0180226a0140213100a03c0180b01e09c0180300600ccc80501603c018021d20140c80500a03c0180b00812c0280f0060a26880300603c0713700600c018022660140281d00a00c0580f00600c0780300600c0180500a0140780300600c0780300650c0280502a03c0280301603c1380300439c0281900a01401804092014014d100600c0180301e00c0180300a0140180501e0040180b0060089a8030044cc0180300a00c0280f00200c0080300200c0180500600401801006081ce = true := by decide +kernel
theorem c64 : R 64 8 0x40580b04e098a580b01602c0581301603c0580b01602c0581301603c0580b016048a880e29e04c140f701e0ec0581a0c0c0c0582701602c1380b01602c1480b03a09c0580b04c530a580b01609c0582901609c0580b0504f0981250260a07a80f0760a40d05e68a0040080b00202c0080b00202c0080100202c0080b0020040080b01609c00801002004018010020040080100a0740180100202c0080100a03c018010003cc0180f0020082e44d00202c0080b00202c0080100202c008010060040080b01609c0080b00202c0080100202c0080101600c0080b00204c0080b00603c0080b00202c0580100200c008010020840180f00200c034bb00600c0780300600c0180f00600c0280500a03c0180b00600c0180301e00c0180500a0140780301600c0780300600c028050160140780301600c0181f00a0640280b00a03c0c83b00602c0680d00a03c0183ea52004098010020040080100204c0080b00600400813002004008010020a40081300202c0982700600414801002004058130060040080105200409801016048a480302a0040180d00603c0214697602c0514901602c0580b02602c0780b01602c0580b02602c0780b01602c0983f01e02c098290ea03c7080b0360796b80300451c0180300600c0180b00602c0280700a00c0a80300600c0180301600c0580500e0140183f00600c0180b00602c0281100a03c0180301610c138030160140681f00a13c0180d0520340f80d03a03289 = true := by decide +kernel
theorem c72 : R 72 8 0x4008130020040080100200c008010260040080100202c098030020a4008010020040081300202c01801002004148010260040581304e00c0a8010060340180f00855a1080300455c0180300600c0180b00602c0280700a03c0180300600c0180301600c0580500e0140180300600c058030160140180500602c0180b08609c0180b00a0340f80509e00c0682901a07c0681d0193f400801016028aa80100202c0080b00202c008010020040180100202c008010160040580100200400803002004058010020040580301e0040080b00202c058d300204c0014300603c0080b0020008180301e00401068aaa02c1380b01609c0580b0160a41380b03a02c0515501602c0581d01609c0580b0505009a12b0260a08080f0760a40d0666060040080b0020040580100200c0080b00202c0080100202c058270020040080100600400801002004011330020040080b00204c0080301e00c008001fe00c078010041921b80301e00c0180300600c0280500603c0180300600c0181d00a02c0780300600c018050060140780301600c010fd00a0640280501e00c0580501a014078022a4fd4008002a600400801002004058010160040980100601c008010020040080b00202c0080100601c0080100202c0080b00200405803002004058010160040083f07c3ec0184301a00c0e80d03e00c0f80c9fa0040080b0145340080b00202c0080b00202c008010020040180100202c0080b00202c0080b002004008010060040080b00202c0081300202c0180f00602c0080b00202c0081300202c0180f00449c008001f200c0780100418acb = true := by decide +kernel
theorem c80 : R 80 8 0x2028be80b01602c0980b01e02c0580b02602c0713701602c051790245d8b680e2d0574091222220385d80a1402196b80100202c0517b00202c058010020040080b0060040580101600400801002004018010020040080100603c008010160040580b0a6004098002ea00c078022ce0040010f00603c008021092940580b04e02c0580b01604c0582701e02c1380b04e02c0580b02602c0780b01602c0980b01e02c0982821a03c1d80b0342098c80100202c051790020040080b0160040080b006004058010020040580100202c0080b01614c00801006004008010020008580301e0040080100603c00801026000b980301e008b2802101294008002ee004008010160040080100200400801002004008002ea004008010020008580300200401801002000b9801002084011630020083e387002000b816e2da0040580101600400801002004148010060040080b00202c00801002004008010060040080b00202c0080b0005ac108fb00606c0080b0020040082100200ca1801002000848021720040107a0f14fc018022d20040080301600c0180300600c0080100600c018022ce00c0080b00200c0080b0020040080300a05401803004594021630060140a1070081d9e4803004580af15d00602c0180b00600c0180300a00c0281b00600c0580301600c0180300601401805006008a780b04e00c058022b602c138030145641480301600c018050060140a80f006010901050082dc0109e0e81cab5 = true := by decide +kernel
theorem c88 : R 88 8 0x6c8d81ae3586ac0f8303520c40f1a703c6940f87303e1cc0f8723461c8d019e33866c0f19903c6440f88432e4cc0f81f10a2119780700c650c980701a01c0680701a01c0680701a01c0680701a01c0680701a01c0680702201c088110220440680d03e078c880d01a07c0681f01a0340f81f04e0340d81a86e0040580b0020040080101600c0080b00202c0517d00202c0080b0145ec0080b0020040080101600c0080b00202c0080b00204c0080b00603c0080b00202c0080b01463c008130006340180f00462c0080023600c0780100423acb80b01604c0582701e02c1380a2fa02c0580b02602c1380f01609c0580a312048c380e30a04c1411901e0ec0581a118bb400813002004008010160a40180100204c008010020040080b05209c0081300202c098270060041480100200400801026004058030020040082900204c0080b02460c0181500200c0680301e010c04e700603c0180300600c0181d00a02c0e80301e00c0180300600c0e80500a02c0e82700a03c0180b01e09c0180300600c0280300a03c0180b0060088b8050320140280f00602c0680d00a03c0117e9a200405801002004008010060040080b016004058010160040980101600c078010160040080100200c0780100202c0080b01614c008130005c40180f0045840080022a00c0780100422a47801016004058010020040080b0060040580101602c228010160040580b00202c0080b00202c0081300202c0180f00202c008010020040180f0020040080b002000b780300457c0080022600c0780100422289 = true := by decide +kernel
theorem c96 : R 96 8 0x7640380d1ba018eb8170020040381103e01c088010020340381102213c068070220440080102202c0881100204409801022040cf8110220440839c3a874c008a901a01c0081101a01c0881102204c088110020441080101a0340881033a0240480d0220240880d018b58e81cf00e0040080700e0040081101a07c0381102210c0881102204c0880102204c0081102066c08811022041601cc39601c0080039201c03801002044068070060442180700a0340e80102202c0880502204c0081101a044008110260040881036a01402805020e740380638c7140380d00e0340380d03e01c1080d00e0340380d00e0340380d02601c1080d00e044038110220441f8110160340880d03e07c4580d01a07c0f19101a0740e80d03a0340f48f00e018e11c100e0340380d04201c0980d00e0340380d00e0340380d04201c0980d00e03403811022044108110260340880d0220340f81f01a0340f80d03e0340f80d01a07c0f1968f201c031be37a01c0680701a07c0383101a01c0680701a01c0680701a07c0387301a01c0680702201c0681f00e1cc088110220440681f01a07c0681b03e09c0680d03e0340f80d02a07c0681f01a06c0d4fd00e018dd1b900e0340380d00e0340f80702a0340f80636e0340380d00e0340380d03a01c0a80d03e01c3981100e0440881109e0442180d03e040da80d03e0340f80d03a07c4580d0360340e81d01a07c0e88501a07aaa = true := by decide +kernel
theorem c104 : R 104 8 0x21041e01c0680701a01c0681300e02c068064188240380d00e030fb80701a04c0380a3d609c068063c6034031de3b0754091d1016030e680d01871c068123862b40680b01a030df1ba35e0340e81d01a07406194a7c8310520900e018fa8010007a4051e101a0340320640a004001d700074c0980101880c038723b880403873002034098003fe02c061fc3f47e0e280038204c001bc3706b40280500864a4780700e0340380d00e0040681300201c0580d00e01c03807002004008010020040380100e04c0080700c6ac0280500a0198180d0187d8fa80700a004048210020340380c3e6004001dd0220040080d01a0340681f0020341080101a030d480900a0140680301a03c008070160340680c3e0fd40380700c7b8f680700e0340f80700e030f280700c7a8f480700e034098010022a40080700201c0980100e018d380500a0140332f00e018f380701a01c0180c3ca01c0280d09e0040380b00e018f11e100e0140681300201c06801002014001c900e0040381300201c031b700a0140280679201c038070020040680701a01c0080d0260040380b01a01c0380d0020040080100e0040381300201c031a500a01402806604778ee8070020040680700200408811002044108010220340681103e00408821002044081a1012014028110060340780102202c06811020769c3 = true := by decide +kernel
theorem c112 : R 112 8 0x8e91c80702e0040080700e044008010220340f8070220440080d07e0040880b0220340f811022044008110260040880102204c0081102089408811022041ef80700c8d91a80701a01c0681f00e0840680701a01c0680701a01c0680b00e0840680701a01c0880702210c0880b01a0440881101a07c0f87501a0340f81e4320340f81f01a0740f47900e0191923100e0340380c45e01c1880d00e0340f80645a0340380d00e0340f8070e60340380d03e01c3981100e041158104520440881044e0411280d03e0340f81e4320340f81f10a0340681f03c88c0681f01a07c0f874b0201c0322043e01c0680701a0540380f01a01c0680701a01c0680701a0540380f01a01c068070220440881502203c0681101a0440681f03e0340f80d03e0340f81f01a0340f81e32d1e40380643886c0380d00e0340380d00e0340380d00e0340380d00e0340380d00e0340381100e044088110220340681f03c8640681f01a0340f80d01a07c0f82701a07c0f43700e0190b21500e0340380d00e0340380d00e0340380d00e0340380d00e0340380d00e044088110220340880d03e0340f80d03e0340680d03e0790980d03a0740681f03d0dc038070020040080101a01c0680701a01c0080d0260040380b01a01c0080100e0040381300201c031b300a014028065da01c0881f00e0340380d00e0040681300201c0580d00e01c0320b01a0040080701601c0680701a01c068070020340980100e02c068070020040380100e04c0080700c6c40280500a01a47 = true := by decide +kernel
theorem c120 : R 120 8 0x80700c9913180701a01c0680b00e02c0680701a01c0680701a01c0680b00e02c0680701a01c0680702202c0380b01a0440881101a02c0682903e1d40680d03e0340f80d01a0740d80d03a0340f4d101a034038030060340326101a0592d80700600c0681b01a0340380c49c929228030048f91d80d01a0311b80301a06c0180d0188cc0680c4420340680d0520340680c43a034062168f09812c80249a0312180247a019248070060092f80c4b88d40123043e0010d2143f60340625a4b20040380b00601c0380d00e0312b801004924088010020340680d03e0040680b0060340622f01a0040681300601c0580d01a0312a80700e014063f500e01c032524a201c0380d03e01c0380d0020341f80100e02c0380d03e01c0380649c93403807002034098010020012080100201c008070260040380645a0140280500d0d92524900e0040180d00e0040180102202c018110220340681103e0040880b0060440822b022004068130060440580d022041238110220140838648a01c068dd00c90c0080048201c0881f00e0040081101a01c0881107e0340381102200c00811016044088110020440580102204114811022041ce23e47a00c0180d00e00c0180d00e044088030060440781102200c088150060440822701a034048090120440881101a03181 = true := by decide +kernel
theorem c128 : R 128 8 0x821040a19428210522041082904207c108290420a4bf8210520840d82107e3ec1082907ca0c1f81f0e82440d81e430bb4038065009fc0380d00e0313e8070420340380d00e0340380d00e034148070420340380d00e0440381107e01c1080d0220440880d0520341481f0ea0340f81f2320340681d0360340e80d03d2ec038064f49e40380d01e01c0780d00e0340380d00e0340380d01e01c0780d00e0340380d00e0440780701e034088110220340880d03e07c0681901a07c0f87501a07c0681f01a0340f81f1092ec0680d006034028050049dc018164e600c0680900a0340e8050060340d8024de024808050060340180d0360340680d0460140280d0189ac068030360340680c4ca034062168989dc018050060313680900e00c038090b20113a8030489a4012624286e4018024e600c028050060040180300606c0180100600c0180100600c0181b0060340180100499c0180300a00c008024e20140632e4de00c0681b0049b4018030060440d80300600c0680302200c0d80701a0140280501e0040380b022034088050020440581102200c0081107e044083b300e0193526900e0340380c4ce01c1080d00e0340f80702a0340380d00e034148070420340380d03a01c0a81100e0441f81107e0340881109e0442180d03e0341481f0ea0340681f01a07c0f82501a06c0681f0521d40681f01a0740681f03c84b02 = true := by decide +kernel
theorem c136 : R 136 8 0x80700cab40380d00e004062ab00201c0580501a07c0380700caa15380101a06c0080701a034008010020040380100201c1080700e0140180500ce740380700ca915180700e0340f80700e0313880d00e01c032a053e00c0080701a004008030021640080100e0840380700a00c0280668a01c03807002004068070020340580100e02c0680701a01c0380d002004008010020040382100e01c0280300a0196b29d0020094d80700200c0680700a0440280b0220440081102252c0680d02207c0881101200c0681101a044048105aca614b80700200403807002004068070020441f80100e02c0280d09e044008110160040880d0220040081107e0440880500601408344528a4c0180501a01c0180501a01c0181101e0140881102200c088105060440880d01a0240280d00a03c038050160240880d01a0440f35a520a3c03801002164038070020040881101a07c038110220fc06811006004088110020040883f022044088110220417680700ca314580701a0c40380c51201c1080d00e0340380d00e0348480701a0a40382101a01c068070221cc0381129601c1080d0220440880d03e07c8c80d03a06c0681d01a07a31 = true := by decide +kernel
theorem c144 : R 144 8 0x80700cb316580701a01c0681b00e02c0680701a01c0680701a01c0680b00e02c0680701a01c0880702210c0380b01a0440881101a06c0682903e1d40681f01a07c0681f03e0340e81b01a0740681e9ce01c038010020040080d00e0340380101a02c008070160340380d00e0040080100201c1080700e0140180500cb040381103e01c068070020340580100e02c0680701a01c038065860040680b00201c0380d00e0340380101a02c008070160340380d00e0040080100201c1080700e0140180500d189642c700e0340380d01601c0580d00e034032c458201c0680701a0295a2af00e02c06806552034032a101a0194e80b00e02c06298528a440680b01a0a14628701a0314080c4f60340681d0360340e80c439449622c258201c0380056602c002a653e0340680657caf4008010020014980c57601c3980053602c008070420315c80d0b0adc2c801000a294227e4f20140180443502c0380701a01c0080d0160040380b01a01c0680700e01c03801002004008010020040080704201c03805006014032d701a0315a2b300a01c0280b01a0240080301a01c062b10020014d8070020340628901a0340681f01a0340480301a03406807012031a280100202c052af00202c008010160040080103600c078030020040080100202c0080b01609c0080100600c0080100202c0080b0020040180100202c0080b01609c008004fa00c0780300204c002ab00603c0180b006032b5 = true := by decide +kernel
theorem c152 : R 152 8 0x100e019782ef00e0340380d02a01c0781f0760340380d00e0340380d00e0340a80701e07c1d80d00e0340380d0220340a81101e07c708110220340880d03e0340f80d01a07c0f2ed01a07c0f80d03e07c3a51300e019752e900e0340380d01601c0580d00e0340380d00e0340380d01601c0580d00e0340380d00e04405811016034088110220340581f04e0340580d01a07c0f2e701a07c0680d03a07a5280d00600c0680701a0197280302e0d40180d02cb8c0380d01a01c068550060096e2d90464040180d018b540680d018b340680d01a08c0680d01a0740680d0520340680c329131728025c22a4062d704a01c018065b601c068585a4b2c12805000648dc80d018b8970801006024038010060340380c5be004002db0220040680c5a20340680d03e034068090060340680700e024063185ba004012db00e0040180d00e004018110220040881059e0340681103e0440880900603408811022024082aa5b201c068dd00cb5c0080115201c0881f00e0040081101a01c0180d0860040380b0220340f80702204401811016004088110220040081107e044088110220440840b00e0196a2d300e03418807018b440382101a01c0681f00e0540680701a4240380d05201c1080d00e0340e80702a04439807020b3c0883f01a044088b302210c0681f03e0940681f0521d40681f01a0740681f03c642aa = true := by decide +kernel
theorem c160 : R 160 8 0x801000c54008010020040580300a0040080105200400801016004008010020040580100200414801000c2c0080100202c068010020041480100204c008010360140080300a0140647862600406829000c440080302210c008110520040080302210c0680100201c068030220140081101603408811020c240080102202c08811022044083b300e0198730d00e0340380c61601c1080d00e07c0681f00e0540680701a01c0682900e0840680703e0340e80702a0440381107e0418480d02207c0884f0225ac0681f01a0a40f87501a07c0f82501a06c0681f03cc0aaa80700cc198280701a01c0680701a04c0380b01a01c0680701a01c0680701a04c0380b01a01c068070220440881302202c0681101a0340f80d02607c5680d0160340681f03cc0c0681d03a0340e80d03d3f40082900200400801002004098010160a41380d0020018080100200400801052004098010160a4138030020a4008010020040081300202c14827004bec008010520a17c8010260040582904e0317880100606c0681d01a07175597002001808010020040080100202c00801002004008290020040080b0020040080b00600400801042004008005fe00400813002004058025fa004002f70020040080a5de00c028045d12397d80100200401811086004008010060442181101a07c008110020a40880500204c008110160140081101601c01811020bd40080102202c08811022044083df0420817c2f70420a4108290421d40f821052084148210520843a81b0420fc1082907e1d4212f503cbcc1481f108b9976 = true := by decide +kernel
theorem c168 : R 168 8 0x20140e80500a03c0280f0120140481900a03c04805008ce40280501e0d99880501e0240281d0120640280f03a0ec0480503a0140780501e024028090320140780900a0317880c4f60140d81d04e0341180c4420240632d038c92cb805008ce4028050060140780300a0140180501e0140280500a0140e80300601401803006014078050120640180300a03c028050320219b8050120640180466a02401804664bb93c80300a02c1221e6560119152900600c0780e66200c0780300600c0281900a03c0280300600c0180f00603c0783b00600c0280500a00c0180f00603c0180300a00c028030060540132f00a03c0780301603c1380d01a0140132901cc827e80300603c0180300603c0180f00600c0280500a00c0180300603c0180f00600c0280500a00c0180300a0640280f00a00c0181500610c0280f01e00c0580f1a604408805004c9c0731e91e01c0332c65601c0632900e0840680701a13c0381501a07c0381901a01c0682900e0840680701a0740381501a0f403819020c9c0883f0220440684f02210c0882502213c0681f01a07c0f87501a07c0f2ed01a06c0f88501a07c0f82501a07c0681f03a0ec0681f03c65b4f815028c9191815034c840a85303e0540e88502a14c0d81503609c0a85303a0540e83b02a14c2131f0863498e84309e094218d303cbb40f31b03e0940f1967be0340680100a00c0681b01a0118c80102cc540080d00a00c0681b0120140681d000c4c0280301a06c0490101a0040682901a031878050060340d80d01a08c0280d01a0a40480d03a0340680c60d3418c8010060140680262200c048070020198b8050060242c80061a00c12801008c1108 = true := by decide +kernel
theorem c176 : R 176 8 0x801000d94008010020040036300208400801004d840080100200400829002084008010060440083f00200400803086044218010520041483f0ea0419e8110020a40083f02210c1f8030208aa5d35f00e0346e8066ba0040b80515201c0881f00e004088050220440381101a07c0381102213c0881107e0440880302210c088010220fc0881104a00c088106120440881102067a31801000d6c0082105257400821000d6400801002004008026ae0041083f0ea004108010020040080100200c0880107e0041080107e0a43a8010420441f8430020040080107e0441f80107e0419d801022041145286a8d4c038010020140180700e00400805006034038010220fc008070420140684f006044218110020040883f00e0140281109e00c088010220fc0881104a00c0880107e044028110206d25235069e00c0b809152034038030220240880d00e00c088430220440881109e04408810506044088250220440681100610c088110220fc0481102089c0680d02207a0534c69601c0081700a16403807002044028110220340f8070220441f80d022044088010220fc0881109e0440081107e0440894d006044082f502204408810448fd403806690d1c0380d00e034148070420340380d00e0340380d00e034148070420340380d00e0440380d0520441f80d0220440880d03e0340d80d03e0a43a80d0520340d82901a0340f81e3312ec03806688d0c0380c68201c1880d00e0340f80667e0340380d00e0340f8070e60340380d03e01c3980d00e0419e8106760340881104a044a68110220340f81e5e60340f80d03e07c3a80d03e0340f81e4460340681f03e212c0 = true := by decide +kernel
theorem c184 : R 184 8 0x40080071ce31c5800712004008370020040080306201c0a801002004008010520041038670a0040080300e004008006c60041f80100200c00801052004143830ea031a080d0020a40038100e054108030188ba948010420041080107e00410801052004108010420a43a80104201c1081f0020041080100200400801002084038210020840080100200400801006004008010020040b81700e0c40080300e0c25d80700cdfc0380d00e0040637d00201c1080501a07c0180702a01c0337a6f20340080100e0840380500a0340f803002004028030020040380500601c0080704201c0382500601c0082100e0140380636d3f40380700cdd9ba80700e0340f80700e031b980d00e01c033706de0340380100e0840380d03a00400805004d81ab8a90b201c0080704201c0333f00601c0082100e0140380645918c0380700e004008050060340380101a0fc008070420340380501a13c0180702a01c06801002014018010020140180700201c1080700e094018070020840380500e018d243700208400821002004108010020040080100201c0080107e00410801052004108010420a43a80104201c1081b0020040080100200410807042004108010020040081102201c3980100601c394ba6d8dac068070020040280301a01c0080100a00c038090020441f801022014018110860440081107e04408825006004068290020441f80d01a0140884f006034218110020fc08805022040d14ba6d20040b36700e02454801022034038090220440881107e024088730220440881059e0340681103e044088250220440083f0220340881102210c04811020681fa = true := by decide +kernel
theorem c192 : R 192 8 0x1da8010060340180100a00c0380d00e004038050b200c0082500200400805006000de227002001d98010020040580100200401803002004008010020040082900200400801002004008010160040082901a00c00801052004008290020040180d002004018010190dc03807002004028030020040280301a01c068070020341480100e0840680700a0340e80300e0540080100a00c0380100e0840380704a00c0380104201c0280700c6ca1080702207c0380d00e004063b100201c1080d00e0140681f00601c0a80700ce9c0080c71a0040380500601c0a80d00e0340380101a0a4008070420340380501a0740180702a0040080500601c0080704201c0382500601c0082100e01403806361811d73ad00e0340380c75601c1080d00e03411807028ea1d280701a01c0638e728e2c0382101a019bd80d04601c0a3710a8db4033686c8d79ad80c6a8d441134d202031a480d050b514380d044d141180d036031878285f20314080d03a030dd23235d869d43a674a01c03800724e240037900a009b78a901a034033a274200400805004dac008006b8d640234f04a00c0639f00e1cc003666c4e7403873018e6c0280d03a161cc85868e00169285048d0c1280261a0017b27f0086e1181acb5a01c0380d00e0040639700201c1080d00e0140681f00601c0a80700e01c0080100a00c0080100a00c0080100a00c0380100e0840380704a00c0380104201c0280700c6aa1b80d018e51c980500e014148090120dc0380100e0340380c72202403801000d9c0880900a0340680c5a20340680d03e0340682501a0340030b01a0340680700e0540480d0186a231 = true := by decide +kernel
theorem c200 : R 200 8 0x80300606c0d3d1004f3c018030060140180503200c1080300600c0180301600c0581b04e0140180500600c0180279200c058050060140180d018b440281501e0141480c79a00c1082101a0325d803004f2c0180300600c013c900602c0280300a00c0180300600c0180b00602c0280300a00c0180300a00c0284f00602c0881059e0140a80f00a0a40894b00602c058110211340582701602c058290420741080a78e02c058450160a4103c103a081de80b0160a4053b90160a41428703a09c1d81a46cc0c00801016029e380101602c0080b002004003bf00a001dd8010160040080b00202c058270020040080100600400801002004023b70020040580101602c29801052001e280503a009e1801000a140280b01e0091a53f00202c0082100202c0080b0020a40080b00a0740082100200410820782001df801002004008210260140e80100200400801002004018010020040080100a004008010420141080f00601a528010160041080104202c138010160041082904e0041480104200400821040ef4003bb002004008010020141080f00200400801002004018010020040080100a00c008010420141080f00601a5d805008ee4023b700a0140280900a0240280903a0140580500a0140280900a0240280901e0140580509e0140480509e0140584f022041418090320640481d00a02c0881101203c0881e91e0340180301a01c0080100a009da8030060340380102cecc0080d00a00c0681b00600c068070020040280301a00c0d80101a0a40680d04600c0180b0020341480101a0a40380d00a0340e80301a06c068010520340280d0186facb = true := by decide +kernel
theorem c208 : R 208 8 0x7c200c01801002014003df006004028010020140080100a0040280039073c008007ba004008010020040580101600400803006004008010020040580101600400803006004008010160040583f04e0040080308600c058010160040583f04e0040083f00a13c018010520041f80301602c018110855ac0280300a01401805006014023db0060140780500a014018051520140180503600c0280f00a0140180501e00c02804770d440280903200c02803004a54018050160211f80501918c028047b600c0280f00a0140280300a06c0180500a00c028050060140280300a03c023d900a00c0280f0060140d80300a011db34f00a0240c803004a4c018050160211e43700600c0180100600c00803004f5c0180300200c0580300600c008030aa00c0181b00600c0180b01a00c0180100602c0180501e00400803014d340180501e0017d2912008ea26803004f5c0180100602c018030060040180b00600c0181b0020040180100600c0180300200c0580300602c02803006014078010061640080100602c0180501e00400801006029a580300a03c0080051e0111c52900606c0180300600c0d8030420140180503600c108027aa00c0183500600c0d8347a200c1080500606c0281b0060840d8f100600c013cb00602c0280300a2dc0180b01a0316a8050360741d80d0520316680d03a030e356b006009ea80300600c0180279e0040180300200c5980300600c0181b002004018010060040180b0060145980100600c01815006009e4803006054023d30060140d8010063796980300a03c002cb0087127e = true := by decide +kernel
theorem c216 : R 216 8 0x100200c0180301600c013ed00200c0080b00204400803004fac0180302a0040180301600c0180100602c008010020040080300a00c018026ae011203b300a00400805006014018050020140980101a014018050360140180503a0040080300a014018010020141480d00a00c023e900a0240c8030020340280102600c023e70120340280501e00c013e49a200c013e900600c0180300602c0180b00a00c0280f00602c0180300600c0180b00602c0280300a03c0180b00600c0180b00602c0281100a03c0180b00602c0180b08634c0280d03e0140784f1c200c0580d0520340f80d03a0340f5ad006009f380300600c0180301600c058050060140180b00600c0180300602c0180b00a00c0280301600c0180301600c0580502207c0280f00600c0580301610c6980501a07c0284f0060341480d03e0140780f01a0740656b002001f2801002004008010020540081300202c01807002004008010020041f8010260040580300e004008010160040081300202c018110020041f8010260fc5680101600c0681f00603c0780d03a0340681d01a07aaa80300600c00801006004018027c600c0180100602c003df006004018a900600c008027ba0040180b0060141180100602c0080100602c01805006014118010020040180a6aa00c0280f0020014c8043993f4018027c600c008030160040180300200c5480300600c0d80100200c0080300600c0180302a0040180b00200c108047c200c0280f00200c0580100200c0580300a03c0080100200c0535300601407801000a5c021caaaa0040080100202c008010160040080100200400801006004008010020040080100200400805002004008050020096b = true := by decide +kernel
theorem c224 : R 224 8 0x400801002004008010020040580100202c01803002002038010020040080b0020040180100200c008010020040580100600400801000d6c0080300600405803006004058030060040580100602c0080300600a028030060040180b0060140080100a00400801006029b08050010040080273a004004030020040080100202c0080b002004014010020040080100202c0080b002004018110020040080b00202c0081300200c2181100202c0082907e1d40080107e00c2181100606c0880b006041234fd006009ff8030060040180300200c0181b00600c013fd00200c0580300600c008030aa00c0180d00600c0280f00600c058030060040180b0020040180a6be00c0280f000c496c8223b123c018027fa00c0180100602c018030060040180b00600c0d80300200c018010060140780300200c058027f600c008030b200400803014d740180501e001882d704875a10801016029fc801016004058010020040080100600c0080b01609c0080b00202c053f700200400801000fbc018027d600405801016004148010160140580f00200400801016014058010160040035b00603c0026e48955400801016029fb801016004058010020040082100600c0580101602c138010020040580100200400803006004008010020140580f00200405801000fd4018027e60040035900603c0026c4852ec008010020040580100202c008007e20040080100a004008007de0040080b002004008210020040180100202c008010020040080100600400801002009e4 = true := by decide +kernel
theorem c232 : R 232 8 0x80303600c0181b00600c0180303600c058050060140d80301600c0d41682a00c0181b00600c0d8348260340181b00600c01405004fac0280300a2a40185500602c01829034ef40280c6e20140781d07600c1480d0520315080d03a031275d900600c0180300600c0580300600c0181b0020040180100600c0180b0060140d80100600c0180302a00c0280f00200400802774dbc0180501e0040029f008931fa80300600c0180100200c0080300606c018030060040180b00200c0180100602c008030160040180b00a00c0180501e0040180b00600c008010060040080100602c0380300a03c0080100e014034d10060040180300600c0080300200c0580300600a0880300600c008030aa00c0180b0060140a80100200c013cb00600c0181a6d200c028150020016e80481a0040180b01077a26803005044008030060040080300600c0181b0060040080100602c0180502a00400803004f2401803006069b380300a054008005b601207801006164041dc7bd0340180300205c028a900600c0081100a044018030020440883f0120140884f02200c0681103e004088112960440281109e0440080307e0440681f00a0340e81100602c0880107e0440281102076a738010160040080100202c0080b0020040180300202c008010020040580a8160040580100101c0180280a0040080100200c078030160040580101602c13801000d940180f0060040980080600c0580b00492a8980100202c0540b00200400801002004018030020040080100202c0080b01609c0080100600c008010020040180f0020040580101602c13801000d8c0180f0060040980081200c141270049225d = true := by decide +kernel
theorem c240 : R 240 8 0x80100107c008010020040080b0020040980101600c03801002004008010020040980101600c038010020040080b00204c0080b0060040080107e0040983f15a0040580301a07c0180f01e0340e80d01a0740681ea7e00c0141d00600c0180100200c0080300600c0080100600401801002009f88030060140780100600c0184300200c0580100602c023e10060140780100602c00801006029bf80300a03c0080055a010f34fd0020040d81a8360020c8010020040080b00202c0d8270020040183700602c008010020040080b00202c0d827002004028030020040080b00202c0080100600c0080b00202c0d827002001be80503a00c00829000aac0180b01600c061e4bb200c0d80300606c0180300600c0d8030160340d80300a06c0180b0050740180300600c0d83483600c0580503600c0581b04e00c0180280e009f780c7be0141180320200c05803052069e0805018dec0280f03a0ec0182901a0a4062a901a074061e2c3600c018010050640080300200c0580300600c0d80100200c0080100200c1080300a0940080300200c0181500a00c0280f0020040080277cde40180501e004002a70087821b80300505c0180300600c008010060040180300600c008010060040180300200c05803004fb4028030060140780100602c0180300200c0580300602c028030060140780100616400801006029bb80300a03c0080054a0112958100600c0d81a82a00c0180300600c058030160140180501e00c0580300600c0180301600c058050060140780301600c01803016009f6805006014078030b200c0580301606c13805018dd40280f03a0ec0180b01a0a4062a301a07406250bb20040080b01504c0080b0020040080100200c07803016004008010020040580101602c1380100200c0180100200405801016004008030020040580101602c13801000dcc0180f0060040980055600c0580b0060329f = true := by decide +kernel
theorem c248 : R 248 8 0x10150d40580b01604c0d80f03602c0580a81602c0980b01e02c0580a862049d938b01ccc41a81285d0940d82704c9c92d30300202c0080100202c054330020040080101602c1380100200c018010020040080b0160040080301e004008010160040080b01609c0080100603c0180b00200405801000e240180f0060040042300602c058024b14fc0080101602a09801016004008010020040180f00602c008010020040080100600c0080100202c0080b0020040180100202c0080b01609c0080070e00c0780300204c0042d00602c058030192ec0580b04e02c1380b01602c0980b01e02c0580b01602c0980b01e02c0580b02602c0780b0260a1c280f07602c0d2565da0040080b0150c40080b0020040080100200c07803042004008010020040580101602c1380100200c0180100200405801016004008030020040038300603c01801026002158030420840180c9760040042f0020040080100601c008010020040042d002004008010020040080070600400800856004018030060040081300e01c063450020021442684a002118010020040080b00202c0081300200c188070020040080100202c0080b002004018070020040080b00202c0081300200c00801016004144210ea00400381004cbc0680303601c05803018952aa8050020040280300a0040281300200c028050060140e80100201401805006004008050520340280300a06c0280903200c0080d00a0040980300a06c0480d00a0140780300507a31 = true := by decide +kernel
theorem c256 : R 256 8 0x40180287a00c0180300600c0080300600c0180300200c0181b00600c0181b00600c0180b01a00c01803004fcc0180501e00401803004f09cc803008cd4002fc56e1612e437002004058010160040080100202c0080b00200401803016004008010020040580101600400803006004008010160040580100200c0180b00202c0080b01609c0080072e00c0780300204c0043b00602c058030194fc0183500600c0180301600c0d8050060140a80305200c0180301600c0580282200c0280300a0540181300602c01835068f440180306a0140b39500a0541b82300618c0b31502cb8c0281687200c1481b04e05c118163ed5ac0180300603c0080300600c0d8030020040080301600c0180300a0540080300200c0180f00600c0d80300a03c00801006009e780272600c028150020017043700200c058083e918c0180303600c0d80300600c0180b00602c0280300a03c0180b00600c0180300602c0180b00a00c0280f00602c0180300602c0180b00a00c0280f00602c0180b00602c0d82700a031c880501e0741d8030160341480c5be0340e80c3e570c0680c8710dc0180300201c048290120140383100e00c0180100e014038030060040080900a00c0180d01a07c0080d018f340680501a0940680100606c0680d03e0140681d00e00c0580d0020a40680501a030f853f00202c008010020040080300600405801016004058010160040980103600c0780301606c1380100200405801016004008030020040580101602c13801000e3c0180f0060040980085200c0580b0060327e80101602c198010020040080100603c01801016004058010160040580101602c0080b00204c0081b00603c0181b0020040080b002004008030020040080b002001c680301e00c0080084e00c0580b00603289 = true := by decide +kernel
theorem c264 : R 264 8 0x200c0180100602c008030060040180b00600c1a80300600c018030060040180b00200c0580500600c0280f00200c0580100200c0580300a03c0080300200c0580288a00c008030b200400803014e9c0180501e004002c300882acb8028ae00c0180300602c0180b00a00c0280f00602c0180300602c0180a7f8fdc0280300a039ed82300602c018028a600c0541081600a2880489d10c0280f0061521e85500602c0180a7a8f1c023b474a0140733904600c05318600b91602770449810463100600a2a8030060040180b00200c0180100602c0180100200c0080100200c0580300a03c0080300600c0a80100602c0180302a0122680300a03c008030aa00400803014e8c0180501e004002bf00881a7e80300606c0180300600c0180b01d0cc0180b00a00c0d80501e00c0581b04e00c0d80300600c0180b00602c0280300a03c0180b00600c0180b00602c0280300a03c0180b00602c0180b03609c0280c7420140781d07600c0580d0520315e80d03a0310263100600a298030060040180b00200c0180100602c0180300600c0a80100200c0080100200c0539f006014078010020040180b0060140780100200c0580300603c0244b0060140780100653c002bb00880a7e803005144008030160040180300600c0180100200c018030060540080300202c0080300202c0080100600c0180503600c0180301e0122480300a0540139d0088020544f0060040144c73e004008050020040244b001124038050b2004028003f87922344488600c018010020340280300600c0080100a00c018030051040387300200a1f80100e0840280d03a00c0180b002001fd3f500e011ec825006004003d2788e6c0233704a0098b8005fcae4021fa4bc7e294 = true := by decide +kernel
theorem c272 : R 272 8 0x201c034768ea01c0680701a01c0681900e03c0680701a01c0680701a01c0681900e03c068070220440681101a0640880f01a0440683d07a0340681f03e0340f81f0ea0340f81f01a07c0f88497601c034728e201c0680701a01c0680701a01c0680701a01c0680701a01c0680701a01c088110220440681101a0340f80d03e0340681f01a07c0681d03a0340f81e8160040080b00202c00801002004058010160040080300602c0080b002004008010160040580b04e0040080301e00c0580100200405801016004008030020040580101602c13801000ec40180f006004098008de00c0580b01a032cb8030060040180b00200c0180100602c018028ae00c018028aa00c008030160040180300200c058030060040180b00200c0580500600c0280f00200c0580300600a3680100602c018028d60123480300a03c008030aa00400803014ebc0180501e004002c90088433980300600c058348c200c0580500606c0280f00602c0d82700515c0180300600c0583486a00c0580500606c0280f00602c0d82700600a3380301600a328048c6014078030aa00c0580301606c13805018eb40280f03a0ec0180b01a0a4062c701a0740620ec8e0040580a8c2004008010020040180f00602c0080b0020040080101602a098010160040081b00600c0581b04e004008010160040580100200c008010160040580b04e004003ab00603c018010260022f80301602c0680cad6014008010060340280300a0040281300200c0681b00a00c0281b00a00c0281d0020040280300a00c0080100a0a4068050060122e8050120640180101a014008130060122d80901a0140280f00600a2c4fd0060040080300200c018030060040180b00200c0580500600c0280f00200c0580100200c0580300a03c0080300600c0a80100602c0180302a0122380300a03c008030aa00400803014ea40180501e004002c5008832aa = true := by decide +kernel
theorem c280 : R 280 8 0x80700d2540380701a07c0380d00e0340380700d24a4880d00e01c0380d01e00c0080300601c0380300e03c0180500200c0080700cd140380700e00c0080d00e0340380d00e00c0680f00201c0580701a00c0080300201c0380300e03c0180500200c0080700cc0a4748d00e00c0080d00e00c0081102200c0081101a0340881f02200c08815022044008050020340881102210c088105d922c0380d1ba01a448170060040381103e01c088030020340381101a07c0380301a03c00807016044088110060040880b0220440181101e00c088110220440881081521a4280700600c0380700600c068070020441f80700a0340780102202c0881101a014008110160440880302203c0181100200c00811020dc24148100e00c0180700e00c0181101a07c0381100e0340880d0220440880d01e0440880302203c0180500a04408811020c0c038068fd1f40380d00e0340380d00e0340d8070160340380d00e0340380d00e03407807016044038110220340880d0360440580d03e0340f80d03607c1d80d0360340e82901a0340d82901a07c0f4e700e01a3d47900e0340380d00e0340380d09e01c0a80d00e0340380d00e0340380d03a01c0a81100e0440880d0220340e8110860340f80d03e0340e81f0760340d80d03a0a40680d0360a40681f03cc0a7e = true := by decide +kernel
theorem c288 : R 288 8 0x100e01a5d4b900e0341880701a01c0680701a07c0381501a01c0690900e0340380d00e0340e80702a044398070220440681101a07c0884301a07c0f83b01a0741480d01a06c1480d03e078c84bb00e01c018010060040680701a01c0680701a01c0180d01e0040380b0060040380700601c0780300a0040180100e0197680702207c0380d00e0340380d00e00c0680f00201c0580700d2c4068070060040380b01a01c0680701a01c068070060340780100e02c0180100e01c0180701e00c028010060040380691d2da5a80701a01c0680701a01c0680f00e02a594af00e0340380c94201c068069320340780701524c1380d00d23a4580c90e034074830160340647f01a0323d80d01d1dc1d80d0360340e82901a0340d829018c1a395549652c25780700d27a4b8030012440580d01a01a564ab00600244803002032548070e5232538070e60325280301a03c014a30b11f23c8028ea03c0180500200c003048e10dc0380701a01c0680701a01c0180d01e0040380b00e01c0380300200c0080300201c0380300e03c0180500200c0080700cc0c0680c94127c03805006004068070192740180091a0440180101a0340680d03e0340180d02a0340680100a0040680d01a0340d80d018d6c0380693601c068070020340d80700a0340780100e02c0380693125c0380701a0140080701600c0080700600c0380700601c0780300a0040180100e019e4 = true := by decide +kernel
theorem c296 : R 296 8 0x80700d3526980701a06c0380f01a01c0680701a01c0680701a03c0380f01a01c0680701a01c0884300e03c0881101a0440681101a0f40681f03609c0681d03a0340f81f01a0340f81e9a12940380300533c0180c99600c0680700600c0180300e0540380700600c0684b01a21c3082d01a08c0647b018a04068225d933c0180701200c0180900611c2582c99a0923c27f0485840180299600c0180300200c0180302a00c0180300600c0a80700a01c028030060143680505e0141680504a0126480c4fa0141232f01a0340380d00d31c0681698a01c0b80d01a01c0685497e01c0690101a034064bb01a0340680d0460340280501a0340e80d018651a24c69862a40680697a01c0380d0b12e4128043244d40680c98930c0480901a00c0380f00e0340380c98200c004bd00e00c0080d01a0340f80d01a00c0680f01a0340680d01a01c0380b00a0040180101a031e44be97a01c0180101a01c018010120440880300e03c0880d01a0440f81102200c0880f0220440680d0220440880b00a00401801022041ad = true := by decide +kernel
theorem c304 : R 304 8 0x4038069e53c40380c9de01c0c80d00e0340380d00e07c0680701a0740381901a01c0680701a01c0f8112a201c0c8110220340880d02207c0681f03e09c0681d03a0340f81f04a0340f81e9a12ec0181500600c0d80300e00c028030053b40180303600c034e90060140181500603c014e50060140180502a01c0e8a303a41c9282d0393816a28703a2d9e48030053b40180300625c0180300600c0181500600c0180300600c0787d0120140180300a3fc028a300a0b4024eb0093796928500a2c9ad80700d3a44b80d00600c0680500601c0a8090fa00c0380500e0343680d14629c1680c9ba0316880c9ce0346f2c09ca0243e80302e0140181700605c0b80502e41c7f811146044168109b6041678109c604459253032062704df0313740c83d0320f40c88b03a0641e81907a0641e81911536c2783d09e0f42788b07a22c0f81f04a22c1e88b114cbc038010013640680101a0a40080d00e0040080100601c0a80700e00c0180d096034a292505a0326a80c8fe0316680d1e0c0a6c80100e0240080301200c7f84b05935a6947c5962c8b0 = true := by decide +kernel
theorem c312 : R 312 8 0x141c018032d201c0180301a01c0180302204408811006044084e30220440681103e0340881109e04404811022034082eca0a01a818010020040380100612c438610c208a452d90445da8180100e004018470960b280824910b5c1211e9fe004018010020040182f0ae1841c82290ca641114a9fe0040380900200c018470953f416824908a5c1214b00e034038029f60340380c9ee00c0680701223c018030060342580d28a4941680c9e60325d80c51a034782aa9f623c0380914200c048ff0960b27c4f0970a2c5914b00e01a7b88f01a00c0080d00600c038150122840180700e0140380301a1b4068a312e0b4064ef0193d40628901a37976 = true := by decide +kernel
theorem c320 : R 320 8 0x100600a8a80300200401803002004008010060040180302a01c0180100e00c0286d00a0bc0282d00a09402519018aac0282463201c0380300201a8b8030194540080501a02c0080300e0040180702a01c038030060342580d10e1841680d0460324c80c552034113450060040380101200c2384b05944c1249654e0909a800a220044780709621c1682297d4314e82223d444038a100e01c3684b05a0925e50e5360908f50d00600c0880700600c0680700200c088010160440880d00600c088112a20440880d02207c0681102203c028050220340681065e002854e500e12c4382d0452396e507044422858070fa01c3684b05a092462daa1209084 = true := by decide +kernel
theorem c328 : R 328 8 0x203406526a4a0040180700202c0080d01a00c0180301a05c1280700600c06811006034064f501a0340680d03e0340680d01e0140280d01a0340639d00202c00801002004008030020040080101600400801006004008010160040082900600a6580102600401802a2a0140680f05e03c1c80f04603a9183455e08c1140b00600c0780ea4600c0780300602c0180300602c028050360140780f00600c0180300600c0280300a03c0c83300602c0180300600c0280300a03c0180b00600c0d8050093240280f0320ec0180b0120340280f00602c0480f00604ad680d00200400800a160040680c9d20340680d01a024068170961841681704605a508165c605a8f817044a540180700601c4b84b0594841249e5c14741211f00e01c008010020040080100200c0381500e01c0180301a1b40684b0220b406823019274062df01a0894a80d01947a8e80300601c0080d00600c0180d02e094038030060940880301a0327380d01a0340681f01a0340681d01a0240680d01a031ad5170020040480100600c2384b05946c1249a55a090a5 = true := by decide +kernel
theorem c336 : R 336 8 0x54b002024018010060142384aa920b29d4a8576090a55470020240080500211c255450594e4124a70484d2a180101200c0180100611c2554105a092522b904852a9f8030194f41280ca7600c0253900a094028010b052a9b534a6600400802a5203c01520a260440180100600c0653104a01c01802a02034018030093e2754d699a0329781f01a1640485901a00c0580500a1629685901a0329543701a004008010014440080d0193dc0680d01a0340680300605c2586105a05c1181698a05a9381656a05c112ab00a01c0080700623c2582ca52092615245660909a80700e004008070020040080100200c0381500e01c0180301a1b40684b0220b406823019304062b101a08955 = true := by decide +kernel
theorem c344 : R 344 8 0x55d00601c0a802ab605c0181702a00c0b81700601c0b81702e4b4a481122e044b38112ce04412810612044122c100153aa6801002004048010055640182f0ae182ab82296cb24111a30020340580101a01aa780101a02c0080d00e02400802aaa0040180702a01c038030060341780d10d54aa880d0460325a80c58e0341135b002004048010060240184b0ae0b29b822964b141114b0020340080100200c238250594d4124b05860909a54f00200400800a0552c0051101600a85546a86004014fa9d93626780300665c258610594fa9982304531a572e458208c11318a9a00404801006024018470960b29e822958afc1114b00e0040280b00200c038070020040080100200c0381500e01c0180301a11c0684b0220b4068230192ac062bd01a08976 = true := by decide +kernel
theorem c352 : R 352 8 0x8090115bc0080100e0240280301203c048030020140180901e0240383100959c0280301203c048030120140456300a00c0480f01201c1e80500a0142c8050120240e8090120140780900a03a5d8090060040481301200c00809026034048050115840180101204c0680900a0140d8030020241480705e01c1c8070460598a806ada01c11807044e7404808ada0240080100a00c0480f01200c0280301203c048070620140280301203c0480501a0140455f00a00c0480f01201c1e80501a024048010120240e8090120140780900604a3c56b002012b48010015740082f0ae1843082262608c11160ad2004028011ae002ad80108e20c1c567048c44128242c200c0a80300600c0380300a00c0a802aca00c0180300958401805006054018030095740280302a01c0181503a45c0e92d0c20e40e82261cbe40e82276600c0156500600c0280300600c0180302a00c0155b00600c0180301e0140480500600c0294900a45c0283900958c02824618bdc028246b60140256100a00c0180300a0140180502a0140280300a01c0280300a05402805012224049170120e404825018c2c0455f01209197 = true := by decide +kernel
theorem c360 : R 360 8 0x200c0157f00600c0180302a00c01802afa0140180300600c0281500600c028030055740282f00a15c0286100a184028226bcd6c028226b600c0157d00600c0280300600c0a80300600c0180500600aad80508e0142580505a012bd805048d71ac805048b040180300600c0157900600c0280300600c0280300600c0180300600c0282f00a15c0286100a184028226a83b4028225da00c015790060140180300600c0a80300600c0180301e0140180500600c018030060142380505e012bb80505a014123521d60141234500e0140157501a0140180700a00c0180500e01c0380502a00c0684b01a21c3082d01a08c0634901a08c068225815d4038030120140480308e12c16573048d1c128242960140180100a02ab48030020140580501200c0292f0060040280b00a00c025650060040280b00600c0482f0120e40456f0120898c30101208c0482276600c0192f00600c0180300603c018d700600c0180300a11c0282f0095c40283900a0918b2ff00a0913f = true := by decide +kernel
theorem c368 : R 368 8 0x8050096340280300600c0280300a054028050060140a805006014038050060140a805002014028150060243680905e0241680904a031be808b22024123c90060540180302a00c0180300a00c0281500600ac780300600c0258d00600c018050060140a80300e00c0a80502a01c0e82f03a15c3082d03a089bd10103a089fa803006014018030060540180300600c0180900600c0180300a11c0282f00a0b40258b00a091bc0ff00a0915580300600c01802b1200c0180500600c0180500600c0280300a00c0180505e0142b8050c201411805044db078805044bb401802b1200c0180500600c0180300600c0181500a00c018030060142380505e012c380504a0141236a1de014122d700a0140180501201404585006014028030093940280300a05402805006024178090ae02416809044da1b2808b020241130300a012c28050060140a80500a1f40280300a054028050060242380905e02416809048d99b1808b06024122ab00a012c080500a0140280902e024028092d20140a80500a014028090220240280903a0140a80509e0140481107e13c0480501213c3981102138c0481d0e622c0281b01213c0881109e0fc0481d01213a7e = true := by decide +kernel
theorem c376 : R 376 8 0x4028030096d40180502a0140280300a00c0280300600c0281512e014028030120bc0482d0116cc04824724e240459b0120918c8050096c4028050060140280300e0140180502a014028030121b40482f0120b404823018e1c045a5012089558030060540181500600c018050060140180300600c01805006014018030060140180500601c0181500a0540381d0da0741784f05a0741139070a074113c900a012d780500a00c018050060140a80500a00c0380500a00c0486d0120bc0482d0116b40638301168c048de58200c015ab00600c0180300600c0180300600c0180300600c0a80700a01c018050da0141780505a01412804b52031c0805048c6404808b4e0240480701202403837012014045a501201c128050120140480501a02402808b460240382500a0240680103a02402809010d6c02804b4167ace804b360140286300a024038210520240280903e0d40280500a014048070120140481cb320940281500a014048050120140482500a10c0680c9ce0240e5971160140d808abe0340681d0360240e808b295ac01802b1e00c0180300600c018030060040180300603c0280300a00c0180300a11c0282f00a0b40259300a091bf10300a0918c = true := by decide +kernel
theorem c384 : R 384 8 0x175c0180301200c0180300a01c2384abaa0b2e482473a090bb80300574c0180300600c0180300600c0180301e0140180300600c0180300a11c0282f0097440282d00a091cd10900a0918180500973c028050120140280903a014028050097340280904a00c0280500a0240e80500a012e5808b920240280500a0241280300a16401805008e7402804b8d712e180500a04c0980500a022d9805012012c580909e0540281300a0140280900a024028090397041280502a012c3805012012bd80900a0240e814ae6012758090396fc45805036022b14ccb7a1640281b012074045bab5a0140280300a00c028030060140180700a00c0281500a014018090da0241780905a0241280c72e022dc809048b040280500a0140280300e0240280500601c0280300a054028050060241780910e02416809046031c7808b42024112d700a00c0d8030060140280500a024038050120140480500a01c028050060243680904a0249180904a031c6808b3e024123030096dc0280500a0240380900a0140280900a022c28050120140680c9d2024025af011584068090096ac8a82f0c20b411822728e2ad359d046089ce = true := by decide +kernel
theorem c392 : R 392 8 0x40180300978c01805006054015df00600c01804b6e00c0280302a00c0180f0097a40280300e00c0a80502a01c0e82f03a15af35e503a089d611903a089e480500978c0280300a0140480300a022d880300a0140180700a00c0281500e014018090960244380905a0241180c756022f0809044d140180300600c018050060140180300600c0180301e0140480500600c0180505e0142b80505a012e3805044ea08a805044c0c0180300a00c0180303600c0180300600c018050060140180300600c0280300600c0284700a0940282d0097140282474c44c0282468a00aef80300600c0280300a00c015890060140157d00a00c01802bb6012c25d700a00ae95750053b40256499e4541786105973ae1823044e9088823044f2401802bba00c0180500600c0180300600c0180f00a0240280300600c0284700a0bc0282d0097340282274443c028225da00c0181500600c018030096d4018050060540181500600c01805006014018030060140180500601c0181500a0540381d08e0741784f05a074113a021a074113f500600aed8030060140180300600c0180f00600c0180500a0140180300a11c0282f0097640282d009729cf10b00a09176 = true := by decide +kernel
theorem c400 : R 400 8 0x200c015ff00600c018030057f40180f00a00c0280300600c018030060540180f00a00c0280300603c218050060140181102200c0980b00a13c089510060fc218d3022042fa44d032062fd5f90317dc0c83d0320f40c81d0320f40c83d0320f40c5f509e0f42783d09e0f40f82707a07a682ab006004008030060040180b00200c0180300200c0180300a00c0080300a00c01805006014178050c2012f9805046014113b42460141135b00a012f980100200c0180500a024028050060040180300a0140280906e00c0180501e00c0280500a0140180300a0140481d00600c0580900a01404805012074018050360142c80300a01252805002004028050020040280500a0040680100a0240680900a01404805006024178090c202411809046059d9808be20241131900a012f88050060043180300a0140080100a00c0180300a0140280906e00c0180300a014028030060340280903a00c0180b0120340280900a0240e80300a06c028050020140246300a014018050060140280300a0140180502a0140180700a00c0281500e014018090da0242580905a0241280c762022f7809048cbc0180300a00c01802bbe00c01802bba00c0280300600c0280300a00c0180300603c025ed00a00c0180300a0bc0285700a184025eb00a089d711b00a089e4 = true := by decide +kernel
theorem c408 : R 408 8 0x400801002004008010020840080100200c018031fe00c5180305a00b0b802c02009df80516494c00801002004008010020030a801002004004e500623c018a300641c018390057fc013cb0058445b8b652a004006150020040080b0021f4018a10063fc018a30060e4015fd004f240161314e2c9138030058440180300600c0180300a00c029c700602c0180300600c0180300a00c0280f00602c0180300600c0584300a00c0284309e044084e300a10c278e10220440280f01e0440e80307d2940783b01e06c0a83d02a0640780ec1e03c0d60902a0f40a60303203c1d5ff01e0f40781901e0f26a81b04e09c1e83cbf4c0c0180301e03b0780301e03c016070060140160100a00c0780301e00c0180f00603c0783b00600c0280300a00c0180301e0140180500600afe80302a0141e804c1a0140c80301603b058089a600c0580b012022fc53f00600c0d81ac1200b03803006054078050060140180300600c0180302a00c0781b0760140180500600c01802bfa00c078050060140180d01a00c0980b00a13c066050060a40d82701a032fb4bb00603c0181500603c0180f00606c0180f00a0640181500600c0a814c0600b0080300600c0a80902a0640280300600c0180300a00c0280300600c0480500a00c0480700602c0580901206252 = true := by decide +kernel
theorem c416 : R 416 8 0x40080b0020040080100200c008010020040080b0060040080b00202c0061500200c0162d00a00a768049b203c5180f07203b1480ec1cf51e38b716cecc01802c5a004008030020040080100200c0180f00200c0180300600c018051fe01451804c5601416804c18f49e2805164c0c0180301e03b1480300602c0580301e00c016230060140161700a03c0780301600c0180300600c0280300a03c0c83300602c0180300600c078050060140780f0120127580501e063138030160226b8051be00c1480903a00b125970020a40080100200400803002004008010020030a8010060040680c9d2034068030198841a8a324a0e41a609068f441a61d16e2d9a28010020040580100202c00801002004008010020040589711e00c5180307200b11802c0e009e7802c36724592c100e01b1088f002004018050020040080100a0040180702a01c0380100e00c0686d01a28c4b82d0198140661f018f34068de63200c0181b0358740161b00600c01803006084058050060140d80f00600c0180300600c0280300a03c1b83300602c0180300600c0280300a2cc0180b01a032738050360741d80d01a0140d81b01a07401618a260040580100208400801002004008050420040080b002004148010020a400801002004008050060140181500a01c0d8a303641c9282d03580c0d3c103a2d9ef = true := by decide +kernel
theorem c424 : R 424 8 0x4008010020040080100202c00801002004008010020040080100202c0080700a01c0180309600c4380305a00c11802c6e009f380d044d6c01802c6e00c0180300600c0180b00a00c0280f00602c0180300600c018030160140180501e00c0580300600c0580300a0440f80501e00c0580300610c0280d03e0140784f07600c0580d0260340180b0160340780d03d5ac0080b0020040080100200c00801016004008010160040980100600b188010020040080b0060040080101600c015790093fc0782f01d8d40783901e089f114504608a1080300603c0763500600c0580300600c0a80300a0140780501e03c0180300600c0180300a00c0280f0320cc0180b00600c0180301e0140180501e00c0580300603c02804aee0140781907600c058089fa01407803016024078030256b401802c62004008030020040080100200c0180f00200c0180300600c0180508e01417804c6601416805048f80a1805048c0c0080300200c018030058c40080300602c008010060040180300600c01803006014178050ae014308050c2014113de2820141132f0020040080100200400813002004008010020040080b002004008010160140080500600c178030ae00c1c803046009ee802c5e0241135b00600b1780300600c018030060140180501e00c0580300600c018030060140180501e00c0580300600c0180b0860240180501e13c0180b00600c2180500a13c0280f09e0ec0180b0120442780501e0fc0481d01204aaa = true := by decide +kernel
theorem c432 : R 432 8 0x80300600c0180300600c0180300a03c0080301600c0164700600c01805006014078010060040080300601401805006014078010060040280470e004058010160040580ac860040080100204c0080300202c0080b0020040080b002004018030020040081300200c0080b002004058030055fab550501e15c0764501e184078227fcfe4118229760040580ac860040080100200401801002004028010020040580102600401802c820040080b00600abe568a0603c4180f07203b1e80f044ff1fb823044f2401802c8200c008030060040180300200c018d700a11c0284b00a0b40263f00a091fd3f500a0913480300603c0763d00603c0180b00600c0180b0060140181300a03c0780301603c2980300600c0180300a00c0281900600c018090060140781900600c078050095ec0281900559a808050b200c048030253f400800c7200400801002004058010020040080300200c0184700612c0182d0058ec01825004fc40282452a0040080101600400801002004058010020031c801002004028030020040180100600c178030ae00c308030c200c118027de0141134500202c0080100200400803002004058010020040081300200c0080b0020040080100600c0080101600c0181500a01c0782f01e15c0782d01e089f414903a089fa = true := by decide +kernel
theorem c440 : R 440 8 0x100600c0980300602c018030059440180501e0540180b00600c018030060140180503200c0580300600c018130120140280f01e00c0161700a012c580503200c0451300a00c0580903a0225280102600400801002004018010020040080102600c008010018540080102600c0258501142c01804c9e054178150720541141081605325823044e7401802c9e004008030020040080100600c008030060545080300201c0180508e0141780505a01412804c9903a04805048c0c0180301e03b2580300600c018030060140180501e0640180300600c0180300a00c0280f0320cc0180b00600c0180301e0140180501e06401802c260140258300a03c0c83b00602c0450900a1640980903a00c0953f002004008010020040080100204c008010020040080100202c0280500600c178030ae00c1680304600a03802c8e024113030060040080300200c0580100a00c0080100600c008030060544780300201c0180505e0142b80505a01411804c9103201805044cbc02804c920140280500a0240b80900a024078050160140280500a0240880900a024078050160140280902213c0481300a02407805016024089510120142780901e1cc1d8050360242781102203c0281b01204c0953f00603c0180300600c018050060140780301600c0780300600c018150060140164700a03c0180b01e09c0180300600c0580f00a00c0280f03200c0161100a012c080501e0641d8030160228380501e04c0481d00604aaa = true := by decide +kernel
theorem c448 : R 448 8 0x100a0140c818cc20140c80500a0140780f012014048190320240280500a0140280900a0240c83d0fe0140780900a0140280900a0240c80501e0240280701a0240c8210120140d80707a0140a80900d97a7e809011974048030060040480500a00c0480706201402803002024028050060340480900e0f40280500a0232d8090120040280d0120040937100200409812cb2004098010020040080102600409821006014008010020040080100204c1088100202c018050020040080100204c0080b00600400800c320040982115a004058030096540181d0160240651300600c0780ecae00c0180b00600c0180300a00c0280f00602c0180b00600c018030060140180501e00c0580301600c01802c760140280f00a03c0780300603c02804b260140781907600c05808a36014078030160240780302565c0180303606b2a802ca600c0180300600c0582901200c0280f06a00c0580300600c018030060140180501e0dc1980301600c018030060240180501e00c0580300606c02804b220140781d07600c0580901a06c0280f01e0240e80902570c0080b00200405801002004008010060040080b0020040063900600c0580100202c0081300200c016310020040580300563c0251701e0bc0782d01d95c078228385541182289a004148010020040080100204c008290120040080100200400813002024008010020a40080105200c0258d012034058090094541a82f0c20e41a82306906c1a65504608a1b8010020041480100202c008010020040080100200405801002014008030060bc01839005944018250050640165301209181 = true := by decide +kernel
theorem c456 : R 456 8 0x100600c0780ecc600c0780300600c0180301603c0280300a03c0c80300600c018030060140180501e0641980300600c018050060140780301600c0181b00a012d280501e0641d8030160240680501e04c0481d00604aaa80300603c0766d00603c0180300600c018210160140180501e03c0180300600c0180300a00c0280f0320cc0180b00600c0180300a00c0280f00602c01803036014025a300a03c0c83b0120340281b0260240e80302555402804cd60140180300e014028050120c40180300a0241280300600c0280500600c02804b46034028050120940180301a0140481d00a0340080500a014073df00603c0180300600c018050060140781904a00c0780301e00c0780301e00c0a80301606c0281900606c0280f03200c018030060140180501e00c0580300606c02804b420140781907600c0580901a0140781301207401812b0200c0780b08a00c0180300600c058050060140781900603c0180f00603c0180f0060540181b00a0640181b00a03c0c83300603c0180300600c0280300a03c0180300606c02804b3e0140c8030120340280f02602401812ad603b3480f01e03c0a81b03206c0c824cce03c0781501e0640781904603c0a834c3a062f859d0319840756ca3e0dc19832cba0532c34500603c0180300602c0766500600c0180300a00c0281900602c0180300600c078050060140c80301600c0180f00600c0580b00a0140280f00602c01802c360140259b00a06401808a3a0140781301200c0951300a0640280500a0140280f032024028090320f40480501e0633180500a0140280900a0240c80501e0240280500a0dc04808b320240c83d0fe0140780900a01c0b8090320840480500e0c40281501201a7e = true := by decide +kernel
theorem c464 : R 464 8 0x10060040080300600c0180300200c0580100602c028070060140180100200c008030060540380300201c0180505e0144380505a01411804cee03214805044f7c0180303a0040180300600c0180300200c0180500e0140180100600c0380300200c0286d00a0940292300a0940267501909c0282468a00b4280300600c0180b0060140380501e00c0180300602c018050060140780300600b3f80501988402802b560141480d00a06c0691505e184168230459eb3943884a08c1144d00600c016830020040180300600c0180500600c4780300200c0282f00a0b40268100a0940267086d08c0282458200c0167f00600c0180300600c0180300600c0180300e0140380300a1b40282f00a0b40267d0099e40642100a3796b8050099ec0280500a01402805006014028050060140280500a00c028050099e40680500a024128030120340280d0060140280e65e01402676ce99cc0267100a0140280900e0a40481300a024078050160140280500a0240380900a024078050160140280900a0240980501203c0280b0120330f8090096a40480ecde0ec0281b0120740680d01e0140d80902604acb80302a00c0180300600c0280300a0540e82500600c018030060540180f00a00c0281500604c0180306a00c0a80301e0533680501169c0281503a08c0181300e05c028350260cc028190119ac0382300608289 = true := by decide +kernel
theorem c472 : R 472 8 0x40180b00600c0180300600c0180b02a14c0280300a0740180b00600c0180301600c0180b0160140180502a03c01802c4600c0181500a022d980503a00c0352100a04c0180b00a0234080501e00c0580700544c008130020040080100200c0080100200400801026004018010020041480100204c01804b62024068030094540a82f02a0e40a82306904c0a663046089e480102600400801002004018010020040080100204c0080300200400829006012d780901a00c0268f02a0bc0a839029a441a4310299b41182270e00c01815029a440181500600c0a80f00a00c0280300600c018030060540180f02a0ec0280300a00c018030060540180f00a00c0280300e034028030260140c808d1a00c0980f04e01c018209760140080100a00400805006014008050096bc06805006013478050020340280500a0241780905a02411808d1605a17808cd60241134500600a8a803002004018030020040180100200c008030060540380300201c018050da0141780505a01411804d1203216805044cbc01802d1e00c0080100600c008010020040180100600c0a80700600c008070060143680505e01416804d1a0134380c8560146f32f0120234580900e0240080300202402808d1200c0080900a0040180101a02402808d0e0240180702a0140480300a0040481300a0140281b002001ce = true := by decide +kernel
theorem c480 : R 480 8 0x80500a0640c6a700a0140780f00a0740280900a064048190320240280501e014028050120140481907a1fc0280f01201402805032024028090320640480500d4bc0469f00a03c04804d4a01c1e80502a024036a2a7e014026a100a014008050260140280900a0240780300a014048590060140180100a0140480500601407804b7a0140469f0060140180501d4b4018010161640180501108404808d3a00c018070020240480500a00c0480f0060240383100a01401809002024028050060240480900e0f40280500a0234d8090b201402699012004093df00200409812d2e00400801002004008010260840180500200400801002004008130422040080b006014008010020040980301e054018010020031280301e0541d80101600c025bb0061640080b0114aa7e803006004008010020040080300200c0181500e00c008070060143680505e0141680504a0134a80c876014122c100600c0780301e00c0180300600c058050060140780301600c0180300600c018050060140780301600c0180300602c0280300a03c0180b00600c0d8050096e40280f0320ec0180b0120340280f0260240e8030254fc00801002084008030020a4008010260040082900204c0080300a00400829002004098030096dc0480d0060134281505e053498150460d21a814cd208c113df00202c008010020040080100204c0180100200400801002004018010020040580100202c01802b6a01401803009a0c0782f01e0e40782301d0cc0a665046089fa = true := by decide +kernel
theorem c488 : R 488 8 0x200c0180f01daa40180301603c018030060540180500603c0280f03200c0780300600c0180300a00c0280f0320cc0180300600c078050060140780f00600c078050097340280f0320ec0180b0114f40285500602c0481d00604acb80300603c076b300600c0180302604c018150060140180f00a03c0a80300600c0980300600c0280300a03c0c83b00602c0180300600c0780500972c0280f0320ec0180301e0140180501e0540453b00a53c0180b01206401812b2e00c016b100600c0780300600c0180301e00c0180500600c0180300a06c0080300600c0780300600c0780900a00c0285900600c018050057240180502a0029c80300200c108070011e402804d5e00c0180501e0140280900a0140280900600c028050120940180300600c02804b9600c028050120740280500a0240280500a0241280300a1640180500a0140d43700603c0180300600c01805006014078190b200c0780301603c0180f00603c0181500603c0281900603c0280f03200c0180300603c0280300a03c0780300603c02804b8e0140781907600c05808a6e0142a8030160240e80302565c0180f00602c0180300602c0180500604c0280f03200c0580f0a600c0780301e00c0780302a00c0780503200c0780501e0641980301e00c0180300603c0280300a03c0780300603c02804b8a0140c8030114d40285900602401812b5a03b5680f01e03c0a80f03203c0c858d5603c0781501d8f40c80f0320cc1d81501d8a40c5f2b860635380eadd4cb5085501da740a6966b60140280f0320140280503a014048050320240c83d01201407818d520140280500a064048050120640c80903201402805032024045c10120641e87f00a03c0480500d4c40485900a03c0480500e0c40281501201a9f = true := by decide +kernel
theorem c496 : R 496 8 0x10020040180300200c0580100602c0180300600c02803006014018010020040180301e0040180300600c0180300a0bc02857009aec0282d00a08a2317100a089fa80100600c0080300600c01803006014018050060040180100600c018030060142380504a0135c80505a014124442de0141231900602c01802d9200c0180300a00c0281b00600c0580300600b63804d8600c0180300a00b2080502a00c02802c5a014015d300a4baa191505dafb5b86105a08c114422da08c1146300600b6380300600c0180300600c0180300a00c018030060142380505e01362804d7a014164402d6014122ab0020036180100200405801002004058010020040080b002004008010160140080500600c2380305e00c1c80304a00a1f802d820241235b00a0135f80500a0140280300a0140280300a01402805009af40480500a0140280300a0140280904a00c028050060140281a632014026bad71adc0280500a0140480501204c0280901e0140580500a0140280900a0240280901e0140580500a0240263f01204c0280901e014058090098ac04804ba2024076b50760140d808ae15040480f00a06c048130256040180f00600c018030060140180501e0642c80300600c0180f00a00c0280f0320cc0180f00603c076b3006054016b100a064026af00600c0780500973c0280f03208c0180b0114fc0285500602c0482300604a94 = true := by decide +kernel
theorem c504 : R 504 8 0x40180301e03b6e80301e03c018150060140180f00a00c0180f00600c0780301e03c1d8030060140180500600c0180f00a00c028030060540181500a064026d700602c0785301152402803016024018129fa0040080100200400801016004008010160140180100200400801051b54005d6a8e00c41802db600c1c802d6200c118028a208c1134500600b6d8030060040180b00600c0080301600c0180300606c0180100200c0180501e004018030060540080301600c026d300200c2c802baa00c0280f0015140080100a0122680100200c0180100200401802bb60040180300600c01802db20136a80300a00c0180300a0bc026d100a0b4026af00a08a2717700a089ad8030058c40080100602c0180500600c0080100600c0080100200c0180f00200c0180300600c0180508e01417804d9e01416805045130ba805044e7401802db2004008030020040080300603c018030060040080100600c0180300a11c0282f009b5c026cd00a0b22517300a0918c6d50060040180100600c0180300a0042384ada5b2c16824892090d1805009b44028050120040280301203c0080500a014026cf0060040280100600402805009b34046cb002024098050060140a80500a00c0480f0060140180300200205 = true := by decide +kernel
theorem c512 : R 512 8 0x100204c00801002004108010160041080101600c008290020040980100202c0080101600c028010020a40080102600c025e301a03401804dd205443814dd6054118348c20537282304523c01802dd20040080300600c00803016004028030060040080300200c0181500e00c008070060142580510e014168050460137380c8be0141138700603c076e500600c0180300602c078050060140781900603c0180300600c0a8030160140181b00a03c0180b01e09c0180300600c0280300a03c0180b00600c0d8050097840280f0320ec0180b01a0340280f0260240e80302565c0080b0020040080100200c018010160040080100204c008030060540080100200401801002004058030060540280701e0bc0785701e0b4078228b860c0e8227ea004008010020040080100202c0080100e004008010020040080b00201c0280700600c2580310e00c1680304600b718028b6034113450020040081300200c0080b00200405801001b84018030020040580102600401802d920040080b00600aef804a9e03c1780edbe03b5680f045158be823044f7c0080b0020040080100200c008010020040080b006004008010160040980100600b1880100202c01802bba012a680f05e03c1c80ed5203c114542f608c113df0020040080b002004008030020040080100202c01802bb60040080b0060040081300200c016d900952c0782f01db740783901daca29179046089ce = true := by decide +kernel
theorem c520 : R 520 8 0x1002004058010020040080100200405801002003708010020a40080100202c008010020040580500600400821002002f65590060bc01857005c040186100608c0146b04608a2680100200c0180100602c0080300a00c0180300202c0080100600c0780100600c0180300600c0180505e0142b804dfe0141c8050451a0c6805044e740180f00602c0780300600c0a80300a00c0780501e0640180f01db7c0180b00600c018150060140180f00a03c0180b01e09c0180b00604c0181500603c0282100603c0280f01e00c0180f00a012f580501e0641d803016022ab8050aa00c0580903a00c096470020040081300200c0080b00202c008010160040081300200c0080b0020040580300603c0080100600c0280901e0bc0799b01dbf4076f48cc6240c8227920040080b0020040080b0020040080b002004006e1002004148010020040080b00a00c008010020837c800bd15540182f00615c016fb005bcc0182300519411822816004008030160140180300200c058010060140180300200c0180f00200c016f900600c01803006014178050ae0137b804de20141146230e0141139d00600c018150060140180f00a03c0c96d00603c076df00602c018030060540180500603c0280f00602c0782700602c0180f025bd401815005bcc02821009bc40180301e014025e700a03c0c83b00602c0455300a1540180b01207401812bb202c0580add602c1080b0a6064296ef01602c056930160840585303202c2980b01614c09812bca03c1d8130415437680f02a05197 = true := by decide +kernel
theorem c528 : R 528 3 0x200c0180100200c0180100200c008010060040180302a01c0180100e00c0286d00a12c0282d00a094027050191bc0282460600c0180f00603c0180300600c0180b00a00c0280f00602c0180f00600c0180300602c078050060140781900602c0180300600c0280300a03c0180b00600c0d8050097bc0280f0320ec0180b01a0340280f0260240e8030256040080100202c0080100200c008010160040080b00200409801006004058010160040080101600c0180f0020040180100a0240782f01e66c0770301e72a3618f03208a10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (cs c120))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c128) (cs c136)) (appendSafe (cs c144) (cs c152))) (appendSafe (appendSafe (cs c160) (cs c168)) (appendSafe (cs c176) (cs c184)))) (appendSafe (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (cs c216))) (appendSafe (appendSafe (cs c224) (cs c232)) (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c264) (cs c272)) (appendSafe (cs c280) (cs c288))) (appendSafe (appendSafe (cs c296) (cs c304)) (appendSafe (cs c312) (cs c320)))) (appendSafe (appendSafe (appendSafe (cs c328) (cs c336)) (appendSafe (cs c344) (cs c352))) (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (appendSafe (cs c384) (cs c392)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c400) (cs c408)) (appendSafe (cs c416) (cs c424))) (appendSafe (appendSafe (cs c432) (cs c440)) (appendSafe (cs c448) (cs c456)))) (appendSafe (appendSafe (appendSafe (cs c464) (cs c472)) (appendSafe (cs c480) (cs c488))) (appendSafe (appendSafe (cs c496) (cs c504)) (appendSafe (cs c512) (appendSafe (cs c520) (cs c528))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 8 0x40580a0fe0283e80b04e02c0580b0160483d80e0f202c1380b04e02c0580b01604c3880f08202c2280b0921003b80b09202c0587109219c2094301604c3804901e1ac0584002118c0780e0ea0383980f01e03c0a0710301bc0c83301e09c0780f01e03c0a84103216c0c83301e09c0780f02a104a185b0921ac0a84008e0601c85b0320cc078490b403c0c86b08219a3c80b0141b40506b01609c0580b01602c0906901c19c0582701609c0580b01602c0987101e1040584908a264058270e219c0584901602c3880b0b6124358130e01140786b0140b8064790520a03206305218c2282904e18c338290ea18c1482b05218c1486308a0a4138630ce0a4678630520d4148710920a4248630ce0a4678630e21043882a0c218c228632ba19c1a8650c619c1a82a0113982f05c0b41602b8670ea1982a0520a21982786719e19c6786409812c678660901182204208219c32006008aac1d83a07c0f41d86507632c1d87f0760cc1d90f0761fc1d87f0740ec350390d61fc3502c0061fc320371d40d16081b0340c81881b06a06c1a81b05606c1b83303609c1a81b06a06c1a81b06e06c1b83303609c2081b06a1042d02f06e1ac2084906a0d43282a05a0d41b83306a19c3202b05617000478050098120220420ac0f82a03c0741382a0360a80c82a02e0ac3c82b08a1e41382b0f20ac3c82b0f0054240130920a80800e01a0ac2200b1320ac2282b0540200300505400c1582b0b800252 = true := by decide +kernel
theorem c8 : R 8 8 0x101609c0582701426c058270161140582703a1740582701602c138261320284b80b01602c14827102074c980b01602c0580b02602c0780b01602c1407a0e01a4098280aa03c1d82903406a5280f01c2540780f01e03c0a81d3260741383301e03c0780f02a0740c81d0320cc078270ba2640780f02a03c0c80f0320cc0784902a0a8298191960dc0c83301e1141582b0320cc1509291e02c1380b04e02c1309011e02c1380b04e1144c80b04e0a43380b04e02c0582704c2340508b01602c058290160741383301602c0580b02602c0780b01602c140780dc19c098280a203c1d8290340627380b04e02c1380b01609c0580b01602c0980b01e02c0584501609c0986701609c0786b01609c0582708a02c0581301603c0580b01604c0580f01604c1404f01e0ec0581a02d1340582701609c0580b04e02c0580b0160a40581d01602c2480b04e02c2280b04e06c3280b04e02c3380b01602c1482710206c3280b01602c148710821c40982919e03c1d8290361e23c80b04e02c1380b01609c0580b01602c1480b03a02c0584901609c0582708a2640582705219c058270161940580b0160a40581d04e0cc0580b0521042d8410260a02680f0760a40d87891e02c0508901609c0582701602c0580b1a604c0580f01602c1380b04e02c0580b0161240980b01e02c098670161240708701609c0584908a04c0580f01604c148cf01e1ac0581b0f11e40981210a04c09813026084148210ce04c1381505204c098130260841482110204c1381505204c0987109219c0a87104218c3382110204c248661060501d86306a0ac0a86b0542023c = true := by decide +kernel
theorem c16 : R 16 8 0x101a0307e0fb01a05c068161f20340f8170560340d81701a05c1580c1ee05c0681701a05c1580d0f205c1a80d03605c068170560343c81701a1407a8501e61442085108205c288501e21407781705605c1582a1da05c1a82b0ca05c1a81702e0ac150eb02e0ac150e902e0ac0b82b05619c0b82b02e0ac150e702e0ac150e4fd0388700de1b836c1581e1b207c158241ae09c150d505434c158790561e4158810f209c158790561e0680ce19a318658490543241582a18e0ac400c524e0ac2282b054308600bf0561742e82b0ba0a85e4fd01609c1380b01602c0581301603c0580b01602c0581301603c0580b08a02c1380b08a02c1381310202c1380f06602c1380b01604c0580f01604c1405f01e0ec0581a0510dc05827092264058270161140582702619c0582701e1740582701609c1380a16202c0580b02602c1380f01609c0584501609c0584501609c0988101609c0783301609c0580b02602c0780b0260a02e80f07602c0d026aa82e85c82708a0985b82616a098590af04e1141309f04c2604a82611a110440840fc1d0368800c816c1903f0880c8122ed016028590b015e02c1382701602c0980a12e03c0508b0161140580b08a02c130ac15602c0581301603c0580b01604c0580e0e602c058450142a413959026198530a501e0c8510a10241882c80e07a02818022a5202c1380b04e02c2280b04e04c3380b04e03c2e80b04e02c0582701609c1380b01604c0580f01602c0580b01604c0580f01602c0581301603c0581305015c0783b0160681044d0260484f81302604c0982904e2040a82902604c098130420a41088102609c3389902a0a40981304204c108670261240a81304218c3382110204c228671320543286306a0ac0a83305427252 = true := by decide +kernel
theorem c24 : R 24 8 0x40680c32063c0681706a0340d8170560340f81631a0341481701a05c1580d03605c0681706a0340d8170560343c8170c60341481701a05c1b80d0361442080d08205c1580d0f2144388510e205c288510b6144208170560d4328170c60ac338170560ac1281706a0d4228170c60ac338170c60ac338171ba0ac0b8370561740b8350561940b82b0c619c0b82b02e0dc0b82b05430ca418a310618c2183056078c017f03c5f41517b056090bc8a90545dc1587905619c3c1750561e41585d0f2628b98782e05b8b616b0545a0b38242ca164151630561989810f056090b08250561941514b0cc5041510d056174150c01d42fae181d038578ae81d06c56c0e83b0560741885d03a0ec1881d06e0741b83303a0ec1881d0621fc0e83b0620742d1590b61ac1585b13a0942d86b06216c1513f05442c1b8650ba264158250543a41882a2ae170aa52901a030a915101a05c0681629e0341481701a05c2d80d0360ac328170560340e81701a05c068170c60341481701a05c1b80d0360ac328170620340e81701a1443885029a05c288170b61442082b0ca1444e8510b205c158170c60ac3381702e0ac1514b02e0dc0b8350561940b82b0560940b83702e0ac1586702e0c41585d02e0ac0b82b05452436829050518a28290c60a4318290c631c148270ce264158290c60a4318290c60a43188105209c3389906a0a4388290c61c4318c70e21243389908050c318630ce198a086310218c228671320a89f86306a1941585d0561709e58101a0309d13901a05c0681706a0340d81626e0340f81701a05c1580d0b205c0681701a05c1a80d03605c1580d0f205c068170560343c81701a1442080d0821409a85026605c2885104a1442c81706a05c1582a26205c158170560a89781702e0ac0b82b0560940b82b02e0ac1585d02e0ac1586702e0ac0b82b0542f3de12c2544a0931250560789112103e09c1511f0544741511b0561e4158450f209c158790561e4158782321243c8490544588a1130561141586622043c1582a21a0a88582b0561743282b0ba0a8734d101a0308410701a05c0681620a0340d81701a05c1580d03a05c1b80d03605c0681701a05c1a80d03605c068170620340e81706e0340d81701a1442085020605c2885113a1442c8170b61442081705605c1a82b0ca05c0b82b02e0ac1582502e0dc0b83702e0ac1510102e0ac1a86502e0ac0b82b0543fc0b82b054393de = true := by decide +kernel
theorem c32 : R 32 8 0x40180239200c0d83532a00c0d80238e00c0180300602c0184300a00c0280f0062a40181b0821940181b00600c0180300602c0184100a00c0280f0061c4018350061042882b006104028410b61ac018030061042084900a00c2080508200c0584109200c05803016104248050a05b40280f0b61ac0180b0a0534281330a2094280cf02a02c051c501609c2298d01609c051c301602c05812382038df80b04e1244c80b04e02c0580b01604c3880f08202c2280b0921c43380b09216c2486b01602c3880b09216c2480b09204c3816b01e1ac051021e54a40280437a0140280500a01409805052024068090560140d8090320140e80500a014028050260141480901a0241b8050360240c80503a01402805026014388510820ac0481900a16c0281300a18c1586701205c1580906e0142082a3760240c82b04a0141b8170c605c158090b6084638050820a8dc81706205c1580903216c35805056100db857006008da80236600c0d80300600c01803016008d880435e0140780315200c0d80303600c0180300600c058030820142880501e00c3880306a00c208030e2100d68030161042480508216c128030161042480300600c38803016104248510820ac028410b60940180b00602c0180b082124028502d20140785b0d600c058510e21408b8510b61406488300a010d58043520140280500a03c0284f0120140481900a2a40483700a06c0280500a0140280f00a16c04805012064028410120dc0281b00a0140280f0b61ac0285b0120142d80508216c3580501e0142d85a326024281670120644e82500a1040483700a104288410a0454028410b61242889d0a03c40485b0a20abde80300469c011a500606c0180300600c0180b00610c0280300a03c0185900606c0181b00600c0180300602c0184100a00c0280f0061c40184106a1940181b006104208490a20ac0184100600c0184100602c2084900a00c028410b61ac0180b00602c2084900a140b280501e16c35803016140a18502261442c8501ddef40d81a3446840d8350360d0cf81b10a0ac0d8370ca06c598350360d40d83508a06c628370360dc1981b19e1042084033a1042482b08216c598410920ac1513106e1942e8eb05619c1512f056174150c69fa09c1319a33209c228270cc65c2e19508a09c2282710233c198c5092124338483261243386621e1744c8eb0c83b16b = true := by decide +kernel
theorem c40 : R 40 8 0x200c0d803036008f680303600c1a80303600c0d8343d600c0581b04e0140d8370ca00c0581b04e00c0181b0347a4011e700600c0180303600c0581b04e0340d83700a06c1b82500602c0180300600c0180b00602c0280300a03c0180b00600c011cf004704061af00a0940185900602c0182903465c0280c2f60140781d07600c1480d0520308f80d03a0306a8c500606c0181b006068f21e300606c0181b06a1940181b00606c1a1e101a0ac0181b00600c0d81a3be008ee80300600c0181b00602c0d82700a00c0281b06e0cc0180300600c0180b00602c0280300a03c0180b00600c011cd0046fc0280300a2a40185900602c018290346540280c2f20140781d07600c1480d0520308e80d03a0307b82b00606c0181b00600c0d80300600c0180301600c058050060140780301600c1a80303600c0583509200c0581b04e01415803036014078370d600c0581b04e00c0d83500600c0180b00602c0280300a03c0180b00600c0180b00602c0280300a03c0180b00602c0180b03609c0280c2ee0140781d07600c0580d0520308d80d03a0306982b01609c0582701602c1380b01602c058290160740580b09202c1380b08a02c138290ce02c1381d04e0cc0580b01602c1480b04e0741380b04e02c0582908216c208130505d40783b05206c3c4bb00606c0181b00600c0d80300600c0180303600c0580d0060140d80301600c2080303600c1a80303600c148350ce00c0581b04e0140d8370ca00c0581b04e00c1580300600c0182900602c0d82701a06c1b8050360dc2e80301600c018030e200c3880d0a20142d80308200c0580305206c6780501a1e40280f03a0ec0182901a0a40687901a0740687913200c011db00606c0181b00600c0180308600c058030160140180501e00c0580303600c0d80300600c0184100602c0180b00a00c0280f00602c0180b06a1940180b0821240282b0061040280f0b60940180b03609c0184106a00c058030160140180501e00c0580301600c058410920140687900a03c2d86b00602c0682901a1e40681d01a1e42b8030047640180300600c0180b00610c011d700606c0280300a054018a900600c0180300602c018410060d40181b00a00c028150061c4018030061042084900a00c028150b63140187100602c01841080674018350060d42086500a140b880502a16c128030e21443885026a0142d8503aa00c388410921444e8501a1ef40580a3a602c0580b016028e880b04e048e780e39a02c0580b01602c2280b04e04c3880f08202c058130e203c3584109202c2280b08a1244c8130e05bc0715908204c63870396104248490803d268 = true := by decide +kernel
theorem c48 : R 48 8 0x200c0d8410ca00c0d80306a00c0d8030160d11580301606c1380505600c0d80501e0dc3280301606c1380303606c0121f00600c018030160d1008030160140181b00a03c0180b03609c0183500606c0183500606c0180b06a1140180b03609c0283700606c0280f06e0cc0180b03609c0180300602c0180b00a00c0280f00602c0180b00602c0d82700a030c480501e0741d8030160341480c2560340e80c1c27e1142270360d40d83444a06c132230360dc1181b04c8810e81b06a06c1a2024147fc0d8263e2068f483704606c131df0aa0d0ed1d83a4720e21bc3686ac111a72020d422835088688cd83632061c1b8322be08c1a8442a45189d1282120887e0dec0a00c0122043c8740181b03600c01803014820fe803016014011e700a03c0180a3ba2a40183500600c1a8030348690c80300600c058030160140180501e00c0580300600c05803014718e1805006014071a904a00c0580306a0090b81b18a00c051d63a20090a81b18a014152124220140783706600c2c20f0b200c05803014680cc80431c6140280e2ba0940180a2a05109c12620e0907d0dd31600c0d80303600c1a80303600c0583441a00c0581b04e01415803036014078370ca00c0581b04e00c0181b00606c0d80300600c058030160140180501e00c0580300600c0180301600c058050060140780301600c0180301600c058050060140780301600c0580301606c1380501860c0280f03a0ec0180b01a0a40612501a074060db05600c0183506882c0120900600c0180303603c228050060140a8191c200c1480300600c0180301600c0d80306a00c0d83440e0140180502a00c1480300600c05803016008eb8030820140180502a00c0980301600c1a83433e00c1a80306a0d43280502c6040281506e0940186302c53c0b13700a16c0b2050060a40d82702e0940b0d905602c052024007fc051fd01602c0581303603c4581b04e02c0580b01602c2280b04c7e8fc81303603c0d80b016028e880b09204c0580f01602c2280b0887dc4c8123185fc0715b06a04c631f43e606c138262083e29f80b04e02c1380b09202c1380b08a02c138290ce02c1381d04e1740580b04e02c0580b0160a40582703a09c0582701602c0580b02602c0780b01602c141b109e10c098282fa03c1d82903607a5d8050087c40280500a0140281300a0a40681b06e0240c80503a0140280500a014098050520240680906e0140d82b0ca0240c80503a014028050260140980900a024158050820240c80501e014098050c60ac3380902e0ac0483700a0d415865012064158cb00a0dc0b86302e0ac0485b04231c028350561940b83102e0ac0481906e0cc0282b0807bc41 = true := by decide +kernel
theorem c56 : R 56 8 0x4f09dc0380100601c038010060340380302210c008070160140884f00e00c0880b0020440880d00200c08843022044088050ae11c2882f0a21a4288390a2094282370a045c288248f201c032744e601c0683100e0313880702a0340380d00e0340380d21201c0681b00e0540680701a01c0887300e044a380702a0440880d0220340d81b28a1b41584b2420b41526f05493c1511105637a738150289b1358150360cc0a26902a0740a81b02a06cca81503a0540e8150863840a2670860742181d10a07c838ff0ba28c9082d0b89909810f0ba2c9d980700c9893080701a01c0682900e02c0680701a01c0680701a01c0680b00e02c0680701a01c088070220fc0380b0220440681101a0a40681b03e2140681f01a07c0681b0365143682b0964841682a4be0a91982a25e0ac6f58100e0192e25b00e0340380c4b201c0a80d00e0340380d00e0340380d03601c0a80d00e0340381100e0442180702a0440880d0220340d80d03607c4280d03e0340f80d03606c4386d05612c3482d0560941523105443415824b02034062564aa0340b80d02c94c0681f02e0340b80d02e0ac0685902e0340b80d02e0ac0687902e0340b80d02e0ac0687902e0342825101a1e42885102e1440b82b0a21640b82b02e0ac1524f02e05c1581702e0ac0b82b0560940b82b02e0dc1b8170560ac2e8170560a85e6b44989292424648a0ac0f24303e0a92082b0d48fc1382a47a0ac3c82b0f20ac3c82b0661e41382b0f08e91c82a46e0ac192350920ac152330560a91882b0648bc7582b0ca0ac2e8670560ac328670545211651300606c0d80300600c0180301600c058050060140780301600c0180300600c058030160140180501e00c0580306a00c0d80306a00c0d8030160d42280301606c1380506e00c0d80501e0dc1980301606c1380300600c058030160140180501e00c0580301600c0581b04e0140618b00a03c0e83b00602c068290184b40681d01838c0a = true := by decide +kernel
theorem c64 : R 64 8 0x40680c548a8c0280700a02c0280d00200406807018a840080050e01c0080d0189c40680d01a07c0680d01a0340680d00600c0b86d02e12c3482d02e0940b25302ca7c0b12302e0923c80100202c0529d00202c008010160040080102600c018290020040080100202c0080b01609c008010060040080100202c0080b0020040180100202c0080b01609c0080105200c0125900204c0082900603c0128f00a0340786d01e0bc0783901e0940729b06848412824d3e0340629852e004008070060040080d00e0314a801000a040880101a0313480d01a0340681f01a0340480d01a05c368170961a41681704a0592181626e059498170490840380652201c068070060314780100e02c0280d05201c03806518a2c0180d0520040380701a0040080100601c0080300e0540380700600c0688701a2240684b0d20b4068250189040611f01a0926880700e01c0080101a01c0080d0160040380b01a01c0680700e034008010020040080300e0540380700600c0684701a1a40684b0a20b4068250188f40611b01a09205289002001438070020040680700a0440280b0220440081102251c0680d02207c088110220340681100600c4386d0a212c2882d0a2094282510a0a14281190a209205283002001408070020040680700200408811002044082670220340681103e0440880901a0444386d0a212c2882d0a20942823b0a04d42827f0a2091d927d00e0346e8064f60040081700e0440f8070020040880d00e0040683f00201c0581101a07c0380102202c008110220440080302210c088110220444386d0a212c288690a21a4288250a08e4281330a209289 = true := by decide +kernel
theorem c72 : R 72 8 0x2024042cd012014028030020240980900a0240e8030020240980900a00c00809026034048050120740280858200c008090260340480900a0140d80301203c0080905201c4480705e01c1c80704a058a780659601c128070496016480501a074022c70060040883f00a0440e8050060040883f01a0140480701a04408803002044058110220415f8030020440581102215c2385105e144348510d21441285029a144128510492ec0a814588b0c0a81b028b040a81d02a2140d8150360540e81503a0544284302a1395f81d0862140f81b10a4b4a485d22e59c1c85d048528a085d048ecc038070020040080101a01c068070020340580100e02c0680701a01c0080100200c0381500e01c0180301a1b40684b01a0943482d01a0940624d0184b4068247ea01c0881f00e0340380101a02c008070160340380d00e01c032b70020340580101a01c0680701a01c0080d0160040380b01a01c068070020040080300e0540380700600c0688701a21c068250d20b40682501892c0612b01a092cb2bc57601c0680701a02c0380b01a01c06806570ad40380d00e034052a453a01c0580c53201c0680651a0340328901601c052824fa0313c80d0160340d2744da0340626301a0312e80d03606ccb84b10e21c3082d0460892b2482744a411822bdcae15b2b500e01c002a30160014b28b01a034032b2562004008010009ec062af00e1cc0028701600c03814500ab403873018aac008024e49a93025b00600c2b84704a12c3482c550a9c128244a89189c12704a0929f80700e0340380101a02c008070160340380d00e01c03807002004008010020040080300e0540380700600c0686901a1b40682f02248c068250189140612501a09205 = true := by decide +kernel
theorem c80 : R 80 8 0x10060540181500600c0a80300600c018070060140180308600c0a80303600c0a80502a0744280302a00c0180300601c0a81d00a00c0a8030060440880500601c0181500a0540381d0da074c881d05e1a49181d04a1e0ba81d04965c018025d20097380300600c0181b0060540280300a00c0180300600c0181b0060540280300a00c0181501e0142780300a00c2181100610c0281d00610c0281d00606c0284302215c2385b05e16c5a85b04a16c1217209616c1259700a0117280500a0140280902e0217180502a0240280500a014028090220240e80502a0240280509e0140884309e0240281102099c0481d00a06c2788501213c0880903a0142185708e2741789d05a274121702de2717089d04965c018025be00c0a81b21e00c0a8025ba00c0180300a05c02803006054218850060540180300600c0281100a00c018430060540284303a2140181500600c0884309e0140184302200c2181057e0442b8470b60bc2d8690b61a42d8242d85ac2d824c0a00c012db004b640181500600c0180300a00c028030060540181500600c0180300a00c0280300606c0181500a13c0181500610c0180500610c0281501e0440184300a10c0885708e16c1785b0d216c3485b0485a02485b049604038065acb540380d00e0340380d03a01c0a80d00e0340380d00e0340380d03a01c0a80d00e044038110220340e8110860340880d0360740681f01a07c0681f03a2140681b10e1b41584b16a0b41582505458c15825056092c080503a0140280501a0140480501203c0280b03a09c022d300a0140280859a0140480503a024078050160741380500a0216480900a024078050160741380d00a074048050360716280901e0140581d04e0340d81b0620bc188570c20e4188222a451c1882306208b39805008b4c028050120140180100a02c0280500a0140e803002014052c70060040280b00a0140281901201c04803008b440180901e0040280b00a00c022c30060040280b00600c048470120bc04839010b3c048242a051404825012092e1 = true := by decide +kernel
theorem c88 : R 88 8 0x200c0a84310a00c0a80303600c0a80464600c0a80503a00c0a80302a0540131900600c0180460600c0280302a00c0d80302a00c0d80302a0140e80302a0140e80302a00c01805006014018070060540281500e0742b81d0ae0741286905a074121880ba0741265c640c7c0a81b028c740a81d028c698b8150360518230102a0740a2ec5d2051722df038b696b81a4da0716225d22a0bc2b8570c20b41182230c16c1182279200c0131a630c5c0181502a00c018045fe00c028025d600c0d80300606c01814628c4c0180300a00c02803004b9c01805004b740280300606c0131102a384022e261e1cc0281d004c316a8024d60116125b0ae11c1282f0d20b18530904a090c205904a0932380302a00c0a80303600c0a80460e00c0a80503a00c0a8030060540181502a00c018050060140180300600c01805006014018030060140180500601c0181500a0540381d0ae0743681d05e13c9181d0486082b81d04955402804608c09808045fe0140283500a01c0a81b0120140280500a01404807012074028145f8bec0480500a01404805010b8c028430120140680c4d20240e805034be4428085820340481d008bdc4386d04a0bc3482d04a090c017e5e8bcc12824c0a00c0a80302a00c2180302a00c0d80302a0140a81d10a00c0a8030060540180300600c038150360140181500600c0180300a00c0280300600c0b81700a00c0380302a0140a80703a15c0e84703a12c3482d03a0940f17d03a092cb80302a00c0a8025e200c0a80303600c0a8045de00c0a8030060540a2ed004bac0180303600c0280302a0140a80f00600c0180300a00c0280300600c0280300a054018070060540281500e0742b81d0ae0741786905a0741217a0aa074125d90060540181500600c0a80300600c018050060140180303600c0a80509e00c0a80503a00c0a80302a06c0180300a00c0280300600c0280300a00c0380302a0140a80703a11c0e86903a12c2d82d03a090bb04f03a092aa = true := by decide +kernel
theorem c96 : R 96 8 0x100200414828692001a38010020040082101600c0080100200400801002004098010160a413803002004008010020019d80101600c0080d0189a40680d00610c0634506a2241a8a32420e41a33306867c1a3431be37aaa8010160041080101600405801052004058010520040580100208410341000cfc008010020040082100a084078010020040080100200c00801002004008050060140181500a01c0d9070362240d8a32420b40d33103465c0e8b2b2e0040033d002004008010020040033b00202c01801002004008010020040081300202c018010020040080b07e00c0081102099c0881100610c0894720e3fc208a30820e42032f080674203391662ca7383b074cd99a83a666214653310fe0ec1983b21e3143f8f30fe0e99786b1961ac7986b19497c3289913232c6532c5ae00c0d80300602c0180b00606c0181500a00c02803004cac0180301600c0580303600c0a80464e00c0280303600c0580301600c0d80302a01401805006034148030360140e8030360140a81d00a06c0683705e0dc2b8610c20dc11837044640328370458c40180265600c0180100200c0180500600c0180300606c0080100600c00803016004018030060040180b00600c0a80300606c0180302a014038050060040180500600c0280300a11c0282f00a0e40232900a0940282431c18c02824b5a0140232700a00401813002014028030060040080500a014018050360040080500a0140180101a014008130060140d80901a0140481d0060140d805012014028030122240482f0120e4048250120940b18d010c9404824ad600c0a81500600c0180300a00c0280300600c0180300a00c0280300606c0181500606c0181500a0740181500a0740181500600c0280300a00c0380302a0140a80703a11c0e82f03a0943482d03a090c505f03a0929f = true := by decide +kernel
theorem c104 : R 104 8 0x1002001af801002004008010160040580100202c018010020040080100202c0080b0020040580300200400801016004058010260040181103e004058010160fc698010020fc0180d03e0340e80d03e0340780d10e1b42084b0820b420825080d74201b90560932e80101600405801016004008010020040180300202c0535b00202c0080b00200400801026004018026aa00405801016001a98010160040080100202c0280b01e0040080b0060096d8044f203c1780f0ae03c3080f07203c111b40fe08c115d90020040580a6b60040080b0020040081300200c0180b00202c0080b01609c00801002004008010060040080b00202c0080b00202c0585300204c0082100603c013570020040080101600c0080100202c018025b20113b80f08e03c1780e6b203c1c80f0486c83e825049a7c008010020040580100202c00801002004028030020040080100200c00801002004008010020040180100600c2b80308e00c178030d200c1c80304a008d880504902c00803006009ab80100202c018030160040080300200c018026aa00c0180b00200c01803006004008010060040180300600c018030060142b805112014178050d20141c8050486b83d8050492ec008006a60040080100200400801026004058030020040080100200400801026004058030020040080100202c1f8010260040583f04e024008010020fc0081300202c1f8270060142780902213c0481d00a10c2b8470820bc20839082094201ad080d444e824cba02c1380b01602c1482103a0840534f01602c2280b050d241081d040d040580a67a02c0e80b03a0693681c4c60cc5183320e4941c83266c688cd8b716cf2400801016029a780101602c0080b002001a38010060019f8010160040080b00202c058270020040080100600400801002004058030020040580101602c298006760041080303a009a68050049ac0226101e3fc078a301e0e40734b01ccd0d01991662cb18 = true := by decide +kernel
theorem c112 : R 112 8 0x200400801002004008010020040081300200405801000ddc008010020040080b00200c00801002004008010020040580500a00c018570062240182f0060b40182500473c0136f01209247803004dd40180300600c0180b00602c0281700a00c0180300600c0180b00602c0281100a00c0180300602c0180b00a0442180501e00c0180b00606c2188500a044a380500610c0283f02207c0284302215c2385b05e16c1685b04a169b91d439616c1263101e039b880f01e03c07815086061b78192d203c1380f01e03c078150820642d81906603c1380f01e054208490d6064208190d63cc0a8406720642d2e10320cc798eb01e1144e27f0b61ac6389d0ba0546351300202c0536d00202c0080b0020040080100200c0080101602c138010160040580a6d60040080100204c00803000d8c0080b00202c0281d00202c0080100202c0980300202c0080101600c012de5909f40782f01e15c0786101e1840782239071411822c620040080b014dac0080b00202c0080100204c008030020540080b01609c0080100202c00801002004018010020040280100200405801026004018026d20040080b0060096e2c64f603c2380f10603c1c80e6ce03c121c6386094125ad002004008010160040080b002001b280100200400801002001b180100202c00801002054008010060040080b002004008050060040080300200c018570062240182f0061a401869006094011c100a0927e80301e00c0180300600c0280500a03c0180b00603c0180300600c0a80300a0140e80501e00c0580f04e00c018030060140580f00600c0e80500a0740280f00602c073610120340280f004d7c0c82f03215c0c82d032088de08506208c0c822bde02c0536101602c0580b02602c0780b01602c0580b02602c0780b01602c0980b01e10c0980b1a603c0d88503a07c2b8470d60bc3582d0d6090dd0830ba091ef = true := by decide +kernel
theorem c120 : R 120 8 0x100603c0180300600c0180500a00c0780300600c018150060140580f00600c0180300a00c0280f00602c0180303a0140281d00a03c0180b01e09c0480d00a03c018290320bc0c8570320e40c8223e027c1882303208aaa80100202c053850020040580101600405801002004008030020040580100202c0080b002004008010060040080b0020040036500600c058010160040580b1a60040980101600c078026ae0040080b0060097880452203c2380f05e03c1680e71203c121ec1360941268900200414828706001c0801002004008010160a40081300202c14827012004008010020040080100204c0080b05209c018010020040080100204c0080b01200400801052004098010160a413803008bbc0480d0520240e80451e0d44483505e1a41c83504a0d0f583470e094126cb01609c0580b04e02c0580b05202c0e827016029c280b01602c1438301602c053766c6071aa813050d040781a5da0714683305e0cc2b86105a0cc111e813208c1140b0020040580100202c00801000e04008010160040080101602c13801002004008030020040080100205402803002004058010020840280f0060040033f0060097580451603c2380f05e03c1680e6fe03c121e612e0941256b00202c0080b00202c0080100202c008010060040080b01609c0080b00202c0080100202c0081300200c0080b00204c0080b00603c0080b00202c0580100200c0080100202c0180302a0140380f05e03c2b80f0c203c1680f0447684481d0457bc00813002004008010020040980101600c008010260040080100208400801026081be80101600c003770020040080b02600c00801000cf40081300202c098270060117280850600c078046ea054178150ae0541c815044760e98146e208c115ef002004098126fa004008010020040080300200400801002004008010260040581304e00c0080100200400813006004008006760040980101604c13803008b8c0428100603c0237b02a11c0a82f02a0e40a8243ac7440a37904a092d6 = true := by decide +kernel
theorem c128 : R 128 8 0x4008130020040080b024f04008010020040080101604c138030020040080100204c0080101604c018010020040980100202c0580100202c098270060140080068e004008130060117f80852e00c023a902a0bc0a839028efc0a8244107f40a39304a0931880100204c093bd00204c00801002004058130060040080100200400801006004008010020040081300202c01801002004148010260040581304e00c022fd0120340180f008ed40a88902a0bc0a83902a08c1a1fb028e7c11822b2e02c0582701609c0580b01604c0580f01602c0580b01604c0580f01602c0581301603c0581301609c0781a5f60714a8331120cc1786b0720cc112063f208c113f500200409812776004098010020040082101600c00801002004008010020040980101604c13803002004008010020040980101600c008010020a4018045f20240680301e011d981511205417815072051dc8343ee051ce8df1bd65c0280476e0140080100e014028010020140180476a0040080500601400805008be406805006011d98050020340280500a03c0486d0120bc0482d012094043b102c7d40439b0120923c803004eb9d63ab004ea40180300600c058030160140381b00a03c0180300600c0180301600c0580500e0140180300600c058030160140180501e00c0180b006069d388500a031a2805004bdc0282901a07c0281b01a21c3682505e1a416825048e91d12043e60941268900600c0a81474200c0a80300600c0181b02a0140180502a0747080300600c0180300600c0a80301e051cf8050060140a81d04a00c0980300600c0180302a00c078050060140a80302600c018350060540180f028e74028085ea0140a81d04a00c0980702e0141a8130660140c80873601c12803041d3c0780e730e59ca80e72603c0780f02a06c1384503206c0c8651c203c0780f01e0540d8190360641939104a03c1380f01e0540781901e0641280f0920541a343030c9179819064e3c7580f088b29498370660c9c685d028e2ac0 = true := by decide +kernel
theorem c136 : R 136 8 0x1006009fc80100200c058030060140180300200401803006009fb801002004018026220040180300600c018027ea011f980300a054018030060142380505e011f880505a011ec8050488485380504939c018027dcfb1f580301600c0580300600c018050060140d80300602c0180b00600c0180300a00c0280300602c0180b00602c013e902a384023e70060540180300a009b480502a00c0280269a0140130d008b415585708e094173e47c61a416825048840528250499cc0180301e039f080301e03c018030060540180500603c0280f0320cc0180f00600c0780301e039ef80300600c018050060140781904a00c0580300600c0180f00a00c0280f0320cc0180f00603c073dd006054013db00a064023d900600c07805008c2c0280f0320940180b010aa40285900602c0482500604bc880f01cf59ea3d301e03c2985301e03c0a3bf01e0640737f0321ac1d80f0a603c0780f02a03c0c80f0320c9e882501e09c0780f02a039b381901e0641983b02a039a5818650c240c83279e3ac0784459ca99e685901e111e585d028f22e180100204c008130020040080100202c0081300202c01801002004008010020040081300202c01801002004008010160040980101600c008010020a40081300202c098270060118380901a00c0780478e0544481505e0541c81504a0d10681478a0941263100204c0080100200400803002004098010260040980102600405829006054008290020040080100204c0080b006004008010520040980101604c13803008c140480d00603c023af02a0bc0a88702a0e40a82306880c0a39904608ad680102602c228010020040080101600c0080102600409801026004098010420041480102608400813006054008290020040080100204c008030020040082900200409803008c0c0480d006011d6815112054128152ca05412834402051cb825049814093c302604c0982105205414813026084098206fa04c0a813042189a4821024eec0a326600b314c81476ceac8a82f0c20e4118224147f9d0395046089e4 = true := by decide +kernel
theorem c144 : R 144 8 0x80301e00c0180300600c0280b03a00c0780300600c018150060140280b03a09c0280f00602c0782700600c0180300a00c0280f00602c0180303a0140281d00a03c0180b01d0240480d00a03c014070320bc0c8570320b40c8224442dc1882303208b0d801016004008010020040180100202c05801016004058010260040580301e004058010020040080b0060040080b00202c0585300204c0082100603c013ef00200405803004c6c022b901e0bc0785701e0e4073d701e089100b304608ae180101600405801002004098010060040580101602c228010160040580b00202c0080b00202c0081300202c0180f00202c00801002004058030020040080b00204c00803004fb40080101600c01319008adc0784701e0940783901cf540782443c2c412824c8e02a0280b01602c0980b01e02c0580b026029b580f01602c05401024df1fe80e7f0fac0980a69e039953165a4ad48a82f0c20e1f03d30460890e0af046089ef80100202c0540300202c05801002004098010060040580101600400801002004018010020040080101600c008010160040580b0a60040980104200c078027ee0040080b0060098a80456603c2380f05e03c1c80e7be03c1121a15a08c115d901602c1380b01602c0581278202c0780b04e02c1380b01602c0980b01e02c0580b02602c0780b02602c1380f034c4c0e2b106611c1982f0d60e4198224302ac118228420040080b0150040080100202c0580102600401801016004008010160040080b00202c05853002004018010020040080101600c01311002004058030020040980102600c078027ea0115780f08e03c1780e7fe03c1c80e7b885854825049764008007fa0040080b0020040080100202c00801002004008010020840080100202c0080100202c028030020040080100204c00801052009f980061cab40184700620c013fb0060e4013db0060940121504a09294 = true := by decide +kernel
theorem c152 : R 152 4 0x40080102600409801002004008010160040980101600c00801026004008010020040581300204c0080b02609c018010020040080100204c0080b006004008010520040980101604c13803008c8c0680d00603c0242502a2240a88302a0e40a8250688ac0a42304a0934480101602c0080100204c0080300202c0080b0150140080b00202c0540300202c0080100204c0080300202c0080b00202c0081300202c0180f00202c0080b00202c0542100204c0041f00603c0141d00200405803004c84022bd01e0bc0785701e1840741b01e089140bb04608b6580b01604a0780b01e02c1380a80a02c0580b024f0c0580f01609c0580a83204a0b80e82a04c0582701e0698f81c5760cc178330ad04a088330448985c823044fd40081302503c0080100200405813006004008130020040080104200405801026081de80101600c008290020040080100204c0080b006004008010520040980101604c13803008c740680d00603c0240d02a20c0a88702a0e40a8230688940a40b04608b18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))))) (appendSafe (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (appendSafe (cs c104) (cs c112)))) (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 8 0x80b014374050db01609c0580b01602c090d901c35c0582701609c0580b01602c0987101e10405845016124380d50161240580b0e202c2485b0921740980b09203c200a70b41fc2b8471de0bc778691de0e47782409003c12824b2e09c130d21a209c2282619e1d42e0cd08a09c2282710233c198c5092120658490ba1242e8640f61703c9071fe36451921072360640420822cc5939d036068630c50360d42281b04e0d43281b10830c0d8370360d40d83508a06c138350ca06c628370360dc0d84109206c248350ca06c6285b0820dc2082b0ce0d4328370ba0d43283721e1741b86505615c238f705e2d45a8f704a3dc1203e0123dc1261a1802f85e0ba172194420b616a170598641621946285c15e174620ad1882a85485c14c2943207b0b82683b85708e0941786905a0941203c00e094123b303a070510a103a0dc0e09f03a0c40e8310d60741385d1320dc0e83703a0c40e83103a0c41981d04e1744c85b03a2704e8310b60c43585b0921744c82b06e174188370ca1704d8310660dc2285d1320ac328650ae11c7282f0d20e4728240700dc728251ca0932e09812c250490910560784708d03e0984581f054224150870561e4158450f209c158790561e41587810a1243c8481042041507f056114158640f81ec1582a0f20ac15077056194328870da0942586905a094120740e40d0198250496b03806e0d81a8349130c8198328640c41802f8f7048174549120b644c9f9131d24f82c8f60ae3dc6c93f3164482a0520a01382604a09011c120450b244c749131d0108208f607c0f47b8d8076094898e80700d81a0320620901702cb580a81402604808c748980400780e01b1d00647498927805c6c0151d00480800e01802c9e00800e360028e80040016b = true := by decide +kernel
theorem c8 : R 8 8 0x101609c058270143f405827016114058270503ec0582701602c138261f20287b80b01602c1480b04e0741383301602c0580b02602c0780b016028770e503835c0982819a03c0d0b3038224198570662241982f0d20b4198240bc07c12824bb202c1380b04e02c0582701602c0580b02602c0780b0161140582702631c0582701e1740582701609c2280b01604c0580f01602c0581301603c0581301609c0781a1620704383308e0cc348331063bc1c8330481680c8250496040582701609c0580b04e02c0580b0160a40581d01602c2480b04e02c2280b04e0742e80b04e02c0580b0160a41388103602c1380b0161c43881d0e204c148cf01e0685781d0f20cc448333220cc178692ca0cc1293e0b20941259701609c0582701602c1380b01602c058290160740580b09202c1380b08a02c138290ce02c1380b0ca02c0580b05202c1381d04e0cc0580b0b61040e8410260a46280f0363140e87906611c1982506620c349230660902b01731e092d680b0143d40582701609c0580b01602c6981301603c0580b04e02c1380b01602c0584902602c0780b02619c0584901e174058490161242281301603c058130161240781b18a0743c85708e3bc178ef0d23bc168ef0481500998f0496b4098121e604c098130260841f8201e204c138141de04c098130260843882110204c138150b604c0987109231c0a8710421c06582110204c228c71320542d0ab13820c0a86b0b43b42b8472820bca0839282090290512803ac12824b5a02c050e901609c2298d01609c050e701602c0581307e0387280b04e1244c80b04e02c0580b01604c3880f08202c2280b09216c2e80b09202c0587109231c2d80b09204c0584901e1005409c10215c238ef05e3bc348ef0d23bc1204e09a0941260501e0387180f01e03c0781503a0640e8190ba03c1380f01e03c0781503a0640e81906603c1380f01e0542d85b0921740a8370ba0641b85d0320cc078490b83841882b0321ac150df0ae11c7282f0d20b472824094044728251ca092d6 = true := by decide +kernel
theorem c16 : R 16 8 0x101609c1380b01602c0581301603c0580b01602c0581301603c0580b08a02c1380b08a02c1381310202c1380f06602c1380b01604c0580f01604c0582701e0686081c1320cc2383305e0cc128690720cc120700560941256b01609c2489901609c0584501609c0913701609c0785d01609c0582704e0289580b01602c0911301603c0582701611405827016114058270262040582701e0cc0582701602c0980b01e02c0980b04e03c0d0bf03825c1985706615c198250d20e4198240dc0a412824d104d09982708a0989882625e0989612904e114131142220987f8261f21107a0f21d03886e88108834c190c61782884a91505e15c2b86107208c1106c04e08c113f50160289612a25202c1382701602c0910f01603c050f70161140580b08a02c1312624a02c0581301603c0580b01604c050e701e02c0584501448c139590243c0908cf01e1708f11d0260286880e1882e8500930ae11c1282f0d20e08d11904a0903502504a0932e80b04e02c1380b08a02c1381222e02c1380f0ba02c1380b01609c0582704e02c0581301603c0580b01602c0581301603c0580b01604c0580f01604c0582701e0685c81c1220cc2b8331120cc1786b2ca0cc12068046094125810260488a1122220488781302604c1482708a0541481302604c098210520844081304c4308581505204c0982102608078813092054098210c433c10881026110848990283085b09e1160543510620a21c4482505e1a41c825048198321022020941261b01609c05827016124058270161140582703a1740582701602c1380b01602c0582904e1140e80b04e02c0580b01604c0580f01602c0583f07e0706c8130521d40781a16a0740f8330ae0cc238331061a41c83304a1903182504965c0780e1fe03c0780f01e0540e81d04e0cc0780f01e03c0a81d0320740c83301e09c2e89901e03c0a80f03203c0c85d01e1240a8370ba0641b85d0320cc078450ba2641882b0321ac158670ae11c7282f0d20e4728240c0084728251ca092ec = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0xb81602a05009c748980480881001f1d00747498927806c6c0191d00580a01202003c9e8e801a3600500800c0142b84704a0bc3483904a0900100104a091ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [14]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (13532678948752558473 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129894__k13

open PEqualNP.Outside.V_meta_129894__k13 in
theorem PEqualNP.Outside.V_meta_129894__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13532678948752558473 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13532678948752558473 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  · apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
