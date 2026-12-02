import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127599__k13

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
def target : Nat := 17242012787963546176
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
def rootClique : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [32, 48, 52, 54, 55, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [32, 48, 52, 54, 55, 63] = 2 := by decide +kernel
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
def book : Codebook := ⟨[], #[0xb,0x13,0x7,0x23,0x43,0x103,0x203,0x83,0xf,0x1b,0x33,0x63,0x27,0x17,0x2b,0x123,0x143,0x1759440,0x10b,0x718440,0x113,0x20b,0x1f,0x107,0x53,0xa3,0x243,0x4b,0x279a480,0x47,0x223,0x109,0x334c718,0x213,0x2586388,0x403,0x1544124,0x1c60824,0x93,0x3b,0x1440080,0x89,0xc3,0x149,0x85,0x544124,0x207,0x105,0xc60824,0x87,0x440080,0x8b,0x2388218,0x11b,0x234c718,0xa9,0x49,0x10f,0x129,0x111,0x133,0x141,0x45,0x29,0x2480040,0x37,0x145,0x161,0x12b,0x15,0x281,0x127,0x8f,0x91,0x2c1,0x2f,0xc1,0x209,0x2586348,0x283,0xfbe798,0xa5,0xdb6480,0x25,0xd,0x163,0xe1,0x121,0x238a480,0x151,0x51,0x211,0x125,0x1440024,0x718480,0x61,0x117,0xd24040,0x4d,0xa1,0x2348218,0x69,0x289,0xb3,0x65,0x115,0x2384124,0x824144,0x9b,0x95,0x169,0x73,0x440024,0x35c734c,0x418248,0x124860,0xc9,0x2a1,0x97,0x131,0x249,0x9f,0x2380040,0x19,0x8d,0x34c334c,0x205,0x174c32c,0x2388248,0xca0824,0x31,0x21b,0xab,0xdb6584,0x22b,0x241,0xd24144,0xa7,0xc5,0x34c718,0x34d758,0x37db4c0,0x10d,0x174c324,0x28a384,0x1248a0,0x5b,0x263,0x186388,0x174e384,0x183,0x2cb6584,0xb1,0x99,0x13b,0x165,0x233,0xb5,0xd24080,0x480040,0x41874c,0x74c32c,0xe3,0xad,0x11f,0x14d,0xd1,0x2759440,0x1f59440,0x1779c60,0x59,0x718248,0x32ca38,0x147,0x25c734c,0x1fbe798,0x55,0x35c6388,0x251,0x1f79c60,0x2344124,0x2718480,0x1559440,0x1d79c60,0x738c60,0xc38a2c,0x253,0xbb,0x14b,0x6b,0x145974c,0x27bcf38,0x189,0x2cb4d24,0x74e384,0x191,0x2482388,0x24b,0x2718440,0x719440,0x25b6ca0,0x181,0x221,0x25b4d24,0x245,0x153,0x67,0x285,0x1df74c0,0x448288,0xf38ca0,0x2c9,0xf18440,0x1db6480,0x75,0x1759448,0x248a384,0x258634c,0x418288,0x119,0x279a440,0xf38c60,0x2c8a384,0x2384144,0x57,0xdb6ca0,0xdb6488,0x24c334c,0x229,0x25c6388,0x71a480,0xb9,0x25c6348,0x239a480,0x159,0x718288,0x155,0x1d1,0xe9,0x1c1,0x718040,0x79a480,0x518440,0x24b4d24,0x584124,0x334c324,0x2d,0x1c9,0x501,0x174e388,0x291,0x279a4c0,0x6d,0x544184,0x74e388,0x1db6584,0x279a4b4,0x2380024,0x34f5d64,0xdb64c0,0x34e384,0x1f79440,0x1718440,0x225,0x35c6348,0x411,0xd38c60,0x35,0x2384518,0x238a440,0xd24184,0x4f,0x824184,0x171,0xcb,0xc7,0x4400a4,0xf59440,0x12f,0xaf,0x2ca0824,0x2584124,0x1a1,0xb7,0xf39c60,0x334c518,0xd9,0x34b4d24,0x279aca0,0x218440,0x173,0x77,0xcd,0xd3,0x1db6ca0,0x1c3,0x17db4c0,0x28a380,0xca8a2c,0x82388,0x488248,0x17594c0,0x14400a4,0x79a4c0,0x34e380,0x24b4d64,0x279a4a4,0x137,0x269,0x2cb4544,0x481,0x231,0xf38440,0x2798440,0x1758440,0x215,0x199,0x311,0x1759c60,0x179a480,0x175a480,0x480024,0x1ca0824,0x39,0x3344518,0x1559448,0x279a488,0x1759480,0x71,0x301,0x248234c,0xc38f2c,0x185,0xd5,0x9d,0x1c608a0,0x1a9,0x1d,0x174e348,0x1db5c60,0x718d64,0x2a9,0x3759440,0x261,0x135,0x3f,0x421,0x2384218,0x1c60880,0x544180,0x2498718,0x2798718,0x759440,0x2318480,0xf18480,0xe5,0x259a480,0x1d79c48,0x35b4d24,0x1759c48,0xf3aca0,0x25a4d24,0x718c60,0xc60880,0x2718544,0x2359440,0x24a4d24,0xda6480,0x259a488,0x718124]⟩
def extraWords : Array Nat := #[0xaa00aa00aa00aa00,0xfffffffff0f0f0f0,0xfffff0f0fffff0f0,0xf0f0f0f0f0f0f0f,0x5555555555555555,0x8888888888888888,0x3333333333333333,0xfffffffffffff0f0,0xffffffffffff0000,0xfcfcfcfcf0f0f0f0,0x4444444444444444,0xaaaaaaaa00000000,0xbbbbbbbbbbbbbbbb,0xccccccccc0c0c0c0,0xfcfcfcfcfcfcfcfc,0x30303030f0f0f0f,0xc0c0c0c0c0c0c0c0,0xcccccccc00000000,0xeecceecceecceecc,0x7777777777777777,0xffffffff,0xaaaaaaaaa0a0a0a0,0xffffaa00ffffaa00,0xaa88aa88aa88aa88,0xcfcfcfcfcfcfcfcf,0xeeeeeeeeeeeeeeee,0x3030303030303030,0xfcfcfcfc00000000,0x3f3f3f3f3f3f3f3f,0xffccffccffccffcc,0xfffffcfcfffff0f0,0xf0f0f0f0f0f0000,0xffccffcc00000000,0xeecceecc00000000,0xffffffff55555555,0xf8f8f8f8f8f8f8f8,0xfaf0faf0faf0faf0,0x8888888880808080,0xb0b0b0b0b0b0b0b0,0xafafafafafafafaf,0x303030303030303,0x555555555f5f5f5f,0xfffff0f0,0x5050505050505050,0xffffffffaa00aa00,0x333333333f3f3f3f,0xf0f0f0f,0x1133113311331133,0xa8a8a8a8a8a8a8a8,0xeeeeeeeeeaeaeaea,0xa0a0a0a0a0a0a0a0,0x777777777f7f7f7f,0xb8b8b8b8b0b0b0b0,0x474747474f4f4f4f,0xff55ff55ff55ff55,0xfffffaf0fffffaf0,0xeecceeccaa00aa00,0xf0f0f0f000000000,0xffffffffff00ff00,0xeaeaeaeaeaeaeaea,0xfffff0f000000000,0x4444444440404040,0xfefcfefcfaf0faf0,0x5577557755775577,0xfefcfefcf0f0f0f0,0x55555555ffffffff,0xffccffccff00ff00,0xe0c0e0c0e0c0e0c0,0xff00ff00ff00ff,0xf0f00000f0f0000,0xf0f0f0f00000000,0x1111111111111111,0xfafafafaf0f0f0f0,0xb8b8b8b8b8b8b8b8,0xbbbbbbbbb0b0b0b0,0x444444444c4c4c4c,0xbbbbbbbbbfbfbfbf,0xbbbbbbbb00000000,0xffff0000ffff,0xffffccccffffcccc,0xcccc0000cccc0000,0xffffffffcccccccc,0xffff000000000000,0xffffaaaaffff0000,0xfffffffffaf0faf0,0xa8a8a8a8a0a0a0a0,0xeecceecce0c0e0c0,0xfffffefcfffffaf0,0xaaaaaaaaaa00aa00,0xbb33bb33bb33bb33,0x10301030f0f0f0f,0xffff0000,0x55ff55ff55ff55ff,0xf0f0f0f0fffff0f0,0xfafafafafafafafa,0xffffffffc0c0c0c0,0xccccc0c0ccccc0c0,0xffffffff50505050,0x5555555550505050,0xffffffff0f0f0000,0x7070707070707070,0x707070707070707,0xbbbbbbbbb3b3b3b3,0xf0f00000f0f,0xffffffffaaaaaaaa,0x5f5f5f5f5f5f5f5f,0x5757575757575757,0x1515151515151515,0x50f050f050f050f,0xaa88aa88aa00aa00,0xffff,0xdddddddddddddddd,0xe0e0e0e0e0e0e0e0,0xaaaa8888aaaa8888,0xaaaaaaaa88888888,0xffffccccffff0000,0xaaaaaaaaaaaa0000,0xfffff0f0f0f0f0f0,0xf4f4f4f4f4f4f4f4,0xffffffff44444444,0xcccccccc44444444,0xbabababababababa,0x3333333330303030,0xaf0faf0faf0faf0f,0xeeeeeeeee0e0e0e0,0xeac0eac0eac0eac0,0xeecceecceac0eac0,0x1111111115151515,0xab03ab03af0faf0f,0xf0f,0x8888888800000000,0xc8c8c8c8c8c8c8c8,0xffffc0c0ffffc0c0,0xfffffafafffff0f0,0xccccccccccccc0c0,0x1f3f1f3f1f3f1f3f,0xcfcfcfcfcfcfc0c0,0xfffffefcfffff0f0,0xaaaaaaaa,0xffffffff00000f0f,0xf0f0f0f0f0f0ffff,0xaa00aa00ffffaa00,0xc0c0c0c0c0c0c0c,0x505050505050505,0xfcfcf0f0fcfcf0f0,0xfffffcfcfffffcfc,0xf0f0f0f0f0f00000,0x3333303033333030,0x8f8f8f8f8f8f8f8f,0x5555777755557777,0x33333f3f33333f3f,0xaaaaaaaaaaaaa0a0,0x50505050f0f0f0f,0xc8c8c8c8c0c0c0c0,0x5555555577777777,0xcfcfcfcfc0c0c0c0,0x7777777770707070,0x5555555555555f5f,0xffffffff0f0f0f0f,0x575757575f5f5f5f,0x777777777f7f7070,0xff44ff44ff44ff44,0xffff5050ffff5050,0x5555505055555050,0xbb00bb00bb00bb00,0xffff0f0fffff0000,0xffffffffffffaa00,0xffffffff0000ffff,0xaaaaa0a0aaaaa0a0,0x5555555555550000,0xbbbbbbbb33333333,0xafafafaf00000000,0xafafafaf0f0f0f0f,0x1f1f1f1f1f1f1f1f,0xececececa0a0a0a0,0xeaeaeaeac0c0c0c0,0x3030f0f03030f0f,0x55555f5f55555f5f,0xaaaaa8a8aaaaa8a8,0xeeeeeaeaeeeeeaea,0x555555555555ffff,0xf0f0f0f0f0fffff,0x5555555555555050,0xfbfbfbfbf0f0f0f0,0xb030b030b030b030,0xbbbbbababbbbbaba,0xbbbbbbbbbabababa,0x111111111f1f1f1f,0x153f153f153f153f,0xeac8eac8eac8eac8,0xfffffffffffffaf0,0x5555575755555757,0x373737373f3f3f3f,0xaf0faf0faf0faa00,0x113311331f3f1f3f,0x1030103050f050f,0x333333333f3f3030,0xff50ff50ff50ff50,0xaf00af00af00af00,0xafaf0000afaf0000,0xafafafafafafaaaa,0xaf05af05af05af05,0xafafafaf05050505,0x5f5f50505f5f5050,0x5f5f5f5f50505050,0x131313135f5f5f5f,0x151515153f3f3f3f,0x1111151511111515,0xaf0faf0faf0f0000,0xf0f0f0f0f0f0a00,0xaf00af00af00aa00,0x5f5f5f5f5f5f5050,0x1537153715371537,0x50f050f050f0000,0xbbbbbbbbbfbfb0b0]
def p9u3d0 := pageBank extraWords 12 1 8 #[0xff]
def p9u3d1 := pageBank extraWords 11 16 15 #[0x137e0bfc67f83bf03be1bfcaff157e9f7d177827f04ee0ffc1fd82ff05fa]
def p9u3d2 := pageBank extraWords 10 91 23 #[0x59fc3017e8005ff0a15fd1409fa2813b4503fe9205ba080bf51817e8302dd0a2cfa1417f42813e4502748005fd,0x1c2bfa3813f4903db0407f6300fec181ed8103eb1a07f61c09ea001ff4902df0405fe300bf4008ff8302df0205da,0x409bc3013f80147f0815fd24095c6013b8102670c04eea009dc2057b40027e8407fe0c0f7c081f78603fb000dfe,0x182afcaa2df8227df184fbe01517c093e78627df12459e088bbc611778322cf0c45de24097c1013b8c027f0604ae,0xbbbc101bfc3035f8206db0029fc4854f820abf18157e0c2b7c0172f810aef0c15fe0117fc1854f952e1f02155e,0x1bef8017ff120c3f0818fe010bf80045f860cbf00d17c48067c200ef86019f]
def p9u3d3 := pageBank extraWords 9 188 32 #[0x80a0bfa0c0a0bba240a04b9080a04e90c0a04a9145804e9141604f9240a04a98c0a04e9141604e9001205bd000405fd000605bd000205d900002cfd00000bfd,0x180a04f9001604fd240a04ad300a04e9040a04c9180a04e9001604eda00a04e9080a07fd004607fd0c0a07bd040a07d9000014fd2446053a001005ba005005f9,0xc0c05ba00040bfe00060bbe00020bda00000dfd0c0a15bd000a5cbd040a15d9005815fd001615fd240a04bd080a04ed300a04f90c0a04ad040a04d9005804ed,0x340e04f5000407fd000607bd000207dd000c07f5000a2ffd2418053a0818057a0012233e001005be0c1805ba2402059a080205da0c02059a000028fd080c05fa,0x1a04fd2418073608180776008407f5001007b60c1807b624020796080207d60c020796081a07f60c1a07b6340207d2240e04b5080e04e5300e04f5040e04d5,0x80207de0c02079e080c07f60c0c07b6040c07d200040dfe00060dbe001a01da0c0e15bd040e15dd180e15f5001a15fd000e8bfd080e04ed040e04dd180e04f5,0x2418042e008404ed2402048e040c04ca002804ed3008156d040815cd180815eda00815ed00082fed001204bd000404ed001804fd000204dd000c04fd000e2ffd,0x1004ae0c1804ae2402049e080204ce0c02048e080c04ee0c0c04ae040c04da002804fd3008157d0c0815ad00085cbd040815dd180815fd005015fd000820ae,0x8184f3e08024f9e0150019e080c4fbe040c4f9a2418451e0818455e0010459e0c18459e080c45de0c0c459e000020be00086fbd2418043e0818046e008404fd,0x5ebe2402151e0802155e0c02159e00025c9e080c157e0c0c15be040c15da002815fd00128b3e002a2b3e00bc153e0c02151e042a5c1e0c0c153e040c155a,0x10019f0002689e00125d9e00045dde00065d9e000c2ffe000c68be080206db0c02069b000c5dda000414fe000614be000214da0010153e0c18153e00002bbe,0x8dbe00186f3e00182f7e0012423e0004427e000082be00100c3f000642be001868be00008cbe00026f9e00022fde]
def p9u3d4 := pageBank extraWords 8 153 39 #[0x3008140f3200001053f4000030a5e80000214d9004014095240505813a4c0a0b025480140820a9911814085200004016f40120102cc80080205d90018040b320000102ff40000305de8000020bd9,0x20601408d200802812b4c18050254c8040a04992008140992601028122480c05027498180a04a900102c09da00305812b40020b026c80140820ad906014085320102812240020b026490040a07d9,0x8145fb200800816680000b17fe8008020bda001804173400001037f40000306de80001a01d9000014577a0002f016f4c02050acc80040a5c9900182c2b7a001058576400005105ec8300a0439,0x3068040f2400003882d641807021a90300e046590081c092a401038131481a070272e8040e04d10010040fba0030081e740040603fa800c0c07b50008180fa200c028bde400005415e802018053a,0x18340334000038aef4c02070ace98180e15b510301c2ba200306856f401a010aec90040e04cd20301c09ca20603813440040d027680340204d90040300e6c0032101ed40100103cb10340207d2,0x60105eda001020bf3400c0417f680000020bd004830087a00206011b401201024e80080204cd00101809da00103013640020717ee80180e2ff52008180fa46010301e480000d17fe80081a01da,0x105009da0030a012b400214026c983008152d000010575a0002f012b4c02040ac68004085c9d3030102b5a2060205764028040afe00011a04ad004908085a001020823800214026488180815c9,0x2f0042a3c000470547800c15159f18040c151a2008189f34008061147801804379e802484043d00110808da00806010b8006420256800002209e000810df3a008008123880206026518040c048a,0x1018bbb400303176680001417fe80002868bd00100429b40030085268010010a8f0000022b9e000178033c0000023a780000615df10040c155a3008182b340030a056f4002140aec80042a2b1e,0x18823e000020847c000468067800001414f000118019e000020bb3c0004601af80020617ed00040c689a]
def p9u3d5 := pageBank extraWords 7 54 46 #[0x1028ae640017802059900000470166400000162bbd006010585664040300a0429000010288264040040a048900401058132401804160489002050208224000080214d900003008526400020020599000020082f640000c020b99,0xd008bf64000040e2b9d00006038aed7008180e159100000068aef401834021599802060381304010340204c9000010388256068040e04c1004010301f44018040c07910000102a0a6400004162fd90000206807640000c1a0199,0x2060a8ac680002084042d004010a013240180428048900001020ae340017802048d00000470127400018082badc02060205624018500815ac0021402057600023402048d00206020bf240000002209d004010301324008180e2fd1,0x8c0081a6800004282fd9000010a1a264000040c2b9a000000a0aef401804281599]
def p9u3d6 := pageBank extraWords 6 7 46 #[0x4282b9900206020ae2400050082bacc02140205620008180e2b910000d008ae6400004162b99]
def p9u3d7 := pageBank extraWords 5 1 36 #[0x850082b88]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 26 15 #[0x7fc0efa8ff50fe3dfc07f80ef11fe1ffccffafff06fe35fc13f43fe85fd,0x29ff09fe137ceff9d7f02fe25fd4bf867f69fe]
def p10u2d2 := pageBank extraWords 10 208 25 #[0x1e02fe80817e4040bba0205d93702ee88817f43c0bfabe05fd05167e800b3f4180bfa3405fd1a02fc8282ff40017fae005fd,0xd03fe80037f54c0bfa1205fd0902de9d817f4e80bfa0405fd1202fea9017f4300bfa4605fd0302fe81816f5440bfaa005fd,0x3a03fe8101ff4480fea1807fd6903fe8181ff40c0f7a3c07f50103fe8081f743c0fea6607fd5f03fe8006ff4180ffa0c07f5,0x1e027e80813f40409ba2204fd11027687813f4cc09fa0c04fd1a027e8223ff46409fa0019fd28027e800a3f4240f7a7607fd,0x247ea9813f42409fa1204bd3b027e81013f40809da2404fd52027e86013f5a409fa0847fd03025ea8813f54009fa0846bd,0x41ff0181bf80c0d7c0206fa01036f0081b68440dec4806fe00127f03053f40029fa041afe1a097b0186af86803bc0071fe,0xf08fb000a7f424677c0433fe1219ff018cef800d5fa125fbe5f067f2f807780109ec0090fd09035f1d01bf8080dfc1806fe,0x208ff00183f84419fc0611be0042df0f047d84403fc2201de001e7f00077f40039fc040ffe0207f70183ef83c03bc0031fe,0x900cf1d007780803bc2401de5200ef0600778b403bc0601de0300cf28807794003bc2e019e2500ef09807784c03ac1211be,0x48ff001cbf80ca17c0021fe020f7f0187af80031fc0018fa0900df1d807780803fc2401fe0300df0f007794c03bc1201de,0x329df0480ef80c19fc063dbe0801df00022f8ec077c0403be03095f2900ef80c197cd203be0330df4900ef80d537c0651be,0x21ff0002bf80015dc0073fe09065f04831f824187c040cfe02063f2a032f800a97c920cfe0024ff049a6f9a419f40008fe,0x3b7f001d7f825277c1009be093adf00167f820057c040efe02077b0003bd8082dfc0016fe09015f0484af80825fc0074be]
def p10u2d3 := pageBank extraWords 9 664 34 #[0x902fd400180bfd003c02ff400060bfd000182ef4003c0bf5000082fe400020bdd000082f6401440bdd000782fd400ee0bfd000302fd408e005fd0338016f5c00205d9,0x30d016f4680205d90038817f400000bfd020d017e4682405f1230d017e40c3405b9020282ff400460bfd030282ef4040a0bd9001b82f7400120bbd001d02ff400040bfd,0x1b8b37400122cbd001d8b3f400042cfd00060b3f400c42cfd00310b1f400062cbd00518b2f400022cdd00630b374080c05fd0303016f4040c05d90012017f4083405fd,0x1e017e4003805fd0207817f4081e05ed0307816f43c0205d90f08817d57c1805f95f0081764010805f500000b3f400462cfd0031017f400c4057d0051816f4040a2cd9,0x2500817644c0205d9130081744246e059d021b81774004637dd031b81674000205d90908816f4082205fd0030017f40c2205bd0042816f4782205f51100817e4440205d9,0xc00817640c02059d530081764240205d9090081664e80205d9020081764480205d9520081764b40205d92300817640c0205d9030081665440205d95000817645c020599,0x1a92f40ca205bd0048817f40ca005bd0010817f4083c05fd030f016f4003005f90900816e4ec0205d90200817e4480205f90300816e4780205d9090081674080205dd,0x211815f4001005fd0329816f4240605bd0000293f40c7a05bd0801816f4001005bd3b01816f4080605bd0309016f5480605bd0306016f48c0605bd0330816f6480605bd,0x7017d4000463fd000018ff4240405bd0909016f4082405fd003a016f4008605fd0005017f4001405ed0906014f40818057d002a016f4009205fd003c817d42446053d,0x6a9774001a01f9000680774001a01d90007837d4001a27fd000009ff4001a06f5003b017f4252605bd0804816f40012aabd002c817e4200405bd0207017f4081c05f5,0x240301fd4004807f5000306fd4081a07fd030681ef4340207d9000301fd400120dbd001d037f400040dfd0009037d4001a4efd0006833f400060dfd0001836f4003c0df5,0x86f7400007afd020301ff40c0c07bd010301f6400000dfd090301ed4e80c07f5020301fd4300c07f5004181fd40c0c07f5030301ed4040c07f1010301f54040c07d1,0x170081e74940207dd130081f5400b401dd000e01fd4081e07f5020781f940c1e07b50f0081f54006207f5091981ef4486607f5000106ff400041bed000906fd400061bbd,0x30f01ed4003007f5000c01fc4ec0207dd020081ff4480207f5030081ef4780207d5090081e74e80207dd020081f74480207d50c0081f74b40207dd030081f740c02079d,0x501fd4001407e5090601cf40818077d002481ff40000abfd031e81ef4001007bd3b0181ef4080607bd030901ed40c1807bd690181ef4000694bd001081fd4083c07f5,0x142b1f400500cfd00018a2f40050c8bd001431f74005001dd002c81ff4200407bd020701fd4082c07fd000b01ff400047bfd090101ef4242407b5020901fd4008607f5,0x190081374640c04f50001067f4000419ed000c84bd4000619bd000c80774003206f50914012f4085004ed001411ff4005046bd00048a2f4007628fd00010a3f40050acfd,0x60211ff40c0c04bd060211af4040c04f9010301374040c04d91103013d4440c04e5004a81bf4083404ed1a09013d4680204dd0038813b408088fed010223f74083204ed,0x1100813b4440204cd000e013f4081e04ed0f0081374006204fd0f0881394246604bd0219813b40c6604ad00000a3f4240c04bd0203013f4080c04ed0c03013f4010604fd,0x5000813745c02049d010211a74940204cd1300813744c0204d5003e00774082204ed0308812b4440204dd001e013f4242204ad0030013b4441804ed110211fb4782204e5,0x3b0081374080204ed1200813f4780204dd530081374240204dd090081274080204dd020081334480204dd520081374300204dd2d0081374040847dd030081275440204dd,0xc0211df4014c04bd0001013b4001004bd0201812b40c1804bd0039013f4080846ad0c0211af4008e46bd0032012f4004204fd020f013b4003004fd000c013e4240204bd,0x209013b400e804bd0021813f4001404ed0039813f4241804bd0906011f42418043d0206013b40818047d0206011b5501804bd002a012f5241804ed0024813b4015a0cfd,0x3a813f4000020fd093a812f4001220bd0002082f4000020bd002c813f4001c04f5000b013f4200404ad0207013b4081c04e5000701394082c04ed0901012b4242404bd,0x85374000214d9000a197f400007dfe000506bd800141ae6030d04ad8083401de030d0067800e201de00002bbf4000448fd0009123d4000648bd00009237400ec04ed,0x319bf4000424ee001200778000066fd0203053f40c0c14bd010305364004814fd0003197f4001214bd001d053f4000414fd0006053f4000614fd0001852f4000214f9,0x90081a68e80206da020081b68b40206da030081b680c02069a170081a68940206da000c00768242206b6020881bd80c2206b6110081b48000c1df5021201bb8900206da,0x80101af8081c06f6000109bf8240406be0206019f80c7a06be000401af8080606be030601af8000683be033081ad8080206fa030081ae8080206de0c0081b680c02069e,0x10a7b4000629bd00008a774001c33f600050cfb80000affe00040cef800126abd00011abf400246afd00019aaf401080cf6004200758001290bd0006243f4000290dd,0x1872f808060fae000e00778081e01de0207807380c1e019e00010c7f8000631be00008c76800006bfd000e047d83c2201d600088c7d8001e3cf60007877d4000429fd,0x18f2f8003c3cf600001b3f400121dbd0001077f400181dfd0001876f4003c1df50000877f400021ddd000785bf800041c7e080103eb800040aee020783b98081e16ee,0x42832f8004211f60008863d8002218f21e088075800007efe090880678082201de003000778b42201de030880678010a019e1708806784c2201d6003f0077800043cfe,0x11007784c2401d6030980678008801de00008c374242601960209807584c4401d60309806584c8801d6130c007484c0230d5000885bf824220c3e0030031f80000b0fe,0x3308067a4806019e032880678012201de0039007680ca0019e005380678082e019e170900678244a019e002a80778084a01ce2509007780070019e00009b774082601de,0x39807682418011e02060057800a8019e002480778001001de0329806782406019e031e806782006019e0004006780806019e0309006794806019e030600678b406019e,0x3b007782526019e0804806782004019e020700778081c01d6000700758082c01da000b007682404019e090900678082401de003a00678001401de000500738007201de,0x1862f8000040fd0001063e8000618ba000c103e4001c01f6002180778001401fe0005007b8000039fe0004006f8ec06019e0309006f8004201de020f007780c3c019e,0x801830f800100c3e0201830f8010c0cbe000021af80006b4be0001a5ef40006b3be00042a6f80006b2bd00002c7f4000096fd00019caf80004217e0001886f8000418fe,0x19d6f800100c7e0901830f8000698be000421ed8001098be0001966f8000008be000183ad8000616be000404af800001fbe000190ef800060aae00019cef800100cbe,0x515bb8001410ed0000043b400009bfd0804830f8001c0cf60901030f820040c3e0207031d800120c3e022a030f824920c3e0001031f801340cf60006267f4000099fd,0x20503b98081c26f6021903bd8081c2ef5000405af8001c16fe000705bd800042afd00000abf400120eb600001bbf800120abe000015bf8000010fd000482ab8003e0aae,0x2d7f40012b6bd00041d6f80012b5bd000403af8000432fe00010bbf400100eb6]
def p10u2d4 := pageBank extraWords 8 894 43 #[0x1a88173a00000082f6400001c05fa800081e0bf5000103c17ca00030782ed4001e0105e880008ee0bed00019dc175a00770082f6400040605fa8000c0c0bb5000081817a200001202fd408e00102ec819c0020599,0x1804177200020082f7400180105ec8000c020b9d00048041732003a0082f6400040105ec80048020bd1001680417b200780082f6400060105ec8000c020b99000b804173200250082f6400260105e880009440bdd,0x4848176a00020902fd400000a05fa80000140be5000103016fa00023c02df400063d05de80000100bbd000100c177a00030902ed400060c05de801e0060bbd000008417ea00020f02fd400061e05da80008020bf9,0x50680be2000a0d0178408461a02bc818682405b123018680b7200021182df400460305de810040a0bd9001180417b206010282e6400043705ee8000c6e0b9d0004008177a00020702fd40000021f7e80024040bbd,0x518040b320000310df740000621bae80000b22cf90000020597a000c008b36408020602ec818040c059900010900bda0024008176400007d02fe810680205d9030d0040b320071008176400000205fe80000060bbd,0x10700afa100207816b400040a02f68103c1c05e5000103cc7da00030e016f408060f02d6800700205d902078040bb2040f00817240c1e0102cc800702205f500078f00be20084008174400c40102ec80188020559,0x18040b32002108817d400221802f880000fc05f909088040b320411008176400c00102ec968440205d903088040b32008500816645c220102cc898440205d1003f0040bb200021e017e400063c02dc800787805f1,0x110040bb2261200817440c260102cc801100205d909098040b22041300817444c440102e88184c02059113220040ba200001b9e7540012231b8e8000846375d00040dc0b3a0023018de7400120102cc800080205d9,0x2d018040b32460300816640cc20102ccc900c02059903288040b32009100817640ca00102cc8029c020599020b8040b322e120081664244a0102cc801540205d902128040b924a12008176400700102cc8104c0205d9,0x3a0040b32000a008176400140102e4800e40205d9003c8040ba21223008146408460102ac800200205d903298040b32120300816640c7a0102cc8400c02059900040040b32040300816640c240102cca900c020599,0x2a0040b320049008176400100102ce81830020599003b0040bb21293008166420120102cc8400802059902070040bb2040e0081744001c0102e8800080263d90000004c7b21202008166424240102cc810480205d9,0x18840b7a00020c017e400061802dc800380205f100218040bb2000a00817e400140102f4800007205f900040040b72760300816640c240102dc800840205d9020f0040bb2061e0081664241801028c81030020559,0x421c0b6a0000042def400065902dc800001005bd00018380b6a000809016f400001f02de8000c8605bd00018280b5a000806014f400008602de8000cf205b5000408c0a7a00035a016e4000008525e8000842057d,0x901bea0000042aaf400100e02de800086405f900040380b6a040a070179408640e02f8800081c3ef50000020c77a000907016d400006e02fc800241405bd000001421f8000905016b4003e0a02d6800280a10ec,0x183c1b6a000f0680744000000257a800081a27ed00001384ffa00030689eb4001a2700ec800001227bd00000084fda000013833f400000313d6800004e01dd00010340dea00030681ad4001a010368800004e06f5,0x683003b20003068067400120d00cc800e81a01d9000103403b200120680744001a4e00ec800b41a01d9000183403b200030680664002e0d00cc800941a01d9000983403a200000e037d400040f06fa800081e0de5,0x103418fa00031e836f400000806de80008060dbd00018481b6a00030693af400060d065e80000420df500010781bea00030f036d400040d52ee8000c1aa59d000003403b2000206807e400060d00dc800081a01dd,0x2068040fb2060d0081e6400040603fa8000c0c07b500008180fa2000801036f400040e06fa80000044bfd000000097fa000901036f400121206da80008240df500000281bea0000050379400040d273e80001700dfd,0x2008180fa25a010301f440c020603e8818040c079117008180f224a010301f4400300103e8801680206d102120180fca48010301f4400042403f2800900207d5000101837ea00020306f940006060dda800040c1bd1,0x1018f7ea12020301ed408180603ba818f40c07b500040180f6a04030301ed40c180603da8000d0607b50001819296a04010301fc40c020603d8810040c07d50c008180fa206010301e5424020603c89d0040c07d1,0x103837ca00020b06fb40004030dd680008021bdd0001004379a00120086f540006010dce80000047afd000000cf57a00003d0076408020603ec818040c079900000081bfa000001836f420040603da800084c07f5,0x80103c0f4a00020501f94081e1603f28000c3807b5020183c0f4a001c0081f54081e0103ea8103c0207c503078040f2a00021881fd400063103da800046207d100050cc0fca00005781fd40000160dfe80020041bad,0x1805293a04170081e745c240103ca801540207dd02128040f9a4a120081f5400700103ce8104c0207d500110040faa06130081e5400045a00ee8000cb4019d00002e403ba00000996b54001e1603fa80008380775,0x20b0040fb20002009ef7424040103ce8484802079502090040faa000a0081f5400140103e2800e40207d502060040eba00490081f740c7a0103ce8002002079d02018040f3a06120081e540c180103ce9680c02079d,0x18840f6a00020c01fd400061803da800083007f100018600f6200430081f5400140103fa800280207e500000e40fea76030081e740c240103da800840207d5020f0040faa061e0081e5420040103ce810380207d5,0x977fa00003701fd400120a03da80000ac07f500048280f4a001f0501e9400145603f28000cb207bd00018580f7a00080901ed400064303da8000c1407a500040300e7a000001aaef40000035d5e80008420775,0xc84803aa00030c80674000419037a800083206e500018640d6a00190081b44000028105e80000c828bd00000a0b3f20000040a2f400500c00ec800201c07b500040580f7a000e0b01fd400000233fe800001c7bf5,0x1f409da000a0d013940834010266801c40204cd02008111f9a00004e013b40832010266810640c04e5190081809a200000c85bf40010020cd680008320ee500010642dda000201866b400041900ee800083201cd,0x2d0081809b202060211f640c0206024c8b8040c049901030108d324a010301324003001026c801f00206d9020881809ca061103012944402060268848440c04a511030108fca220103013040004950376800052a06d9,0x18417a100203012b4081c060272800084c04ed0901018095a040c03011b400040602768100c0c04ad02030108d5a006403012f40802060274810040c04cd0c0081809b212010301264080206026c810040c04c9,0x2d08804099a22010211f345c22010246898440204c5003f004099a00020e011b4003801026e8103c0204cd00010c409da000118813640038110272878440204c500088c409ca000019882f4001c330272800206604ad,0x11f0039a00123e007740022160276810440204cd0308804091a00021e013b424220c02168018018046d00002c009da002108813940022180272800443004e11e08804098a00003f013b42422010246801800204cd,0x2008108d1a00012391a7400c801024e8489402048d002a804099a4a1200813340826010266800880204dd130900409aa00440081334242601024a8104c0204c5131100409aa264400813144c3001026880024f8019d,0x3a004093a000a0081334007201026e801cc0204d90906004083a040c008113400a801024e801240204cd0053004093a00020081334001001024e8100c02048d003900409b200a70081274082e0102468b84802049d,0x20f004099a00760081334000001106e8002402209d0000810413a00000088274001c01026a800580204d90801004091a040e0081334081c010262800380204c5020b004099212020081234242401024e810480204cd,0x1858095a000806010f408060c02168103008462d0000000417a000232010b400c80c021e8000842046d000106009da00020c013a4000001105e800380204e5002180409ba000a00813b4000039027e800840204dd,0x1b809fa000905012b4001804101e8000018203d000703009ca120206010b420040c0216810381804650004830087a045406010b424920c0216802681804e50004ab4187a00a606010f400040c02368000c1c04a5,0x2891ea00000512394000612245a800080248dd0001804913a000064882f400100e0256800086404ed0004038094a040e130139408640e0272800202c04ad000705809da000e0b013940000021056800241c04a5,0x100429b2002d00853640006010a6c8000c021499000b80429320025008536400041432f6800042865d9000000179fa00000d043d4003e0a0d53000283410e5000006821ca00030506a9800007d00ef0000002aedd,0x103829ea000001277f40012020a5e8000818147d00018f4297a000004052f40004030a5e8000c1814bd0001984296a000200853e40006010a5c800080214dd000600429b2000300852740012010a4c800e80214d9,0x10183bea000303076d40002060ee8810900206ca0001018cdda00010319b6400042400e7000000466ed0000004cdba040103053640c02060a4c800084814ed001200429b2000203197b400020632ec800200414bd,0x3308040d2404170081a6800aa01036d010940206ca001c0040d340001031b76400041800ed0000c30019a000000481b212110081a480822010369168440206d203088040d242e110081a4800221800e9000240c1db5,0x195ba00080701ad8000406177a800001026be000000869fa00030325ed4081801032d0183002069a08010040d34040e0081b48000401136d0480802069a031e8040d3400080081a68080601034d1680c02069a,0x78043baa000018877d400001614fe800200429ad000105853da0002018a6b400040114ee800080229cd0001804533a000019843b4000000677e800001c6af500000019bfa0000041aaf4000000665e8000000cbfd,0x1028039c040f0700718081e1600e50000c38019e020183c031c0002008c76800060118cd00000046bfd000000cd77a0000009af6400381100eb000440231d20000044d7ea00000e0f3d800000f367a80000381df5,0x48043b3a00020087774005a010eee8000c021d9d000b8043b3a0013008775400000f157e80000100aae000000821da0002078cb9800040f1772800201e16ae000103c55da00030785ab800041c00af040081e018e,0x2f831e400110c103c400421100eb0000000bdfd001104403ac000000af7740000211e7b00000046cfd000000cd97a00000f1b3d40000160efe80024181d3d00000843bea00000c077d40000180ef880078021dd5,0x2084c03ac0041098071800101300cb0184c440196001111003ac001300a235408261800e90184c300192002206003a400130090344082601186a800880230d50309804612a0018008c344000011157e8000000cffd,0x4804db3a0002009b73400240136ee8000844015e000504c03ac000a098071800062200cf0184c240196002204803ac000000a2374000401186e800480230d50001804613a00132b8075800005700eb0104c440156,0x18e4033c0003398066800100c008f000010c019e00018052f3a0003598066800000158ee800000296d900019c8033400170700658002e0a00cf0005c14018e00000fc03bc000a12807380000bf00cf000e024019e,0xf828031c000a0095b28007e0a00e7000280210cd0000004219a000000a6f640000014cee8000d30019a000421c032c00084c0066800000800cf0000c1c0196000185803340008090067800001f00cf0000c14018e,0x4038033c0002008bb7400100e00cb010281c01c602070044da4040e008bb5400007f00eb000202c019a000705803a40002008ab64000001156c800241c01960004828033c00000095b68000001086e8002414018e,0xd2d7a000001103f4000003205e800083040f9000186081720000001ffd8000001087e8007c1401ae000500421da000000843b400064300cf0000c1401ae000000c737c0002108057800062100cf0002402b69d,0x4838186c000807030d800129a061b0000018c1f50004831327a000001a7af40000084f5e80000062abd000000cdd7c000001842b40000034dde800210e0c360000020187c000001b42f4000003605e8000010b2bd,0x585dfa000a0705b9800640e0b79000382c2ef50000020557a0000070abf400000e157a80000044cfd000000141fa000004842f400000a5076800241410ad000007c215a00002b043b40000090856800013e10ed,0x2407e80000102ebd00000089bfa00080503a9800040e0872800201c26b6000103869ea00081903ad800040a1973000081c80f500040385d6a0002050bb94000426177a800081c4df5]
def p10u2d5 := pageBank extraWords 7 549 50 #[0x30082e640040081e0ba50000020502f940000081e3ee50000030e02ed400100c1e0ba500001c0082f4400103c020bd100040f0082f0400183c020b910004770082f240019dc020b890004010302f440018040c0b910000021202f94000090020bd1,0x63d0082e64000020020b990004030082e64001848020b91005a030082e6403c00c020b990004170082e6400b848020b910000550082f64001094020bc9004a120082f440000e0020b990004130082f44000088020bd10006130082e44000008020bd9,0xa0584390000020240bb50000030502e9400000c420bb500040c0082d64001830020b990010020082e64001038020bd1000002008fb64004808020b990012120082e44001048020bd100000a0082f44000028020bc10000390082f440011e0020b59,0x81e0e008170400103c0263c900061c008166420183c02058900001c1e017c40010900205c900007d008176400f8283405a100060a0d0168400108c020b590046030082e640000201c0bb50000090502ed40000001610f40000090502e9400007c140ba5,0x8213008174402084c0205c10010130081644309888020591004444008174400000c6e7995000008118dc7400002002059900441100817440000847805f100000805016b40000080a10ec00040f190178400107002055920040f00816240010280205c9,0x2e0e008164400b828020599002e0a00816240000fc0205d900142500817240002fc0205990070120081664001088020559001413008174400504c0205c10006220081664309848020591008812008174400995c0205d10000570081744209888020551,0x120e00816440048280205990000010284360004828020589003e0a008162401f8280205c9001401028432000421c02059100000800ade64001838020591001012008166400007c02059900060a00816240018e4020599000679008164400408c020519,0x102843e000f8280205a900140102843a000190c02059900060a00816a400000c7205b9000421008156400188402059900100c008146400021802059900100e008166400403802059108140e0081704001038023ed100007f0081744000020026399,0x31381a9400009c0206d100000212037940000901a01d100100a07016940010380a10e400103207016c40010286405e1000008070fad4000008143ee500000902842f00048280a10ac00001f02842b000000cdc05b900000302842b0000000fe05f1,0x192ad40000009401d10000022709db400000c9c27ad00040d13807240001384e01d900060d13806240000084e0c6d0000000409eb400000c4e0cad000002138073400009c1801d900000313806340010340206d100060d0081a440000084e06e5,0x4a1206807440000e01a019900041306807440000881a01d100061306806440040081e0da500000205037940000081e4be50000030e036d400100c1e0da500001c068074400103c1a01d100040f068070400183c1a01910000000112bd4000000044ae5,0x41206807440000281a01d100000a06807040000e41a01d100040d27005640002e01a01d900063d06806640000201a019900040306806640018481a019100060d270066401680c1a0199000417068066400b8481a019100005506807640010941a01c9,0x9050369400007c140da5000000050d794000020240db5000003050369400000c420db5000002068076400000c1a019900040d060056400183418019900100206806640010381a01d100000225807640000009601d900120206806640048481a0191,0xb90081b442120040c07c10004240081f140040080c1ba50000021306f9400100c0c1ba50004010306f440010040c1bc10006010306e440010040c07d10006010301e440000201c0db50000000412ef40000001c4bf500000905036d40000000035f5,0x4011301f440010040c7bd12404010301e4431e8040c07910010010301e442018040c0791b406010301e440018040c9491082e010301e4402a8040c07d1084a010301f0401c0040c07910004180081f4400186002079100045a0081b44001968020691,0x8060f0081e140010046207d10006011881e440000201c1ba50000080b06eb400000c2c1bad0010020086e34001038021bc50004160086f2400100c021b8d0000023d0076400000cf401990000081301ed42060040c07510c18010301e448010040c0791,0x3f0081f540050940207c50070120081e540010880207550006220081e54000008265ad50000030996a540000201407a500100f0b01e940000081e67e500060f0b01e9400107002075520040f0081e140010280207c5081e160081f04001870020795,0x10160081e64000008ce01d900000e009ef540000097601d900120a0081e54000004ac07d100120a0081e1400f8280207850014012b01f0401f8280207c50010120081e540018280207850006390081e5400000d740199002e0a0081e5400b828020785,0x4030c806340040083206a50000020c89b9400100c3206a50004190081b440010640206c10006190081a440000001067bd0000033701ed400f8280207a50006430081e540018280207a50000031c81ed40010840207550006210081e54004038020795,0xb4220103013051008180847c15c220103012040088600204c10004014a81b240001f40204cd00009c00813340002700c04e508320103013040000000489ad0000080c83a940000203216ad0000030c85ab400400832018d00041907007140010642c01c9,0x103082648010040c0489081c0103013040010044c04c924040103012240010040c04c9080601030122420b8040c04890802060211a240320040c049900aa0103013240010600204c900047c0081b242088040c04c10c220103012049088040c0481,0x82622008111402084c0204c500444400813142098600204c10088180081304000001a2019d00421100813140110440204c500041c00811340010046204c900381100813140088046204c100100e03012940000204c04ad0000021a013b02060040c0449,0x120a008123400003002201d00060e008121400185802048900000000b4a7400b838020485002e0a008123400000002209d00046400810340000fc0204cd000422008113400504c0204c5008812008131400004c022095002657008131400015c0204c5,0x640e0b0138400483818042500100e0601094004a681804250000000030af4000000fe04e5000421008113400000184019d00100e0081234004038020485081c0113013040001fc0204c500101600812240070580204c10000020088234004838020485,0x5a03008526400198402149100041700852640001540214d900042500853240000e00214990004010a1972400007c3410a50000030d0429400000002bcdd00001f051229400000c1448a500000069882740040384c04a500040e1a013900040c81c04a5,0x1800877440010040c66c90000020099b340010900214c900040103197240000201c14b500000007277d400103002145900060c008526400400802149900040e0085344000008029dd900120200852640018f4021499000008008526400100c021499,0x352f40000200c2eb5000000040d2f4004038020692000401030bb4400002002269a000002008d3640018040c9791000401031b7240000080240d900000300902640048040c1d9100040103077440168040c1dd1000601030764400b8040c1d91,0x2008433400103c022ec500100f0b0062800103c022ac9000002009af6400000c026b990000000e1b3d4000070021dd500000118877440000005429fc0000080b0a6b40000085429ec0000030b0a6b400400802298d000416008a72400100c02298d,0x41008c314001888023095000418008c3440018600230910000000c357c40000017c40f1000000109b3d4000084021dd500002200877540000001010ad00000207a03940000081e4de5000008078aab40000081e4ce5000003078aab400002014018e,0xa008c31400184802309500001300b0f5400004c025bd5011441098061802084c025bc50000130096f1400190426018600002200a235400015c3001d200001800a234400104c0240d1000613009024400015c0230d5000422008c1540001040230d5,0x17008427400016014018e002e0a008423400005c02108d00000000b13740000940210cd000038050063800000002d69d00000a009b73400004c0210d5003e0a098061800504c0210c5000013008431400182826018600001200a23540000280230d5,0xa00b133400482802108d00001f0084234000004ac10c900003f00843340000290201cd000009008423400027c0210cd000081008433400000c029e9900000800a7a6400000c022a99000003008423400000c029b9900000300b026400000c029699,0x226807640040281c018600040e008431400403802269200040e008d344004038022e9500040a008bb140010044c2ed100040e2680744000020022a9900000e008ab44000008024cd900000000a836400002402109d000000408077400002802a0c9,0x205203940000001cc5b5000008050ba940000204c2eb500000807136d4000008144de500000e0b043940000282c2ee500000a070ab940000c81c2af100000004132f40000253e102d00000906304d400007c0210ad00000300842b4000020022e9d,0x201c10a5000008070d2d40000201432a600000219043940000201c80b5]
def p10u2d6 := pageBank extraWords 6 177 52 #[0x4048020b910001828020b8100018e4020b91000b828020b91000b828020b8100000fc020bd1001c048020b910001888020b910000020140ba500000081610e4080103c020b810001028020bc1000103c023ec10001870020b91020183c020b810001090020bc1,0x200a10ac000402802058900010040a10c800000241610b400000000036f400048281610a4000007c1610a400000001436e4000000c1610a40004038020b910004828020b9100000041610d00004828020b81000f828020b81001f828020bc100050041610c0,0xf8040a1088001f8040a10c800018040a1088000b8040a1098002c02802058917050040a108800128040a10c8001c02802058900098040a10d01f0504c0205810a098040a10c0030504c02058100098040a5bd08a2084c02058141098040a5bc0032084c020581,0x109c0206c1000189c02068100010901a01c100040380a10a400040286405a100010c80a10e00000020143ea500000087c10e4000f8040a10a800018040a10a8080503802058102070040a10c00004038023e910001028023ec100048040a109809050040a1088,0x18881a01910000020140da500000201e4ba5080103c1a018100010281a01c1000103c9601c100018701a0191020183c1a01810000020044aa500000000435e50000008064aa500000089401d100000089401c1000000c94019100019384e0189000189c180189,0x40381a0191000002096019900000389601d100048281a019100000006a01d100048281a0181000f8281a018100000286a01c1001f8281a01c100040481a019100018281a018100018e41a0191000b8281a0191000b8281a018100000fc1a01d1001c0481a0191,0x1c02802078500000201e67a500040280207850807858020781000103cce01c10004038021b850004058021b8900040044c079100000204c1ba508010040c1b8100010044c1bc102018040c1b8100000001235b500000241435a500000003e35a500000000635a5,0x8070040c048100040044c048900010046804c8004e0040c04c100000011216ad000000912018d00040641c018500040642c018900000091206a500000203226a500000083234e4080106402068100010640226c102018640206810000020ce0199002c028020785,0x403c022a89000103c024cc100000205429ac00000089829e4000000c5429ac000405802298900010045429c800040040c2e91000002002349900040380214910000038029dd100040386804a408070044c048102070046804c0002b8600204c100000206804ac,0x5c14818d000005d02108d00000e002108d000f84c021085000184c021085000f8280230850001828023085004504c025b85000184c025b85000006002c3d1000015c0240d10045104023085000190402308500000201e4ca5000002002108d000103c9a01c1,0x206410a500000201480a500000001cd7b50000020144da500000385410e400040380210850004038023491000003802c5950004028022e8500040044c2e9100040389a019100010289a01c10000020024c990004a7c02100d00000002e819d000016002108d,0x1ca1b5]
def p10u2d7 := pageBank extraWords 5 59 52 #[0x3e36a400000000636a4000480416109000000000236d00905004161080000f804161080001f8041610c000000280236c00001804161080000b804161090002c028020b81170500416108000000201610a400000000436e40004028020b8100010041610c0,0x86a01c1000100c94018100040c80a10a000000207c10a408070040a10800004028023e8100010047c10c0002c0040a1088001c0040a10881f098040a108003098040a10808a098040a5b8003098040a5b8000040040a108800000001236b400000241436a4,0x406402268100010640234c0000403cce018100040044c1b8100000246a019100048286a0181000007c6a018100000fc6a01c1000000c6a0181000005c6a0191002c0281a0181000b8286a018100040281a0181000403c96018100000001035a50004008940181,0x3802a19100040289a0181000403c024c8100000209829a4000400454298800010049829c000000394204a40807004680480000400468048800000203234a40001224020681]
def p10u2d8 := pageBank extraWords 4 17 42 #[0x1c015081200406402348000581a8060400206a018110011f042000024023690120a008da00007c023680003f008db00000c0236800017008da42c0041610802e0a008da0000001036a41001058420000080236c0,0x4004982980]
def p10u2d9 := pageBank extraWords 3 2 33 #[0x2c0046d0020023680]
namespace Cp9u3d7
def R := chunk book p9u3d7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0x22280b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk book p9u3d6 p9u3d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem c0 : R 0 7 0x87c0000b4450000580000b00002e1c00b8a602e1f00b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d6
namespace Cp9u3d5
def R := chunk book p9u3d5 p9u3d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem c0 : R 0 8 0x8091160382180912603c0480101e03c0080101c3740080700a00400801002010588090fe0382180901e03c0780101e03c020b100600c01803006024028041620243f80f01c1640485301e03c0780f00a01058 = true := by decide +kernel
theorem c8 : R 8 8 0x402805006014018060020040080700e3288480300600c0185300a0104d8030060240180700601c0185900e01c0180700601c048091a20240380239c004008000860144500101c164008010020040080010a01c0380300601c03809002004030dd00e01c0380700201c038090020006e = true := by decide +kernel
theorem c16 : R 16 8 0x8010020140280101201c020b10120140280e0b20240380701c1640480f01e03c0780f01e0385880700601c0180500e03c0380100201c03109012014038060b20245380701c1640485901e03c0780f01e03858 = true := by decide +kernel
theorem c24 : R 24 8 0x80900a01c0705800800c38043008010168040080b40000300010c028a80060382c80900a0102180915201021 = true := by decide +kernel
theorem c32 : R 32 8 0x8040140182100800c0b0038af0fc10c028050060140280900a0105880100a0140705900e00c0180300e024038061620244580501c1640480501e4102c = true := by decide +kernel
theorem c40 : R 40 8 0x1152284d1a290ca09c1309b00200403801002004028041620244580f01c1640480f01e0240080301e03c0780000c3cc0280500e01005809012024628001ba01c0180700e00449806136014038070062a40280500e014038530e20240380700e018bb80401402021 = true := by decide +kernel
theorem c48 : R 48 6 0x209c13917202aa44008501201c0304310203c0380500603c0780f0020386e87d0c8028028e001a0984d8040180202180401801821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 8 0x100a0440280500a0140280503601400815002014028050360140180500a014028050360040280500a00c02803008b5c0180300a00c028050021840280100a00c0880300c0140280300a00c0880500a0040280f00a03c0227f0060080280900601c0181500e00c0180301200c0380300e00c0a80f00e01c0180700601c0481501205c0480302204176803006008028030e21bc0180700600c0384d00600c0180300e00c0180301600c0100300a011298030040140180307e00c0380300e00c0580300e00c2680700602c0580700601c018070161340500101600c088105ae03c3f80b00a010018050160106380f07e0040280100a02c0580a0020040280b02202c008050160440580500a010fd80700e05c040030121bc0380900e024038090140040480701201c1980900e02c0384d01202c0580b0120241980903206181 = true := by decide +kernel
theorem c8 : R 8 8 0x80f0ee014058030160140580b00602c0580b0160140580b01671c0580100201c0580b0160280326901e1fc058040120004280f0020140580100a02c050070020140580100a0140080b016004001b900e01c0b8080120240380900e0240380901401c0480701201c1980900e02c3780701202c058070120240e8090660cc04807034cbc0080100204c0080700200c0981300200400801006004098030020040080700204c0180101e004018010060016080f11602c028010020004d80f0ee00c0080300203c0080b01602c0180101604c0080301600c058030cc794008010020040080102a00c01813006004088010020040081300e00401801002004038010060040380300600160 = true := by decide +kernel
theorem c16 : R 16 8 0x101e22c0580500003c0080016203c3b80300200c0080f00202c0580a01a00c0080b02602c0080b0020040180b0061991380f00803c3b80901e0140580a01a02c0480b0aa02c0580b00a18c0280b01602c0580b0164c4048010020240580b014bb400801026004008010020540380500200005801002004008130020040080100e00c0180100e01c0180052a0140280500a014028010260040280500a014028050220040280500a0140280300a0140d81b002004038045560140280500a0640280500002c0380500a0140280500a0640080700a0140c8050760140780500a04408801012024022ed00a0141d8051b60140280500a0140080f00a014028050c6014028010ce02c028050c602c3780500a0440880101602c0530301e2d40280b01200c0580b1f40206e = true := by decide +kernel
theorem c24 : R 24 8 0x10020000a80100e00400801006004008050020040014b00e01c0080700201c008010040540080300201c098070100440080700201c0980f00203c0080300200c012ab0020000a80300200c0080100204c00801002004008010020040080300073c0280700c0440380701004c0180500e01c0380301e014028070120140380f01e0240080100e01c0380652a0140380602201c458db00a014038070120cc0280700201c0480700e01c0380900c03c058010020193f80700c0443b80701201c0480701201c0580701201c1980900e0240b83701202c1980a01a02c0580b00e04c098090120240431901e2a4028010160104280f0020040580100203c0080100202c0580b00202c00801006000d1 = true := by decide +kernel
theorem c32 : R 32 8 0x2014008010060040180500e0200f80100e0040381300e0040080300200c30800032004018070060193f8030060140280100a00c0301d00a00c028030220140280100a0140280100a17c0283f0088f40380700a614028071160140280700a01c0380701007c018070060180b8070160040080700e01c0327f00e01c0780701201c0480700e0541d8930120240380900e0240301d01203c0b80f29a03c0480f00e04c0980901205c0b01b012021a28051160140001802e0040080b002000798090120141d80514a0240796100a0140480501005c0480901e5340380701601c048090120241980100202404809010bb4038010060dc0080300201c0980300e0200980100e004038130020040180100601c0480101200401807006019608050020000a8010060dc0280500a004008050020140280100e014008050020040080500600929 = true := by decide +kernel
theorem c40 : R 40 8 0x201c0280500a01c0180500e01c0380902e00c028070060140302500e024038150020040380700e01c0381455600c0180300600c0480500a0181380730a0180880f28201c2d80704c6e40080804a0040280100e004030c70121fc0780e04a2946100f1f62e8110f301214c0780f01e03c0280402e94c058f5014034059c70163840502037203c5380700a014020230160106380f0be0140280500a02c0280b0360140580a04202c0280b0c60140580b016010fd80700e05c0402301228c0380900e024038090140840480701201c0480706602c0384d01602c0480b0120cc198090120c981 = true := by decide +kernel
theorem c48 : R 48 8 0x101e1c40280901200c0580a0540886e80f07e014058030160140580b00602c0580b01602c050290160140580b016028108070148f40780700a0181580101426c0780300a0140280b016028148050020140080b00602c0580a31a01c038170100ac0480701201c048070120281480900e0cc0480701201c0480b01202c0483301602404833012024198090660c99780100200c028050020140280500a0040080100a0140116100200c6b8010060040381300601c0380804e0040380100e04c00801006004018050160040580100e00c0380300cb5c0280500a014008d700216c0001500250402985002098b0 = true := by decide +kernel
theorem c56 : R 56 8 0x101203c0780f01e03cc4a570164040584101671c05943014080c68010020040081300205c0080700200c008110020040002f00200c01803002004008070060040881300e0240180100e019818050020043680100605c0280500a0040080500a0040280100a00c008050020140180244e0040086d0020040080100200c008010020188f805002004368010020081780500a0040080100a014008050020140780f0020140380100a0240726900a0040086d0020140880100a0040080502200400801002004008010020040102d00e0140525301e014008050020001680101431c0780405a02c0480f00a02c058410160240585501602c058050160140580b1f202c0580b01202c0480b06602960 = true := by decide +kernel
theorem c64 : R 64 8 0x4078050020101980410a03c0203301203c0280b01610405809016154058050160140580b00a18c0580b0160240580b0160240580901602c982ed01e2a4028010020001880016203c0203107e0240780501602c2080b01202c2a80b01602c0286301602c0280b01602c0580b0161bc0480b016024052ed00a0140089d00250c0086d00a5040290b0020989a80500a42c0280500a0140280500a06c0280500a014028050020140180239e0140280500a0240180113a004fe8010da014a080528603c1318d01201c03989312558168fb1fc0886e = true := by decide +kernel
theorem c72 : R 72 8 0x10121640780f01e03c0780e06a194058f501610405989014004058e037201401801006004008050020081e80300200c018030060040003b00600c0180206e00c0123d00a22c0280500c0f01c8010140d40383e212014038040740e40080213602404805076014e280501203c028050100e40480901e2b40380901601c048090120240480901202404808556014548010080dc0003500202c008041e6024048050760145280901e3140280f00a01404035012024078e900e01c058070120240480901202419809012024042ed01e22c0280500a0181980a0620286e = true := by decide +kernel
theorem c80 : R 80 8 0x101e22c0280008602c0009b01e0102180901e0140580b08202c0480b0aa02c0580b1b60140280b00a02c0180b01202c1980b01202c0480a58203c028040820040403f01601c380dd0101040180500202c8209b01201c0380e082714720331765f4110f301203c0780f01e03c0780e07268c05901016104058e1016504058263720040480007e014008070020286380914e01c0703f14a558189880062e879 = true := by decide +kernel
theorem c88 : R 88 8 0x201c0480900203c0280500e004028010084240480f00a0140280700a0240780101e0dc0304701201404805012064008090120cc0480101094c0004700a0140180101426c008010020040980100200c18801006004088010020040080608a00401801002004018010020440980900200c0080300cc0c028010021b400803062014028050060040280100a014008050060040280100a00c002270060043680300200c0080300e0240180100047c0280700e1b4038070101140180500e00c0380301e0140280700a01c0780701e0240380700e0193480500e01c368071523e40280700a0640380500e01c008070120240380700e0202180701601929 = true := by decide +kernel
theorem c96 : R 96 8 0x80500e0102804f006008260b100a0145080f00813c078af0fe02c028090720202514a09a6502587e0b20140280500a0440280500a06c028010020440280500a0140204900a00c0280500a0140280302205402805006014018006060140280500a014028050220640081d00201402805022014028050020140280500a014018050020440880100201c022ed00201c02801002014018a10023240000b0025a404045000120c680500a0ec0280500a0140280500203c0280500a0143180500a0043380b00a0140d8050c618c058050c60140281100202c0580465e00400805022004028050020040280300a004018010061bc02801002004028010020140080408e0113f = true := by decide +kernel
theorem c104 : R 104 8 0x203c4580b00816c0580013603c0180101600c0080f00202c050590060040080301602c0580300600c0104c3f603c0205b01203c0280b014164058090161540580b01636c0280501602c0280301602c058090160cc0080901602c0404a60601c0280703601c0180900203c0280300e0140280100e0140080500c6e40180300600c0380300e06c0180302606c0180301015c0180700601c018140a200c0380300e00c0380300e0240381300cc0c008010020040980100200c00803002044008010020040305500200c0080100200c0080302604c3b801006004018005da0240480514222c0280f00a0140480f00a024048030120382b80609e0240480b012024048090120213f8010120240380700a3dc008010120040480300e0202a8af01224c078090120240480901014c0480902e02155 = true := by decide +kernel
theorem c112 : R 112 8 0x4018000ba00c0080300600c0080700e02401801006014011770020040080300645c0197f0061b40101500c174008262c200c0005d0020040180300e00c0381500200c0080900600401801006014018023f601c0180300601c0480700e0245080919203817808026024cb8073c06e40080900e0240380701202c008010120040480f00e0002480b01202c07809012024048090120241380852a01c0380700e0040180900e0248b80914203c36808022024b480704c6e40488b00a038238a11e80cd0005b0443cc0480f01e0240080301e038278a101645c0584101680c05059016098dc = true := by decide +kernel
theorem c120 : R 120 8 0x100e0240088b00e0241380914222c948092420243280704c5dc5480901201c0480701201c078c501e0240780901e02404809012024048a114236c9485524215515817454aa82f805246284d19fb0ca09c130c700a0102f80500a01402a0700a284029a300a8a40286504e098c68b501201c8d9a11ea395028c30443740080100639c0197f00650c0185b00e16c0082626a004008070060040180100200c0080700e0040081b0060040180100e00c0380300600c138024a6014008000ba004038010060c40280500a004008050020140280100e0140080500a014008050060093f = true := by decide +kernel
theorem c128 : R 128 8 0x200c018030a600c0386500e09c0305507e1140301d00e168bb8030060240180700601c0187d00e01c018070060246880900e0240380702e140298691d21140b01b02e8a9558040ca1942d0500761803188018e0144580914a684509c5176294110dd0081941304e0723803009b00a014000620c20040004c162024048050760145280f00a014048050101840480901e534038b501601c018090120240480101202404808094b04028060be02402809012314078a10ca4a40792101e19404827012098dc = true := by decide +kernel
theorem c136 : R 136 8 0x80914e01d328bb40a8045d8bb0443740480f01e03c078011c28a405a6301680c058e10163840582631a0203480300e004030850060044080b01419c0180101600c0080700a0040180b01602c01803006008f28090fe038348a518416cbe8bb0443740480f01e03c0080f01e0103086501419c05059016504058e1016098dc80500a0140280900a01402801072014508053fa014c28050b601c131b900a014018050041940380700e344048650101581e84501007c0485b00e098f2 = true := by decide +kernel
theorem c144 : R 144 8 0x80500a00c0280500a005048010b60002e801216004c280304c6340180300200c0380300e9840304500c124048e500e444039e031a00c018070060140780700e01c038090720248b80b13a0201380904e01c131e500600c018030041ac0180704e01c1380722e4048080737e01c131a300600c038010120140080100e09c0385b00e5a40794300e16c038263720103582704e39c8b9011ae2006380900e03c5291a08c105320690443703580f00e0140180f01e03c13a0701645c0590101698c05067016098dc = true := by decide +kernel
theorem c152 : R 152 1 0x100601402801006004018e700645c0189d00635c03a09002098c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))))) (appendSafe (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (appendSafe (cs c104) (cs c112)))) (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 8 0x201408805022014088050220140d81105a0140880302a0140880500a06c0d00f00a0140280500a06c0d80103a0040280500a014028050020740080500a0140281b00201402805006014018049760140286300a014028d300a01402805036014088010160140280500a014028050360140880104a0340280505e0141780505e0140d8050220bc1680100a0140881b01a1d40280d00a0340a80d051344018030060080680900601c0c80302201c0e80302200c01803006024018070320dc2580302201c0e803022054a780300601c0380702a0580580302201c0a8030220541680b00e01c0a80302201c56803022024198090320241980903170c01803004034018030062644380300601c0a805006044018070520140181100600c0180300a01c81805002014018110060140280100a00c0300900a00c02803022034028050020142580400a012688030040340180300600c4680300e1840181100e0a40181100600c0680300e0bc0181100e0940181100600c0380d00e0a40f007006044038290060441489101a0340382f006044038250060440686101a0bc0600301a0bab581502802c180090ae0540b81502e0541882800e05c0a81702a33c0b8150ae07c0b82903e0540b82119e0800082102a0b416319002004568010020040080100201c0180302600408825122004008010020940080100600c01813002044128910020040080100e07c018030260040882505a0040080303200c0880d00200c1280103200c08810a5201c0383300e01c040050121d40380900e0240e80702201c0380901800c0480701201c0481300e0440480701201c1480903e0800080701204c0381103e0b4068070520240680d04a0340880903e0240c8090320629f = true := by decide +kernel
theorem c8 : R 8 8 0x203c3f80b00a0140280b00a4bc858d7090054710050945840783f0020140080501602c0580100a02c0880b0020140581100a004309fb01a35c0685b01804c0695d01800c068605da004008010220040981202e0040080300200c0981530600408801002004088010260040080300204c01813002044008110020440080100e00409803026004088010ce0040880322a0040d80b00200c3380103200c098010296040081100204c090170020440081100204c629470020440381f00206c018130260040081300204c0080100200c0081300604c0081300200400801006004018150020040080700204c0180002a0040180105e00c0053f0260480b81302615c0981f02605409813026094098290260549284f03a0940f8131b20540901304a0a412815048b5c0180322a00c018030060240380703600c098291b201c0180300600c0180700e01c0d8030260a46c80703e00c0180301201c0f80703600c0882905a01c0180d00601c1480302201c0180905e00c0c8030320629480b0080545b8030020240580501a030098030020240682101a0140280d01a0340180101a04c0480701a0340282f01a0140180d0520040681300200c0680d1de0240680901a00c0980d0060925d8110220440881b022048088130220440881103606807813026044088190220b4098110c60442681102a06155 = true := by decide +kernel
theorem c16 : R 16 8 0x40589900a0240080d002024018010000840080d01a12c008e3002004258000387ec00801002004008010020040e8050020440080300200c0e8050020440080106600400805002004008050020140280100a01400809002014008010020140380700e01a1080b11a014008010060040680301a014008010060040680300a0340680c03e0040680101a0940380d01a034008010060040680d01a0343080101a0940680d2ba0040682501a00c1280d01a1840680304a0340601aa7e0240485501c084078b30120640780901e024078210120540780c03e03c1d80903203c0482101e02407817012054068b301207c0780d01a0240782101a1d40783b01e084078210423ec078210120740e80f02e03c1080f04203c108200317640380706601c0380803a0240380900e0240e80702201c0380901806c0480701201c0481300e0440480701201c0481f0400640380902601c0d80d0ea01c0480d01a04c0381b0120240c81d01207c0f80903a072948050220140280500a0140880500a00c0880500a0140280500a0440280500a0140280300204c02805006014038070264440992b0261240900f0666cc0a94e7be014028050220140180500a0140280500a014008050220140280500a00c0281100a0140080501e014098d70266140985b02405c3394001a099c380500a2b40280500a0140280500a06c0882d00a0440380300a0140280505e014028050360bc418050220040180500a014028050360bc4180502201c0182900a0140282f05e00401811026014178050320340280705e04ab5 = true := by decide +kernel
theorem c24 : R 24 8 0x202c020330020040480b00a034060310020040480d042034028050020040680d01201c0680d23a014008050220040682501a0140680101a0240681f0020040480303a0340081b01a0224780b0080bc5b8030020240580501a030168030020240682101a0140280d01a030158030020340980900e0340680505e0140680301a0a40080d0260340080d01a3bc048010020240680d00604c068030493f40280500a0140281100a0440281b00a0440002900e0140280500a0140881a04e0140d8050360140d8191920040380500a0140c83a04a014088050320140881905a004028050c6014088050c60140880b00a0040e80922a0240a80503170c028050220401380500a014028050360140d8010260040280500a0140281100a0440882d00a01400813002014028050220140880500a0440080500a0440281100a0140180500a06c0d8010260040e80900944c0c81804a34c0c83b0320ec0c8370660ec0c83b03244c1d81906e8940f83b05e44c1702305e1d41781905a0b41b8210420e98c80500a18c0280500a0140281100a0440280500202c0280500a0140281100a044028050020940680500a014088050220141780505e0040280505e0140880d00a0bc028110220040980d03a034024d100a0143180500a0146980500a0140281b00a0440080b00a0140280500a0140281b00a0440082501a0140282f00a0bc1702300a0140d8050220bc1680100a014178050220343a80500a0440880101a0340a80d0514fc0080122a004008010020040881305a0040980900e00c00801002004008010220944b80102600c0380305200400801002044128970020440480703e00c0080104a0040880d00200c0080905e0540482f0020ba94 = true := by decide +kernel
theorem c32 : R 32 8 0x200c0180522a0140180500600c0280900a00c0281b00200c098030060040181300601cc380101200c0080302600c0080100200c0080300200c0080100201c0380300604c018030251e40480900a0ec0280900a2940480f2c2014078050060140d80101204823803002024078b300e01c0480e08a00c0080902602403807006004068070120040480901207c00801012024048030260240181c9fa0140380607a0040080300201c04043006014038010041040080300201c09807006014028070100e40080700201c0980700602c0280100a0640080702600c049150020140d80b00202c0080b01201c0181300e0045680700604c038030297640280700c0f40280500e1644280500e0140c80100e04c0380903e0040281b00e004038070020201f8010060040381300e01c00801006004048070100dc0080700201c090330000bc0080d006004018029fa0040004100a0040003f0060040080306e014028010000ec0080100204c0080306e014028050020040080100a0040280100a0440080102602402801002004028010020040181300a0040d80700d3440380607a01c0388d00e0201d8070260240f8070260240380700e0340380904a01c0980905201c098090660dc0480d01207c1003500e04c0481f00e04c0f8d901201c0603101a0940602d01a0940680d0120540482501205404828b5a01c0303900e0640303716e01c0480701201c0481700e1340381900e07c0f03501201c0480703e0240380902e084a28070520346980d05e0241d80703e024108070320240681f0180ac0680d1660341080702604c0481701207c0481f01205af78030064540180300600c0480700e06c018130523640380300600c0180300e01c0381b00604c148d900e07c018030060241080700e06c018110520b40380301a00c038290060440380300e04c0980903a0bc01807032062b5 = true := by decide +kernel
theorem c40 : R 40 8 0x40780500a02c0280500a0140580b0160140280b00a014028613f60346b80d0b60301880d0c20343080d04caac0787f0160140205900a02c0205b14a2042402f1c61282a17701e0fc008050020140580b01415c008050160440580100a02c0880b00a014020470ca0347a80d0b60301680d2ba0343080c0a4cbc0380702e0202c8090de01c0480701201c0480a0ae0240380900e0cc0480701601c2680901602c058090120cc04819030115298211840a8118211f60845d8200a102c0380706601c038080aa0245c8070120640381101201c038070120302980900e0240d8070220240380900e0240382901206c1088300e0440481f0401440380d00e0a40682f01a0440480d01207c0f80903e0240c53f00e01c0298500a01c028070be014008090ca0040281b0060140c80100e04c008010060040380809e00c038080960040380100e04c038030020040180100e00c3080008e0040380d00e00c098070020a40380302601c01826b0201c0380700e03c0380906e01c0980906201c0980702a0ec03807012024048170a81240381301205c0381302e13c0480702e64c0480902e01c0980930e01c0980900c1340785701e0dc078b301e0dc0480f0120540481701205404816b8601c0b80702e0ec9580703201c8580f1b601c1d80907601c0b80907601c0b80700c12c0480701201c0b80900e0240b85409201c0a8930120240380900e0240f80702a0240781701c1140780902e03c1080702604c0481701205c0481701205af7 = true := by decide +kernel
theorem c48 : R 48 8 0x40281100a0140280500a044028050060440280500a01402805022014018110320140280500a00c0a80100a0140180500e01c0991102653c098490263241989d02a12a108030060140180500a00030805002014018110060182e8050060140181100a0140080501e0140780500c18c0398500e16c0303d0166c9ad8050081840280100a014028050220140280500a0140280500a0140086500235c0085b0000ec0094100a184038265ae00c0105d01200c0380302a01c018030060240180700601c0181501e01c0380300e00c0380902a0240b8090060440881722205c9503804a154be81709205c113f500600c0105d0061c43780300e00c0180709a00c0180300601c0180300602c018020b2014028060be01c858072220181b0212fa01c24807044e1c018020ba00c0183f00601c0180700602c018070061340380301602c0380300e00c0380b09a0282b80b0060440804b24207cdf81e06807ca081f0b607c133df00a0145680500a0140280500a0140d81105a014088070060140280500a0bc0280500a06c1788300a0440080300a0140280500a06c1788300a0440381f0060140280104a094008250060440082500a06406804a5203c5380700a0149790b1ae1201984b0960888f = true := by decide +kernel
theorem c56 : R 56 8 0x1016010398010020340480b00a034068410020040480d042034028050020340980101a0303880d01201c0180d0520040681300a0340280d01a474068030260340182500600c0480d0120340f80c9a2004008010ce0040080100232c02801022024008010060740280102200400801002004028030020140080500a004028050001bc008050020040082500200c128040d6004000548c6004008670020040080100215c008110060040182500204400801002094008110060040182500204400801002044008250181b4008030260041780104a0041280300200c1280105e0303480104a00c1280c0a54a4048090aa0383780f0ae0240c80f01203c0480f0420240a80f0181b40783b0120640780901e0241080f02e0240a80d0ae0240f80f01a03c0680f0420345c80f0420803380f04203c1d80f04203c1080f0420802880f02e03c1059700e01c1980700e0203580900e0240a8070220240380700e0240606901201c0481b00e0440480701201c0481f04019c0380903601c0980900e024068090360341280903e0340481501207c0481f03d39c0380500a014008080ca0040180100e04c0180500e0040080300201c0481700601c0405f00201c0080702601c0180500200401801006014978000b60040380900e0540380302601c0382900e00c0980700e0529480500a0140206100a0140080100a0140280500a014018050320140280500a00c0080500a00c028030220441b8d706e1202002706e5cc1d92b06e089d98050081840280300a0140280500a01402805000194008d700240c0003f0029540290b00e2f129 = true := by decide +kernel
theorem c64 : R 64 8 0x20140208300a0140280500a0140580500a014028050c602c0280500a0140280b01602c0507f00202c26845252094808250820bca082f2841b41339d01e01c0280700a0104080108a114728fe0e638c710542c203c02805016004028050160440280b0141fc0580101619c0280b0020042292901a4040694301a1040695d01a5740605260601c038170102040480701201c0483300e0240507f01201c048070660240380b0160240580901636c048090666252b8212ac1c4348211f60847f8200a0f240080100206c008130261b40080100e004018130281f4008110020040081100204c0007b00201c0080302600408801022004088000ee0040180300604c008110020440081300e0640184d00e02c018130022b40381500e132c0801022004098130da004088010220040880102601c0981905a0040980302604c00801026004098010001e40080700200c098010260040080100200c0080302a0040007500200c018030020183980300201c14806a7e0040007b00a004000790020040080306e014028010021040080100204c0080306e014028050020040080100a0140080100a044008010260140380100a01c0180100604c0280102201c034a50020003b8010220003a8010020040080d00200c1b8010c60040880104a0942080100200400825006004018370528940082f002044008250020440082501a0bc068d301a0303880306e0041780301a07c018370020bc0682101a2cad6 = true := by decide +kernel
theorem c72 : R 72 8 0x10160104589b0020040480b00a034068410020040480d0420340280501a0040681d0020340608901201c0680d00a0bc0080d04a0040681300a0340680d01a0040680d0ea024068030260340082f0120327e80500a0140208700a0140180500a0140283b00a014028010020140280500a00c0080300200c018371ca0dc7f07b1920ecb983b3fe0dc1137100a0104380500a0140280500a0140380108a0052c8011fe0003c8054aa0148580317889c02805032064ff80500a0140290b00a0140881100a0640d80700a014028050082140280500a06c1d88300a0440080500a0140283b00a0140d8050220040180500a0140d80502201c018010260640380900e05403814aaa0140280500a00c0880500a0140280500821c0280300a014028041060140080100a0140180100603c0989d0267f4099430261b4d99410ce099c380500821c0280500a014028050220140280500a0140180100268c0090100250c0084100a504020850060995580500820c0280500a0140c80900a01402805076014028050120140280500a0140480f0120240b8010120541b8e506e7c83b8c90765f41d8ff0aa089d980500a0104180500a0640280500a0140481900a0140280500a0140280500a02840803002114008450023940007500a5f4028fe0de089ad = true := by decide +kernel
theorem c80 : R 80 8 0x40180300a06c0280300a00c018031b60040281b00e0140180503600401813006004018010060184e8010020084d80300200c0080300600c008030002640180300604c0080304a0084a80300200c0181300600c2b53f01e03c0286300a2940780b1b60040283b0160140280f01e0143180701e0584d80100203c0480701e02cc38091260240787101a0240780e12e03c0080f01e00c1b80f01e0840780f01c24c0780f01203c0780f01e0240b80f01e15ad68090120141d805012014e280f00a01c078170020140c8050102640080101203c438070120384b801006024038010060240680700e024048090120240480302602403815012022318090120141d8050120145280901e3140280101e0dc0080502203c020950020040480f0ae01c0380101e0740080901c24c0480700e0040080d00e024048090020240480903e024018130120040c8090113f40180507600c0180100a014018010020140180100200c008030020040180f0060040180100600c018010060040480900600c098010060740480900600c098030060721080500600c2680500a00c019610020140880500600c0281b00200c0980300200c0180300201c0180100600c00801006004038010042440180011e00c038010060940108b00600c1280291e02c0209116e0040680701e02c0280d01a1040080101a0240380f01a4b40680d01a34c0680505e0140680501a0340282f01a0348e80d0182340680101a034068b301e0341080d01a0304480f01a0240680f01a03c0682101a0342b5ad016010478070020240580501a034208010020240682101a0140280d0182340080301201c0280d0020140880301a0a40680505e0340380d0120340680d01201c0a80d00206c0480d01a3ba52 = true := by decide +kernel
theorem c88 : R 88 8 0x40787100a02404803016028530a0156294ab090042120b080f07e014058030160140580b00602c0580b01602c050a50160140580b0160284f80701426c3280d2020342080c03e0342d31901e01c0280614e004050a938a3942408f09638c1114b01e00c0280500a02c0580a14a0140080500202c0180b0160284c9a301a4040685b01a1040686101a5740682658201c0381701029c0480701201c048070120285280900e0cc0480701201c0480b01202c0483301602404833012024198090660c84b9b5042390468690422ec1097d04208a1b80f14e01c0280500828405804146294408481161100284a2ee03c2f80500a0140280b00a02c0d8050160284f80b00a02c3180501602c0580412a194068f501a16c0684101a1140600301a1819780700e05c040a101228c0380900e0240380901427c0480701201c0480706602c0384d01602c0480b0120cc198090120c8499d704255844869042624100010422ea05 = true := by decide +kernel
theorem c96 : R 96 8 0x100600c028f900a00c0180500200c0980300a06c0780500e0140080302600c0380300e6040080100604c0080f006004038010060040180702a0040081100e0040480900600a268030060540181b00600c0180617e00c0381b00606c0181303600c0180300601c0180702e00c0381302e13c0181300600c040bd00601c0180702600c080bb00601c0181100e0540181102a0b40380300e0740481ea7e00400801022004098130da0040080300200c0981417200408801002004088010260040080216e00401813002044008110020440080100c2cc00803026004088010ce004088030320040980b00200c3380103200c098011596040081100204c0986d0020440081100204c629470020440381900204c018130260040081300204c008010020085a80100604c008130020040080100600401815002004008061620040180015e0040180105e00c0053f0060005b8050060085a80100200c038310020140180308200c0080302600c038310020140280900600401801006014028070060140d80100604c018010060040380700600c0980100206a5280700c2cc0381900c2c44d80701201c0480701205c0384d00e0640381f03e1040480701201c0480703e0240b82128a01c1480d23a0341780907601c0f80907601c0f80c15a0340480d03e0342b80d0420240b80903e0240b80903d6b40580415e00c008090160140680d08200c0080901a0840680500a034060ad0060040480701a0346980500a034018050360040682500200c0680901a07c0480d01200c0e80d00604a3c80300a0140280300201c018010020140180100200c0080300e0c4008010042ac018010060040180300a06c018050360040080415200c018030260040181d00428c0180d00600c0980300632a5d = true := by decide +kernel
theorem c104 : R 104 8 0x80500a0140280500a0040e80100a0140281b00a0140280100a0140280500a00c028010020040181323204cac81b1920681381818c2dc1137100a0140d81018e0140280500a0140281b0220140d81b0020740180500a0140280500a0140d8191060140880103a00c0280500a0ec028050360140880100a014028050360140880700a0040e8110020240381500a06aaa80500a0140280500a064000c500e014028050360140280500201c0283b00a0140281901e014008090020241b91906e57c318c90740941d968166089d980500a0ec0280500a0140280500203c0280500a0143180500a0043380b00a0140d80b00a18c028050c600405801014304508252320bc3482f4020b8610ad044fd4028050c60140280500a01402805036014088010160140280500a014028050360140880104a0340280500a0bc170c300a0140d8050220040280500a0440d80505e0bc0680505e0140d81b0020340682900a06a94801002004008010020040e8010220741680306201c018310020440080100219c008010220040980300200c008010020040e8010220240080300200c078030360040880302a01c0d801022044040bf0013f4008370020dc0895f002a8c0081100219c00811002044008370061340483b002004008010020041b80309a0240183709a1a400819000304008010020dc828010060dc0082f00603c018370020ec0180f0060dc0083b01c2f40083ab5a004008050220140080100a004028010020740080502200c0280100200c008030ea014008001820040080100a004008010020140080500601c008030260140081a1760121b = true := by decide +kernel
theorem c112 : R 112 8 0x80b00837c0180101202c0280d018374018010120341080d00a0140680c1b600c0080900e034068d300a0140680301a054008050220040180d01a0340480d03e00c0180901a0340182501200c090ca9ce004038061b201c0280703601c048330060240080100203c0280300e00c038010020240280102200c0381501200c0081b00e014038030120240280100e01c0a80300a0440080500e01c5e80697600c0a80302a06c5080303600c0a8031b600c0d8061b200c0c80702e00c0d80300600c0180700601c0a81500e0540b0d700604c0180301034c0180700601c0a80302433c0180700601c0a80304a01c0180702a00c0f80702a01c0a5ad00600c018130060540180300e00c0381500604c0181303600c0980302600c018081a200c0381500604c0380302a00c9980302601c1b80302a01c0a8030260506a99500601ca680306e01c0180702a00cc080701201c0a81509e01c0a5c30120240295f0020141d8090122844580501e0140280901203c2a80700a0640080901034c0480901e1540380901c344038f7002004048010120240782100e0040c0cd01224c0780901a0240480901202404809012024048390120240b5c300a0145080700a03c020cf01e6506687f00200c0680501200c018030060e4040ca4220040080522a014008050020040280100207400805022024028010020040e80100200cc08050020040e8010120040280300600c0080100a00c0080100a0040181300a0040d80700d1e4008010020040081d00200c01813006004088010020006280100e0040180100200403801006004038030060040a8a102a5640e8c80500440a0b9024321e4 = true := by decide +kernel
theorem c120 : R 120 8 0x2004008010260040380100604c09801002004008021da00401801002004030e500200c0080f00200c008030020548b815142054bf84d0d80f00b81304cf24018001da00400807006004018130060040480300200c008030020186c80722e01c6a8070820201d8061d600c132d700a01c030e500e01c040e90060140380300e00c0780500a01c0280701e01c0780900e01c0380701039c0495f0141dc040390125a1a280500e018728071523e40280700a0640380500e01c008070120240380700e0207180701601c040bd012284048f41201d4040370123540382270e01c030e507e01c0480701201c0480701601c0480701201c1980902e0dc050e10160240583301602c04809012020698a104245c208410400d4108d503e099ef80f116014000e30160005d8a11ea5f8470321be088a580f0060040580300203c0080b0143840180100200c0580300433c5080d22e0346a80d0820301880c1ba034132c101e0107180901e0140580a1c202c0480b0aa02c0580b1b60140280b00a02c0180b01202c1980b01202c0480a19a284068f501823406a03018369ce = true := by decide +kernel
theorem c128 : R 128 8 0x10060007a8030020040180100604c018010060040180300201c918071ce01c6a8072860242d8070b600c132ab01e1f404801002644e18e72fe1242484904447c0780300202c0180101600c0080100602c0580300616c9180d1ce0346a80d0b60342d80d0b60341327f002004008010260040080306200401801022004008010020187480100600400801006004008110260240080300200c03815142054cb8151920c03e04330604cf040b00600c018130060540180300c3cc0180702a00c098030260540181300604c0180301039c0180702a00c0980700600c1480302601c1b80302a01c0b8030260486480d00601c1480306e01c0180702a00cef80700601c0a81504e01c0a5c300a004000ed00200c1880500a0140180100a004028050020140180100a00402803002008798032d20083d802082018783030060007680300200c0080300e024018010020185f8071ea01cbf8060f20201f8061de00c5e253006000788050060087780100200c0180300e0c4008050060087580300e0540080300e0c40080500a024018010060040180500a01c0180702a00402811006004018010060140380700600c0980300604a7e = true := by decide +kernel
theorem c136 : R 136 8 0x80300200c0080900600c0180100201d2d8071ce01c7a8074b20246b80727e00c5e21100e14c7480700e0240b80701201c0480300e054038070120240180b00e0087b80700e0248d8092360247a9571ca0248880904601c1135b00600c0a80900601c0180702a00c0a8030060240180700601c0187d00e01c018070060246580900e0240a81704605c118f52323a47281722205c113b316a024008061ee0048d9a11ce3d4728d71020889a80e1ee03c0480f01203c0480f01232c0594d01203c0580f01602c0483301e03c1880f01e03c0785501e03c2a80f01e30cd08f52324b47292d40a4b461821044fd4008001ea0040080100200c0080100200c0080700600c0080300201c0080300200c1b80100e00c268e72d2564268ff09a1241984906e089b88030003d40180100600c018030060040392300e39c0397f00e3fc0490300e694018bc44e0040980100e00401801002004008010043d4008030020040080300200c0080f00200c0080302601c0a8e702a70c0a97f09a50c2d85b026099c3 = true := by decide +kernel
theorem c144 : R 144 8 0x8090120141d8050120145280f00a03c0280300a0ec008090244140180101203c5980701203881803002024038b50060040680700200c0480901202401803012024048030260240181c1952940280500a0140980500a0140c8050060640280500a014028050760140180100a01402805006004028050060140c83729e0ed538151920ed5283b25604ca73df00600c018030104040180700601c0181500600c0380300e00c088070060487d80300e00c0380300e00c0380902e48c0b8a10ca4a43292102a09c0a82679200400801002004008061fe00401801002004018010060540080100200c00803026004458010060040180102a48c0a82702a284699290ca484098267660140280500a014028190104040280500a0140280500a004038041f2014028050320240280900a0040483b3ee0ec508652520ec9083b0ca09c1339d1ee03c0780901e0240780901e0207f80b0de02c0780b0aa03c0580f01603c0780f01e03c0780f01e1542a0fd1422843a92925a484968510aa08c2a822792014028041f6014020f900a0140280500a0140280300a0150380524601450805346014fd8050ca09c1329500a0107c80500a0140283b00a0140786f00a014b080500a014028050020240280503603c0280500a0ec0080f01e014319a1142284319b50c69743193d072089fa = true := by decide +kernel
theorem c152 : R 152 8 0x80500a0140281100a0140880500a0040280500a0140280500a0088780500a0140080500a0140080507e0140986502616c09827024354c084409a181d980500844c0280500a014028050760241d85500a0140280500a0140480700a0ec0280500a0ec048050120ec0280901219c1c95f2be18cf986325618c24817044fd40380700844c038a918a0140380902e0140280700e0040380701202c0380700c4240380700e0241c809236024508a508a0248580907201c1138700e01c0211300a01c548050120140280700e01c0411100601c0110700e01c0580700e01c0380904e0206909b08a020258090b4cbc0380701e01c0480701201c0381507614c0480900e0240380900c43c0794d01e0240781701203c048090120240b81621a154280d10d261c228540921542481704502c0288b0120108480114a684e18a138a42c5282226a0140180421441c0080104e168670990c04108f8090120141d80421203c0280501203c021070120240794d00e2d405807006024048090120240480901e308660c101c25c078bb01c409ad = true := by decide +kernel
theorem c160 : R 160 8 0x80901e03c0780101c4187c80a2420287080a14a0288e80a2286340380702e0208f80900e0240380900e0240511d01201c048070121540380b14601c0480b01601c048330120240e80917697410a05406804108bb0422ec108227ea03c3f80b00845c0011b14a204240df1c612c1113501e0040280b0020140580a22a0040280b0020140280101602c0080020a1940611901a16c060dd01a5740686101a0997680700e05c0411701201c0480701201c0480a22a0240380900e0cc048070161bc0380901602c03809012074048330660240381a2064f4108c21b430c1097d0422ec1082286e01402805022014028050060440a80500a014028042260140180100a01402805006004028050060140181300a04c1c81b38606c5081b3fa614c281304cf240180500604403805012014008050020040180500a0140280500e97c0392300c364039a3012194038650060996080100200400811002004018010020440880100200400806222004018010260040080300200c008102160040180100601c0a86502a16c0a0d613a1102786102609a05 = true := by decide +kernel
theorem c168 : R 168 8 0x100600c0180101200c0312b00c44c030e501c20c0305d00c498c680700e0fc0380900e0240380900c4a40580b01201c0480700e0540c80a24202c0480b066024058090120240483304e7dc10917202404109bf04209c0f8267be00c0112701200c0380300e05c018030060240180706e00c0380301e01c0380300e00c048170120240c80300e04c0981704605c249692d21547f81709205c113f500600c011270061f45180300601c0a80300e00c0180300601c0180300e02c0311f00a0040080707201c1c80704601c6a8491fe01c24807044e1c0180224e00c0185f00601c0180700602c0180700601c1980301602c0380300e00c0511d01602c3180300e04c0985b0ca07c1381f1aa16ca181f0b607c133df01048c0080700202c5291b3202e85492e2360889a8030004940580a24200c0080b0060040380500200c0580300609d0380d1ce0348b80d2020346b80c232034132c10121fc031222103d8710a623c4586e = true := by decide +kernel
theorem c176 : R 176 8 0x20040212f0020140080100200c03801002004008050062f40193f006694010ef00642c0390b0062f13f8010020040080100200898801002044098010020040080625600401801002004018010020440880b00200c0081300601c0a83902a39c0a917052270318d702609a05805002000988001ea0007680010e0003080225c4d40080425e00402805002004008030260140380100a0040280100a004028030ca00c138030b60087580210a01c3080304cc0c0180100200c0080900600401801002014018010060040081b00e97c038e700e45c0390101235c0382700609960805022014028050220140280300a0140280500a044028050020140280500a0140112900a014028010084940281304e04c138131ce04c8b9012026fc6b3c900e01c078070121340380900e01c0a8170160240480701201c0480625a03c2a80f01203c0b80901e0240480901205c2a8381ce464968e50aa4442a82302e089fa80700a014048050060140380700e0240b80300a01c0180424601c0380900e0540380700e134038070120e40491b0102f05584501017c0483900e089d9 = true := by decide +kernel
theorem c184 : R 184 4 0x40280500a0140880500a044028050020740280500a0140280500a0089680500a0140180500a0140080500e01409a6102639c090b90243240e8e5222359e48010020040080309a0040380300600400801006004038030060040e80300201c0080300200c008070620dc268e61e6464268e509a35c19a0906e089d980300601c0280900a0140280100a00c0280500a01d2d8072460185f80708a0203280717a00c5e26900a0140280425e0140280500a00c0c83100a0140280500a0ec028030020140280500a00c0080500a00c028070320641ba0906e120780c706e7fc1b92b062089fa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 8 0x100a0440281102008c0281100a044028111a24ec028110060a40281100a01408805022014028110220140280100a0440280500a0140880500a0040280500a0140280300a0440280505e0040201f00a04c9781321604c6b8130920480c84b2e40241161b00a0440281100a0440281100a0440281100a0440c82d00a044028050220401280500a0140281100a014018110260140280500a044028050020140280500a014018010260140280300a01c0381325e04c9081322204c2481201e12d4b8150717bc0881004604408811022214088290220440882f0220940881102206c178290222441782f04a0400e82f0c2484358d70d616c350170c25000382673a004008ad002004008010020040380300604c0081104a244008010020041280100200c01803026004088251220040080100201c0182900604c0081104a0b4008010060440d80d00200c128010324bc908431ae10c2484202a10c7183c0060a81060500e01c1980700e0200f8090ea01c048070120740381100e01c0480c03a0240380900e024098070220240380900e0a40481f00e07c0481300e0440f82d01a01c1480d00e0341280d0220240c81d25e8841a8d706a1200900d06a38c1a00106a12b0281302406c098130260b40901919a04c1e81302a13c0989102604c0982d0261ac3501703a04c0a81302a13c3c9770261cc0982d0260b40e82b07a04c3581509e04c1682b2960ac3984202a04c6001305610c6e82b11e0543582b0f16b41682c0220b41694b05a2380784f1b20b41689705a20c1684f2ee1ac4b87311e0b47984f058034399d50e61e4472d702a0500581502a0c00489502a05c258151b205c3c8150720540a83108401c0b81502e20c0a82d02e13c0a82d0620540b83d02e1e45500502a0b40b87902a0b43c8f312a0f40b8790861cc1e00302a1cc1a84b06a23c1a00106a23ad6 = true := by decide +kernel
theorem c8 : R 8 8 0x8010022b4008010020040080100e00c01813002044128910020040080104a0040080300600c09801022094488010020040080703e00c018130020441282d0020040181900604406801006094008190060440804f27a10c618430921082084308a0f42582a0c59740380706601c038080c20240380903201c0880900e01c0380901817c0480701206c0381101201c0480701201c0481b00e06c0481f00e07c068b900e0240d80d05e0340380903e0240c80903206497a2106a35c1a84807c0d41a84b06a12c1a822c0a01c0383300e01c0405d0121d40380900e0240e80702201c0380901816c0480701201c0481300e0440480701201c1480903e0802c80701204c0381103e0b4068070520240680d04a0340880903e0240c8090320602685106a2041a8480780cc1a8e306a12c1a056ce601c0b80702e0ec9580703201c0b80703201c8580f53201c1d80906e15428807026064418090620ecce80702605c2880700e01c0305501201c0481d00e04c0481500e04c048170a814c0381500e01c0480901205c2a05100e04c0481700e04c0b84f01205c038153260240481700e04c0404f00e04c0483d00e0540792f01e0dc0704d01e0dc0481701e0d40481702a4bc0481706e1e40481702a1e40481706208d0780700c12c0380700e064030493e201c0404700e04c0483d00e04c0481700e0a40380700e0640383d07811404807012074038130120540381301205c1a8ab00e10c0381900e064048470120f41a04300e04c0483d00e04c1e86b01205c0381508e67c2385d0120ac1d88f00e04c1e86b01210c1a04100e04c0c8c108c0fc2382b08c0f42382b08e2542383501205c0a86b0120f4150210120f40a86b01205c2187941e0640c03b032064cf8190740e40c8ed07623c0c86906e07c0c8190760641d8970320b41d8830320b41b97907a0ec2e83b11e5681b81905a0ec4781905a23c798370321701a85d0e61701985d0e63342e8371120d0188350f20ec475ad012024108090120381780f12a0240c80f06e0240f80f0620201680f06a0240a80901203c2302b01e0ec0481901e0dc0481d01e0c40481d01e05c0481501e0240783b0120f40783513c0a40481d01e0d40481d06a224078170120f4238950120f40782b08e0ac238430120ac0783508e3ac0783506a12c0783706a2240783506a38c0783706a224078350622240783506a12c078350622240783506809ce6811022044080230320440e811022044088110320440e81004a0440881b0360540882d0c606c56811066064278d709e4ac2784803404484972016089d9 = true := by decide +kernel
theorem c16 : R 16 8 0x40981210e04c0981305a048420830260f40981509e04c4881302604c168130d61ac2081d0260540981509e1e4bb8130e604c1681305a0a84081302a10c0a84f0260b4158730261ac1e88f0867641e07f02a1ac1584507a1e41ea22b5a0740e90903a0741b07d06e3740e82d06207c1888903a0b40e81d06e0a83d83712e0741683103a0c42781d05a0dc0e83712e074358340f20741884f03a304158dd03a1ac2182b062224159d90681dc1b8890622241a056ad600c018030041b40480300e0640181100e0740181100600c0180301200c0381906c1cc0181100e074018110281bc0180300e01c0381502c1a40181100e0540181102a0b40580700e0540181100e2b4018110120cc048190120cc0481902e4440b92b02e1202503b0426cb4f8030060083680300600c4c88700600c0381500a00c0880300e0a40280302200c018030060140307100a0040280302200c02805002014018060ce014018050060440680500a00402061008174028060ea01c8580722201c248060900bc715d900a0140c8180e6014028050081c4028050020dc0181100a014028040d6014028050360140881905a0040180500a014028050360140880700a0640280500a06c0281100e00c0281900a06404805006044088370a20dc6b8370901181c8372e60ec2581704591c0281100a0440281100a0440281100a044028110320b4028110060440e80500a0440806f00a01402805022014028030220140880500a0140281100a0140080500a014028050060540080500a00c0280700e04c1c8130a204c8881309204c3402d08a054256470060083680300600c0188d0060183580302201c1480302200c0180d00601c1780302201c1280302200c0180701a01c1481e0ca00c0880705200c088291220340680705e00c0880704a00c0880c0be0341780c0b6034170550ca0f4df83d0b60f02202b2b991c0a8140d20c03385702a05c0a81702a0c41406502e0540b81519e05c0a85703e05c1481f02a05c108cf0401641081505a0b028921156440210360525f45584915608a10 = true := by decide +kernel
theorem c24 : R 24 8 0x4018310060c40d9c100606c0183100606c018a50060c426a9b00604c0d88300e0cc0183b00e0c40c9c100604c1884f00600c0180215e00c0980302601c0180702a00c098070620cced80303a00c0180302600c0a80e15a00c03815006074038310060740194d0060540380300e0c40186f00e10c0181d01c2ac0183100e0c40a84f0060dc1888900e0c4070a900c29c0183700e0c40a84f00e0c4188dd39a00c0182900600c0181b004294019f500604c0380300e10c0181300e0c40182500600c0181b00610c2184100604c0181300e00c0381500604c0383107a66c0182b00606c0181b00604c0184308c28c0180702a00c1580706200c0e80308610cec80308606c608070ba00c218070860646080305610ca584614200c218070860f51180306e10c448070861184f80708600c1580706210c4480708610c6e9cd0220440881012e06408815022044088110220604e81102a0440881103024c08813026064088150ce0541984f1ca13cf984f1fc21c649b32e6424113b300a0440281102025c0281100a0440281900a0440181102a0b40281100a01408805022014028110220104d8050060140280500a0140880500a0040280500a01048805002004028050060a40080211a04c2281308a04c728131fe048428e32e41f41161b00a0140c81813a0140280500826c0281102201c0280500a0140209500a0140281b00a0440c82d0020140280500a0ec0280503601408801006014028050360140880700601c0480702a00c0e83736a0dc728371fc20c3483b2e60e84c8310457bc0881012e04408811020254088290220440882f0220a4088110220b847811026094178110520941408b08a4a4359010d650c358412ba5003d82673a0640c0930742441d819076064108190760b84783b0320ec0c91306e0641d82f0760bc108750420804483704233c229292f2390408692b65f4ad8fe0f2089ef80700e0cc038070102340481900e0440480701207c0380700e0240608b0120440381101201c0480701201c0481104225c0381101207c1008900e0240382901a094068110120340480d1a60240e81d08a4a41a8e506a3f83f86906a38c1a8e306815b0d = true := by decide +kernel
theorem c32 : R 32 8 0x80100245400801002004008110260b40081301201c01801002004008010020441289700204c018070060a4008010020040882512e0040880904201c018010060a40081101a00401801012054170cf14210c8c8432b210c348420820d01882a0c58140984f02613c1695f0260b40984f026a740982d0383540e89702a37c0a88302604c0981303a04c0a8df02a054278df0d204c168130260d86981302a04c0a84f0260b06881326204c0a84f0261cc180cf0621a40988f02c3340e882b5a04c090cb02604c0982d0243246681218e04c0a84f026244098130260b40986b0d61040e81302a04c0a84f0f25dc098730260b40982d03a0ac1e0c50260542781305a0aca582b0e610c478130d430c158431ba0ac478150d60a8315ad0020040086700200400801196014008110120040080303a01400811002004008010020140180100a004028050020140280017e0040280100200412801006094020bb0020005a80218200c528032ae00c248021480bc2556b00200433801002004008010ae0040880300200c128010220040080104a0040880300200c12801022004008010220041280c17a004018130020bc00825002094018010060940082f0182e400825006094060b215e1942190108616c2184005618302809012154070bf01e15c0481901e0240780901e0840481501e0305e80f0760240c80f01203c0482101e05c0481501a15c0481f01e0340780d01e084068b901e084100b701e0840783b01e0840782101e084100b101e05c0782015a75c4f9561461a44f02913e1233980700e0cc038070102ec048070120540381101201c038070120305c80900e0240d8070220240380900e0240f82016e01c0481b00e04c048070120340481b01a0940481f01a0240a80903e0240f81e1566d41a8e506a1205086906a12c1a8e306a08b0d80700e0cc038070102d4048b900e0240c8070220240380700e024060b301201c0481b00e0440480701201c048070520240d82110601c0880903e0805880701a01c1480d05e0340880901a0240f81f01207c048181521441a88106a1204f86906a1141a00106a12b39 = true := by decide +kernel
theorem c40 : R 40 8 0x100e0187d8070320187c89b00e0240380900e0240b80709a01c0c80703e0787b80900e0240380900e07c048170425140382901a4740682f0120ec0381f0120ec0381f0183c40680901a07c0685701a0840481701207c04817012078738a106a3d05108106810c1a8d4d1202c020f50060040480b00a034060f30060040480d0420340280501a030788030020240380d01a34c0280501a00c0281b002034128010060340480d03e0240680900607406803024394508471ea11c6a8461421181f8461dd6040280515a0140280500a014028050360441680502201c0180500a0140282f00a0140281b05e20c0281100200c0280500a0140281b05e20c0281100e07c0180500a00412825002094018110020940281901a0107193d05630c158490561a41584505400c1e020cba00c0a80302a06caf80303600c0a80302606c4180302a054508031a600c0d8061da00c0c80702a05c6f80302606c1680300600c0980302a0507580300601c0180702a05c6f80302601c0a8161d200c0980302600c098030060207380300e0540181300e054018130064cc0181300e0dc0181500e0540b87900604c0982c1ca00c0394d0060dc038150060ac0381500438c038150060f40381502a0e40381502a13d078110220440881b022048708130220440881103437c0d813026044088181b6044098110c60442681103a4542791909e57c279591da3201d010196089d980500a06c080df00a0140280500a06c0880103a00c0280500a0140280500a06c028110360b40081d006014028050760140281b00a0440080500a0140281b00a04403805002024008130060740e0d503a4640e9590321a41d03903037063822bde0640c0db23a0641d8190760641b8330760641d8190760648983744a07c170d905e0ec1791336e0bc1b82106e080698a12f2464348692b40dcad8d418a089ef80500a18c0280500a0140280500a06c0281100202c0280500a0140280500a06c028110020940680500a0141782e1b20140281b00a0440080500a0440d80d00a0bc0080d00204c068141a2284159190565642e8690b80d42e0d618608ae1 = true := by decide +kernel
theorem c48 : R 48 8 0x80102600409812222004098c528e0040980702e0040980302a0040980100204c00813026004008022260040180102600400813002004018010060040080104a00c008030004340080300200c0980702a6440a9c302a39c0a97f0923fc2484902608b0d8030060c41b1150060088980300601c0981d00e00c0180221e00c0180700e01c0a8030260c42780700600c0180900e01c0a80302601c0180f00601c1880306e01c01807062024038150060741992306639c6a9590663fc2a84906612418822bde04c0911102604c8e81221e04c0a81304a04c1481302a04c1282505204c0a8122160941481302a3640f85b2461e4738791aa16ca185b0b61ac1339d0120242a80e21a03c0480f01203c1880902603c0480f01842c0780901e0240781501204c0780901a2140480f01a03c0a80d04a03c0480f06e0c40780f01e0840782101e0c40781532248c4f8e71aa5644f84913e1244f84906a08ad6801002004088010260487f80100200c008030260508480102200400801022004098010020088280100604c0081100204400811002004030fb00200c098010220043380102200c0c80102602c008030ce0040c8030260045681420e054af8152d20a04304a0359740081100204c090ff0020440081100204c629470020440381900204c018130260040081300204c008010020088180100604c008130020040080100600401815002004008061f2004018001ea0040180105e00c0081419a054508151ea054bf0a41081200c8130459cc0180020a014018022060040080300e0c4008050060087e80300200c0980300e0c40080500a024018010060040180500a01c01805036004018130060040180100e01c018030260040081b00c3b4038f500e3540308301011c03100b5a04c090ff02604c2b8121fa04c0a81302604c1281305204c0a92509e0741281e1ee04c0a8121e60941482502a090758a10f245c3c8d5082100220170d6099ef = true := by decide +kernel
theorem c56 : R 56 8 0x80500a0140212300a0140280500a06c0281101e1bc0280500a014028050761889080500a06c028110020240296100a01402805036014088010120140881b01e0140780501e0540283b0c668431923142284319b50c68843185107208ae180300600c0181500600c0380300e05c0181900e0540181100600c018030121540380700601c0980302600c0180900601c0181300e04c0181301e03c0380300e0540181102a25c0481907605c8d81753e05c5085136a15490815072054285d900204c0081300204c749dd00204c0381700204c018150020440982d00204c0080102604c0080100447c00803002044008010020040311d00200c00801002094018010060040811900200c008030020548d815236054738151ea55c729111ae04c1161b00600c0180223e00c018070260740384d0060740180300600c0485500601c0a80302601c018030060240380702a00c098070060740780300e0c40183700e00c0480300e0540183703a20c19a5106639c7a9190663942a8d706608c18822bb2044168110220441681902205408811022044088190220740881102206c0d8142360446881b02a0443781909e08c2782309e39c7a9193ba394888d67660c88e98102e1540b85502e1540b11b3020842a81f0aa07c1081719e4b08b92d0aa4b4a28550661542a8550aa5141191b1ea464ab8e549e44527823156089ef8090120388c80f01203c0480f0620240980f0121bc0780901e0240782125845c0480f02a0240e80f0120345980901e0340781501a0940680903e03c1b83101e03c0780f01e054078151866844f8e71ea4644f8e513e35c4f88106a08ae18130244441b81306204c0a81302604c1b8130604540981502619c0e8170260540985506e0c40981509e05c6f8e71be934b49594963fc2484909e089d9 = true := by decide +kernel
theorem c64 : R 64 8 0x100204c008130205140081100204c0081100204c008f90020440114300206c008010020040180100604c0a141002044008010020040313900200c098010220040080300200c098010204cc00803026004178030260041481504e0542d8141d42bc220550c191c0981302604c1b81306204c0982d12e04c0981d03a0589b81302a04c278e903a05c098150244fc5983702a0dc0a8171be1446f8481d21a4ed8440a612c278227ea01c0b80702e0e89e8070320189d80f1f201c1d8090aa01c0c80907601c0b80700c4e40480701201c0480702e0240b85426e01c0a8530120240380900e0240f80702a0389880f01203c0b80902e03c1080902e0240b80902e0240b855044398690ad08a15028855091a240480900a0ec028090084d40780501e0140180f0620040281826600c0080901e2cc0380901c4c40180101201c5a80300203403801006024048090120240181301200c0e80f18603cc80e41a20385580f25e0389753f0020040981825a0040080100204c0080100e0640081b0020440d801002004008130020040180100604c008110020040080100e05c018030260040880100201c008030260040880901200c0980103204c168150a205440815322054340a708a05c9781307191c088110220440d8110284ac088110220440881824e044098130220440d8110260489181102a0440a8191067dc41923106284329290ca4841382673a0540a8310621509281502e0540b8151be4cc1885502a05c0a8170284a43784d02e1340b84d02e1340b85528a48c508a15424a50e9211be08c6f8227660640c1270c60ec1d819076064ce85424a0ec7c83b0760641d81906e05c311210c60ec3199d0aa18c2a83b06e1551391b142284eb92944e48513851072089ef = true := by decide +kernel
theorem c72 : R 72 8 0x40a8142b60c0ac88502a05c0a81702a0c41415702e0540b81502e5140a88503e05c1481f02a080a682104244c1881709e13c2485115608c6a8d50923fc5584915608a1080f0fe01c021510085509a1182183d05d0602944d40780100a02c00805016028a780100a02c0080500a0009912301854c0610b0183cc060b901817c0614852a01c038170105440480701201c04807012028a780900e0240383301201c0586f00e024058090160240481d012024191302420808b0f01b20805b82029a080a33f500e01c1980700e020a580900e0240380903a01c0880700e0240614901201c0480701204c0381101201c0480701207c1014700e024098070360343a8070120340681300e06c048090320740481f03e0240e81c25e1441a88106a120770d706a38c1a84b06a08b2e811022044081450220441d81102a25c6f8110220440883a27a0440a8130220440b81102a04c1d81102a0440a12d0764941c9c149a57caf9c13e64ac9584f044fd40081300204c081450020440081300204c629f900204403817002044018130260040080100204c0080100600401815002004008010020189d80100604c008010020940180100604c0081226a0040180100604c008150720548d815386054508a508a42c858130459cc01803006008a180300601c0380702a00c0883112e01c1980303200c018030060242a80300e06c0181300e00c0180301201c0381b00604c0380303a03c0180706200c088070060241d80303200c0c819066944199221d8354199b50aa1441985106208b18 = true := by decide +kernel
theorem c80 : R 80 8 0x20040216b0020140080100e004008010045cc0111f00444c0110300426c030710045b9138010020740c171002004008002de004008030060440d80303a07400801002000b480100200c018030260c4278010220040080100201c0b80100604c008110020040380300604c008110120040181d002064038130320c4288310460c4241001ba0c04c8170960c41168900a0140281100a00c0280500a0140280500a000b580500a0140280500457c0280500a0040280f00a048b681228a048888121fe1984b06c044e1c008042d6004028050020140081100e0040280100a00402802286008b380221e0087e80212a018358022d0aac0981302604cc08122ce04c0a8122ca04c0981d04a078ae81302a04c1282505204c0982d05854c1281504a054128273ee1e47387922e404809bf1ae1ac133df006008af80900601c018070060540180301200c0383700601c0180f00e01c018070060240b80900e0240a8162c60589e0fa1b6150498160d2058ad3b300600c0115f0061f45180300601c0a80300e00c0180300601c0380300602c01151006018b08062760188e8061f02f8488060ce018ac35b006008af80300617c0180700601c0180b00601c018070061340580b00e00c0380301453c058070161309c12703c5740f0f617823c0f06503c559ce = true := by decide +kernel
theorem c88 : R 88 3 0x102604c0981306e04c1817502604c1684f02604c0e81d02c58c098150260940e817026054091770420dc0a83702a0dc6f8391be39883919336394888d709e089fa80100204c0081100200408811002004008022e6004008110220040080100204c008010060040181302a13c008110020040080100c5840080302600408801002044018010020440815500200c0980103204c1680302601c148150720548d815322050660c10881d497813045ad40280500a010b580500a0140280500a0140280106e0140180100a01400805006004008050060141b17506c450820df06c2741b0730605c1b8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 8 0x213c279240f67bc2707919e37c2707724a13cbd8891541d4278df09e7bc448ab0d61e4278f20e65e46f9251be5ec1191b48a39c7a9192ae394888d726a089ef84f09c1c49206f296138368cf1be13c9286a0d65ec278df09e37c2794b1122ac358df09c1a4bc99b24a37cbb8ab32248d228e71aa564248ff0921249a8227be04c0906702604c0982d024194668120c604c0a84f026244098130260b40986b0d41840e81302a04c0a84f0f25dc098730260b40982d03a0ac1e05f0260542781305a0aca582b0e610c478130d4174158431ba0ac478150d60a82d0591424e47a9391a80f017016009a241682c0ae0b41694b0581547684f1b20b41689705a20c1684f2ee1ac4b87311c14c1684f058144399d50e62202704d1424d48c9352b21a43401400412c113df03a0748481d03a0d8248371ba0741683103e0c44481d05a0740e83705411c1b89703a0b41881d06213c0e82d06e0741b89703a1ac1a04503a0c42781d1820ac6e81d0d610c158311120acec8340860dc448311120d02003f3ae5d4ab9750900f43401309591c1682c0760b4168960700dc7687905a0b4168970e40d44182d09e0b44b82d11c0cc1684f0d623c398793aa1e0188452524d4729351fc0bc348e32e40b4113df02a0501581502a0c01489502a058138151b205c3c81404a0540a83108408c0b81502e20c0a82d02e13c0a82d0620540b83d02e1e45502102a0b40b87902a0b43c8f312a0f40b8790861cc1e01f02a1cc1a01d06a23c1a01b06a2380ca1d24e4449384802c050098e2d120b41601105a0b44b00f26e0b43c00d05a0b44b87201620c1684f05a25c168831821e4168f326e3000487200e23c9792126a35c9a84800800c25972002089ef = true := by decide +kernel
theorem c8 : R 8 8 0x2044088110202ac0c81103a044088110220440c8110382c40881102206c0d81414a0443181b02a0441981909c2d42709509c1c0330572100e8150107660140880502204055805022014088050223449d80502200c0a8050220140281100a04402805022044028050002bc0280500a0140281100a0140080500a0140280500428c0280500a0bc0080413a014090b302424c0907b0241bc090640900e01400ec360040081d0302c4008010020005780100200c0881b002004008001520040080300600c09801022074168010020040080702e004018130020440080100e00c018130020440480100607400819060244180790601b0310550600dc0b0270602b2f78110202ac08811022044428101520440881105e044128110220440d82f0502840882f05e0940809b05c2384286a14e1a83586a0c01181a022014e740a81414a0c05188502a05c0a81702a0c4140a102e0540b81502e0546788503e05c148170520804c82102e0846708a1022a83a05e0a4110198aa0422a84f3df00e01c1980700e0204e80900e0240380903a01c0880700e0240609b01201c0480701204c0381101201c0480701207c1009900e024098070360343a8070120340481301a0bc048190382203f8340e60d03405c0a20d02183403a0d04b5c302613c0984f12c2540982d02613c0982d02424c1ba4902625c1809102620c098130260484781d0260540981509e3784681305a04c0981d03a0584581302a13c0982d1d20740b81302a1ac0982c1120dc0a84f06e23c0a08706e1e46f8231be6402c04c07e1100c92ed120b41682d0582150f8971060b46f08312e0b41689712e6704082d09e13d2489733a0b42784e0fe87c6fa1e0fa6752391b48e48c508a13ae4a50e921072089ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x20b41601f05a0b44b01d26e0b00d8d905a0b44b87203220c1684f05a25c168831821e00b82d26e3043c87202a2380901126803c9a00c01402003004004001ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d9
def R := chunk book p10u2d9 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d9 i n := chunkSafe noNext ok
theorem c0 : R 0 2 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d9 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d9
namespace Cp10u2d8
def R := chunk book p10u2d8 p10u2d9 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe Cp10u2d9.safe ok
theorem c0 : R 0 8 0x80b00114e3d8218a602c0080b00202c0000b00002c0000b = true := by decide +kernel
theorem c8 : R 8 8 0x2c0080b00002c0000b00002c0000b0000063d821 = true := by decide +kernel
theorem c16 : R 16 1 0xb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp10u2d8
namespace Cp10u2d7
def R := chunk book p10u2d7 p10u2d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem c0 : R 0 8 0x61f4388b40181bc3e00a0580200b0090f8018210020080b0020000580080b00311400021 = true := by decide +kernel
theorem c8 : R 8 8 0x147b8710e0040370051ee1f43e00c0dc0080a02c0280043e87001802c5a87d1ec3180188a0241080100916a2d45a0101080244500e084048008710e0040038b401e3d863 = true := by decide +kernel
theorem c16 : R 16 8 0x21f00b8b402e1f00b8b402e1f00b00202c0100a02c00804816 = true := by decide +kernel
theorem c24 : R 24 8 0x600002d14c058000160080b00b01602c0580b0000580200b = true := by decide +kernel
theorem c32 : R 32 8 0x3229c3f8700181bc3f00a0580680b01a00c0b00c0160300580c0040580600b = true := by decide +kernel
theorem c40 : R 40 8 0x380580e0000580600b01802c0600a02c030048160180361c00805803403816 = true := by decide +kernel
theorem c48 : R 48 8 0x200080b0100160400001601e02c0780e02d1140701601c0080b000 = true := by decide +kernel
theorem c56 : R 56 3 0x3c05c000180580800b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 8 0x40181600711400002058004058018f600010c7b01700e1c01687002e0080b = true := by decide +kernel
theorem c8 : R 8 8 0x80b00300a1c45a8710e20140289201c37400017168030168030060100580316a00c0100818c0045a0170061c016 = true := by decide +kernel
theorem c16 : R 16 8 0x70b2160078590a62480e0b0004058018020341080d0010b22480700d18e164538931240608400300601c038031ee0140201618c00c0200b0e21c43880500a2480a0dc0163d80904202c004498920280246301312629cb08931240409a = true := by decide +kernel
theorem c24 : R 24 8 0x2400c0b0010240580944588a0001600301a044108110050b21480e8930a61480c8f61b80180b88a040160038931262480a8931262480f0c60400142985203e24c298520223d86e = true := by decide +kernel
theorem c32 : R 32 8 0x2b1240b43802c0580b4498591241643802a05809c4902d0e00a016029126164490590e009816 = true := by decide +kernel
theorem c40 : R 40 8 0x94490311240b4498c602a24c490dc06222c450120b00901702b126160078591242c01700c0580281802c0621642c0080b00bc2c02d1680b816 = true := by decide +kernel
theorem c48 : R 48 8 0x89202e1600b03406c0b01b88a0641081a0160680c8160240340b01288b1140582c = true := by decide +kernel
theorem c56 : R 56 8 0x8070100b4038710120240406f006020160360740e02103a02c0ec4502c0680e01603806401021 = true := by decide +kernel
theorem c64 : R 64 8 0x841001604207c0102187c0780b40387c0781082003f00e0240480901026c0303d0120240406f00600c380430021c016 = true := by decide +kernel
theorem c72 : R 72 8 0x8030f80b0230420581102102c08c1102004208e0081f04208a0081f04300e1f01687d0f80f021 = true := by decide +kernel
theorem c80 : R 80 8 0x258020a01082301608e01c3e8b50fa1f02709a0022d02602d00601c0104a0920084280202e2d00b = true := by decide +kernel
theorem c88 : R 88 8 0x1180b04402e0080b0470041582105607e1f43e04f0f81343e8710061480c10808e00c0380700c150420471521f02587d0f81484d05407e1f43e0530f8120288030a404079 = true := by decide +kernel
theorem c96 : R 96 8 0xb0108160580800b02c03e05a1c01e02c08415811042084150100420861f43e0530a4078420430fa1f43e04f0a40704d = true := by decide +kernel
theorem c104 : R 104 8 0x11680582d0420581180b05a02c16c0103e0841600b05802c1600b = true := by decide +kernel
theorem c112 : R 112 8 0x300160bc188160620b8010210600bc0b02f05c05a1f00b05a02c1280b = true := by decide +kernel
theorem c120 : R 120 8 0x1783202c0ca2282e0420022a00b8a80c00b02f01715017816 = true := by decide +kernel
theorem c128 : R 128 8 0x87e0c80b0000000d0198310420bc198160660b80b00088a0c818821 = true := by decide +kernel
theorem c136 : R 136 8 0x700d80b0388020d41083606e0581b83500408614c2c02c0d80583606a05a0100b = true := by decide +kernel
theorem c144 : R 144 8 0x2602c0000087c02e1f00b0700dc0b01201711602016 = true := by decide +kernel
theorem c152 : R 152 8 0x80700e0002180500a0082102e02c0b00b02a02e1f00b87c02c0a00b = true := by decide +kernel
theorem c160 : R 160 8 0x20103902d008160168000e40b03980207c1083801700a0101680202c0c00b = true := by decide +kernel
theorem c168 : R 168 8 0x1d0160020040002d0001c8210431262281603602c1d03302d00a01016 = true := by decide +kernel
theorem c176 : R 176 1 0xe81a016 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 8 0x50090065500380901e03c0780f01e03c0280426a0200200301e03c078050082c4048070060382c8090a603c0780701e03c0780e18e0240380e0001640489301e03c0780f01e03c0080501e038848020000b40480200203c0780f01e00c0780700a01084 = true := by decide +kernel
theorem c8 : R 8 8 0x101214c0780f01e03c028041600380502c01e3d80400c0b23d80302d00c014290430a400816803006054078070060140100500601c2995500600c028042ee0242980f00c00837 = true := by decide +kernel
theorem c16 : R 16 8 0x40487f01c10c0380701c1080901518c10c0401301e03c0780f01e038588090a603c0180e0de01c0181500600c0201100e01c298072aa01c038050085840401101e03c0780500826c0487f01e0382c = true := by decide +kernel
theorem c24 : R 24 8 0x20240480803e02404809012014020dd01214c070020b007c0285202614c2901d0a406c298050084240485301c10c2980900a0382c80918e01c0780f01c2140380700804c0301900c05c0380700e01884 = true := by decide +kernel
theorem c32 : R 32 8 0x8090fc018218090fe0240405803e01c0480900c0ac0302700e01c0280421007c3f0080840ac01806012014298070a61480e01802a14c2980718e4140380500a1d8141e50060081380601201c0180700606c0385204a01c0101700e00c0302320a554298070360681025300e01c0180403601c0301500e01c0381221203c0480501e02037 = true := by decide +kernel
theorem c40 : R 40 8 0xd0068770ec0cc578770ec0843b87d0ee29c6d8770ec0c0bb01e01e0102100f00a14c008530a4074298530a60140287605c4d4040170060381680301e2482102d0100282102d0fc02021 = true := by decide +kernel
theorem c48 : R 48 8 0x40280500a0140280500a1485880f01203c040590a6024070430080b40200f0081b8078020540e02c03801a17c3b02f15e1dc3b0290ee1f4538770ec0d8a500f00601c03803006018138031ee0140203423c03c028530a6148128530a614c028050ec0c88f = true := by decide +kernel
theorem c56 : R 56 8 0x10fc0181687e00c0b4048030a40102c8520040b40301700c000168030060382180500a0140280500a1484d = true := by decide +kernel
theorem c64 : R 64 8 0x40380205a0200b8050080f40280401c0f84d03f0fa1f01d00c0de4100b80900c0b01e00a0580f43f87e0100e837 = true := by decide +kernel
theorem c72 : R 72 8 0x2008208030061482308500c1140385318e01c0395500a010210f300600c018030060240280416200c010400201640380205a004008030b2010378010020040080100a004018010103740180300600c0180900a01058 = true := by decide +kernel
theorem c80 : R 80 8 0x2008248030061482708500c1340385318e01c0395500a010250f300e00c298020201bc010490a410c0101700601c2980e0b200c0180300614c018030a6014020dd00600816 = true := by decide +kernel
theorem c88 : R 88 8 0x200c0180300631c018c700a010638020a200c018020301604d80700c15c6380718e01c0380602e0140205423e00c018020281602880318c1482c80300600c01803012014020b10041400904300e00816 = true := by decide +kernel
theorem c96 : R 96 8 0x40180300600c0480500826c0180300614c0185300a0105803c03c0b40180300600c0180f00a0105803d00614c040510a614824853124074028050ec168a580300406c0005900600c0185300614c0080016200c0180300600c0180900200063 = true := by decide +kernel
theorem c104 : R 104 8 0x200c0180300601c0187f0061fc028041e60081e807006008150621341881d8770ec1682c8af11414c5304f0ee2b8148770ec5801e8070120240387f0fe01c0380604e014020602680f4290570a614c2904d0a62481280500a1d82f1340ae1fc3f0220b81b83003b0ee1d82f05515e1dc458da0ba1dc538da0961dc570210ee1d8dc80300600c0180900a0104d = true := by decide +kernel
theorem c112 : R 112 8 0x80300600c0180300600c018050083740180300600c0180f00a0105803c05a0202180300600c038020d6008338050083703587e0c81a02c0660c80b40180300600c018c70020005880300600c0180900a0104d = true := by decide +kernel
theorem c120 : R 120 8 0x6d0ec0b40280500a1483706e0de17c2f8760b00040280500a1483606f00a004008050001bc0401701200816 = true := by decide +kernel
theorem c128 : R 128 8 0x8040ce010398040dc1c8320700840f8310380840f83087d0f80d03703f0f61e8378760be1ec3d8770f40cc3d87a23e0140180500a0003703e0da1d82d87b0be1dc2f02f0be1e879801002004008030020004d = true := by decide +kernel
theorem c136 : R 136 8 0x40485301e0383e80f01c26c0407f0a603c0707d01e03c0780f01e01c07807062038b08030081ec070590120083d80f01e03c0383101e03c030f300a010358040ec1c83c09a0f21f0340740e01bc028000ec1083b8051ec1d02c = true := by decide +kernel
theorem c144 : R 144 8 0x100a014028050120140409b00a010408520b2024038000fc1640080010214c0306f0121604080f01e03c0707d01e0386e80900e0183f07a0de0242980f01e03c0707d01e038638080fe03821 = true := by decide +kernel
theorem c152 : R 152 8 0x20204580f01c2140780e13600c0181500c2204380700601c0180701c2140380300e00c1880f01e01c0780700e0c11380300e0082180300e010418520de024038020fe038378030060084185300c2140485810603c0780e0fa03c070c700a00016 = true := by decide +kernel
theorem c160 : R 160 8 0x2018498590081642c8581202282c8030060540780700e00c0109300601c2c96100e008a58090b2164030901102104c0970065804a80901e03c0780f01e03c0708701c52c0409212203c0780e10a03c070c7012160450880b02384680901e03c0780f01c21863 = true := by decide +kernel
theorem c168 : R 168 8 0x500a318c10c040a101e03c0780f01e038588090b201c0180e0de01c0181500601c0109f00e01c2c8072c201c0313501027c0780f01e03c0709a1382684c08e0b0274010961181604d8021282302c = true := by decide +kernel
theorem c176 : R 176 8 0x8090b21604805815a01c2c0a10b2160558590a42a06e80100e038418520de0242c02d01231c0380701e0384280700e0185080614e0185280700c374048a700c10c0380700e0382c = true := by decide +kernel
theorem c184 : R 184 8 0xad00c258210b90060184b8090b201c2c85815429c2c85816c28c038a700e318d18030042d40309700e7b40180700601c2c0b300e00c0380214a1605888b00c2b8fd80700e01c010a900e0185180618e0040380f004164078a700e0082c001012024040ad002024048090120206e = true := by decide +kernel
theorem c192 : R 192 8 0x40080f00010c0080e1021482c0be178260210be174258210bc1742502180700e164038070b201c0380700e0187980914e01c0405815a01c048090102e4030b500e0186e = true := by decide +kernel
theorem c200 : R 200 8 0x4e80300e01c038070060185a0c41b8274548590b21642c0b30b2160610dc1882342c8581861642c8581620140183e0604785609d0081084e8070b20142c8590b02ac2c8581803cc0480405a0245380701c1640485901e03c0780f01e03858 = true := by decide +kernel
theorem c208 : R 208 8 0x4040c901e03c0780f01e038420c701201c0380e0b20240780f01e03c0780f01c2c40280417c2740206f0082f04d8040b2014020bb0060103709d0042e0638040dc318468590b03042c8590b02dc2c80507c0d88f = true := by decide +kernel
theorem c216 : R 216 8 0x80701e03c0380700e01c038070620187980701c1e8218060f40b0670cc11c108670ca11810c290c811410c048921902202c0cc1960240780f01e03c0780f01c21879 = true := by decide +kernel
theorem c224 : R 224 8 0x80900e01c0380f01c2140480700c10c0380701c10c0480f01e03c0780f01e0385880900e01c078040de0240780f01e03c0780f0020406380900e01c078040de0240780f01e03c0780f00604063 = true := by decide +kernel
theorem c232 : R 232 8 0x344030ca0860240380e086024038070101600080901202404809012024040b101224c070c80b20200b80901e03c0780f01e0384d = true := by decide +kernel
theorem c240 : R 240 8 0x34c030ca08614c290c80860245380701c1640485901e03c0780f01e038580d10003382180701c0b40380f00a2982c0d101033021 = true := by decide +kernel
theorem c248 : R 248 8 0x10a61484804301201c0380e0b20240780f01e03c0780f01c2c4008021a833c028001083486702d0a6148160d41a4330210d500c32821 = true := by decide +kernel
theorem c256 : R 256 8 0x6c0dc058374010d61181642985805a024028060843686c09808436c0380612c1606c8061ac10c048050a42482c = true := by decide +kernel
theorem c264 : R 264 8 0x80500c288210df00a01c038c60de0106f0a008601c0280208601c0285213c1640480700810c0480300603c0181101e03858801002004010db0002704d = true := by decide +kernel
theorem c272 : R 272 8 0x80712601c0380712601c0380700e580790e100e01c030ae0dc3685602c1b6014290df0a624c298590a42ac2c0f30082a4000430121640780f01e03c0780e1620106f80700a0185308500e0187080700e01c0380614a0186e = true := by decide +kernel
theorem c280 : R 280 8 0xd81a4340710581c629c030d60b20140180700e01c5308501229c0380e0b20106d80700e0185c08500e24c0380700e01c4980700e01c030f21b601c0480901201c0380700c2d4030f21b61487085312614c2c8521661606e = true := by decide +kernel
theorem c288 : R 288 8 0x40280500810c0085900810c020170021640204300a01400043012010168090080b06d0d41a02f82c = true := by decide +kernel
theorem c296 : R 296 8 0x8590b0390210ee1d83a0210ec1cc3a8218581c80b4048230a43902c0e90460087380901e03c0780101c374040e501e03c6880f01e03c0780101c3cc020e21ba0102c = true := by decide +kernel
theorem c304 : R 304 8 0x10103e44980f01c1bc020f700a014008041ea010770c700a014028001e43b0420f61e03b0218590b00b07a0f21e03a02c0f3004398210f100439821 = true := by decide +kernel
theorem c312 : R 312 8 0x80802e0387c02d01203c0780f00603c0180501e0186e80901e03c0780f01e00c020b100e0040704300e01c0204300e01c020f80b03e00b = true := by decide +kernel
theorem c320 : R 320 8 0x21fc0080916a038378090122d40488b00c2140488b00810c0485900a0382c80f0000b40488b01c10c0480f01e03c0180f01e03c078061ba0240480f0060240180501201863 = true := by decide +kernel
theorem c328 : R 328 8 0x101e01c0780901200c0480901031c070fe1f83a02c0ff116038210fd1143987d05901203c458050101bc0488b00a0382c809126248720590121640280501e03842 = true := by decide +kernel
theorem c336 : R 336 8 0x101005c0485900a0382c80802e0240780f01e03c0780300a038630ff002000210fc1d8400211011143e87505900e03816 = true := by decide +kernel
theorem c344 : R 344 8 0x100e0081680701201c028060de0240302d01040c0280e0b20240780f01e03c0780300a01c030dd00e00c0180100600c0480700c31c0401701201816 = true := by decide +kernel
theorem c352 : R 352 8 0x100a01c548c500e0140c80700e004038b500e03c0314b00e01c020430120081680701201c028060de0180b80700e00c0180700601c0480618e018818030081640380700e0242980700601858 = true := by decide +kernel
theorem c360 : R 360 8 0x100e02402a1b00e0140309b00e0240080300e00c0180900031c0380700e01c0489300e1605880700e01c0380112601c2c80700c3740380300e00c0780700e00c0380f00e0188480700e01c0485900e0084d80701201c0280500c2140380300600c0380900e01858 = true := by decide +kernel
theorem c368 : R 368 8 0x3f8790fc08601c038070120240480620e018790dc20c3988204300e01c038070121604280700e01c048090120187e8061e201c0310900e01c0380701222c0380300e0186e80700e01c0480900e03c0380618e01c038090120240388b00e00863 = true := by decide +kernel
theorem c376 : R 376 8 0x40101700601c048030020004280300e024018010002140180701200c0080010a00c0180100a0140180700e01c0280500c4240180300601c038070b026c0401700e00c0180100e00c0180900e0186e = true := by decide +kernel
theorem c384 : R 384 8 0x1002004008010b20042f09b00e0381680100214c008010b20004d80100200429801002164000b100e0040180300e01c0480700e0186e1061da000840582104107504300200816 = true := by decide +kernel
theorem c392 : R 392 8 0x101005c0480f01e03c0080f00826c048c700e03c0706f0121fc0704300e0181680901e03c0780101e03c020b100c05c00801002004008530021e858 = true := by decide +kernel
theorem c400 : R 400 8 0x200c0702c21a0201610c2140b40410a05a0243f8080840040480901202400809012010588090a603821 = true := by decide +kernel
theorem c408 : R 408 8 0x20240780f01e01c0080f01c2c40080e0580040380400010c038040584340002d00842c0004300600816 = true := by decide +kernel
theorem c416 : R 416 8 0x20140702d01231c0704301203c0780f00a03c0780f00a0106e80901203c028070020240480818e0248280701c1640401701203c0780f0320140780f01e03c070f301203c0780f00a01c0080f01e0386e = true := by decide +kernel
theorem c424 : R 424 8 0x80100a01c028050082140211005a1f88710008609c520fe222380860842224140380e0b209c520fc1a23808708421e1fc070fa0b20240780f01e03c0780f01e03863 = true := by decide +kernel
theorem c432 : R 432 8 0x101203c0780f00e0040780f01c3188b8770ec1088a11a058468891180861488b02c2280588a11205a1480b = true := by decide +kernel
theorem c440 : R 440 8 0x918a90080e82c87e2400b5218b02283608f8e010847c0311c2241640485301c10c0480f01e03c0780f01e0105880602e0200b = true := by decide +kernel
theorem c448 : R 448 8 0x100c05c00801002004018002460040003e1ba4100b88a2420382111e248468211250044708c0590b21488b04304e2c0910da07a16842 = true := by decide +kernel
theorem c456 : R 456 8 0x20189480700e01c038072c201c030dd00e0109309e0b20240380701e0103780901e03c0780f01e03c0781018e0240780f01e014008050082c40480f01e03c028010020005880802e0200b = true := by decide +kernel
theorem c464 : R 464 8 0x4030170a20888112c2564784280901e03c0780500a01c0080f01c3740412b01c10c0480f01e03c0780f00a0105880500e01c038580de01c028020860109380700e16037 = true := by decide +kernel
theorem c472 : R 472 8 0x20189a80700e01c038072c201c030dd0084cc2c04300c4b40704225e01c010460b219413130250114130842620242980500e3182109b00a0140080500a0142c09b0ca0989712608209842 = true := by decide +kernel
theorem c480 : R 480 8 0x2024028060844dc0380209c164328262704d0268261084e40485300a01c6304a1360140280100a0140285813619413136264124130840020109980700e16037 = true := by decide +kernel
theorem c488 : R 488 8 0x13b00e008a10580de194131401c015c130842820242c80500a01c6313e0a831c028050020140280500a1609e0c700e0081613a0a40b4328262743782882610a01c0180300601c0480700e01863 = true := by decide +kernel
theorem c496 : R 496 8 0x8050084f4028a80de00c0180100603c0208500600c0180700600c0480416200c018070b200c018530082c09180827601c008930b04dc2c8530ec16884803006004078040de00c0180300603c0208500600c0180101e01042 = true := by decide +kernel
theorem c504 : R 504 8 0x40480500e2982c1230120150d8a900a01c5306018c48c29852282024008930a44e4298530ec1788f80500a0140080500a0144980500600c541082822a40205c0b20240413f00601c5308500a0040280428a0140280500a2a06e80500851021 = true := by decide +kernel
theorem c512 : R 512 8 0x2942e8a404300600c0180719600c0380223e00c0114700847c0180300600c0385300600c3f8041b851c3f80e2381640385300e0242980700a01c0380700a1d8841230120083105900c50c0104300e14c038090a601c3f80500e01c0395500a1d89a = true := by decide +kernel
theorem c520 : R 520 8 0x202453806240164138b02a85383585a1085542906808609c5210629a380a90842a4428820422a05386a14c2941b8a785300c5202c14d00c32821 = true := by decide +kernel
theorem c528 : R 528 8 0x8010a600c7b1560de0040102c28c49016805002044008030020140880428a0040010900a01c0280500a000428010001b8218010001b02180822202021 = true := by decide +kernel
theorem c536 : R 536 8 0x574018000860040080500a00c02805008544008050020440180500a2fc02804346004018110020040114f002008ac0dd008534000ce0b056c02804294564020842b2008a408c0b200429805000558378010a622821 = true := by decide +kernel
theorem c544 : R 544 5 0x801006004018002a857c028000f0370b01530004202c9e5162850af15c0ec210af8010081d02c80500857021 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160))) (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (cs c192)))) (appendSafe (appendSafe (appendSafe (cs c200) (cs c208)) (appendSafe (cs c216) (cs c224))) (appendSafe (appendSafe (cs c232) (cs c240)) (appendSafe (cs c248) (appendSafe (cs c256) (cs c264))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c272) (cs c280)) (appendSafe (cs c288) (cs c296))) (appendSafe (appendSafe (cs c304) (cs c312)) (appendSafe (cs c320) (cs c328)))) (appendSafe (appendSafe (appendSafe (cs c336) (cs c344)) (appendSafe (cs c352) (cs c360))) (appendSafe (appendSafe (cs c368) (cs c376)) (appendSafe (cs c384) (appendSafe (cs c392) (cs c400)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c408) (cs c416)) (appendSafe (cs c424) (cs c432))) (appendSafe (appendSafe (cs c440) (cs c448)) (appendSafe (cs c456) (appendSafe (cs c464) (cs c472))))) (appendSafe (appendSafe (appendSafe (cs c480) (cs c488)) (appendSafe (cs c496) (cs c504))) (appendSafe (appendSafe (cs c512) (cs c520)) (appendSafe (cs c528) (appendSafe (cs c536) (cs c544))))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 8 0x40783f0020140580b00a02c0580a0120040280b02202c0580b016028dc80f00e0180583f00e01c0580a01202c0480b00e1340480701602c0580b01602c0580a44e03c0380a00c00c0208501e1dc0580b0140140580b01602c0580100a02c058102c201c0381701001c048070124c40380900e0240500501201c1980900e02403809016024050010164c4058090120cc0481d032024198326b603c0100301600c0580a00202c0380b00601c0580700a010bb80f0e200c3880a0de03c1f80300600c0580b00602c0580701602c0580b00a010bb = true := by decide +kernel
theorem c8 : R 8 8 0x203c1f80100202c0280b0160280f80b016014058110160140280434601c038170100840486f00e0240380900e0240501f01201c048070660240380b00e1340480b01602c048090660240c81860600c0181501601c0280202e00c0180602600c0383f26601c0180100a010e780f07e02c030140202100e01b0064c80c80f01602c0580b01602c0500f0160140217701c0580a80101602c0500d01602c058010160140214b00600c1880202600c0301001e01c0180700600c018070140340380309a01c018070061340380b01602c0381b034b5c078070060040200b00a02858 = true := by decide +kernel
theorem c16 : R 16 8 0x100e01c038170100bc038090de01c0480700e024038070120181b80700601c0380709889c0380701601c038090de01c0480700e01c0b04100e0240d80700e0201a80700601c0380709894c0380f07e03c1f80b00e0240580b00e03c0580b01602c0580b01602c0580b00a0110803f01c0f40503b07c0e40780a06e0281a80b01602c0502901602c0580a01a02c0580b0140240580a04602c318625ae01c038170100cc0403100e0241980701201c0480a0520240380900e02c0384d01202c0580b012024198090660c96b80f00c0b81602b01601c0580a05202c0580b01601c2680b00e02c0580901602c0580a44e01c0381701009c0402500e0240380900e0240502301201c048070660240380b00e1340480b01602c04819030b040787f0160140002101601058 = true := by decide +kernel
theorem c24 : R 24 8 0x40780b0a60fc0580b01602c0580b01602c058050160440580b00a02c318050087ec0787101203c058020ae00c0580200e010848090060c02b8090120082a80900e0241980900e0241f87101202498809012024048090120140226901e0f82a80f00e00c0580b01602c0180b01602c058030161340580a00a02c0580b01602c058624d20240403d01205c0380900e05c048070101340404b00e0240380900e05c078070620240780f01e024048170120640c2ed01202c0580901202c048070120cc0480701201c0384d01201c04807012014021fb00c14c0703c0a21c4378070100b82780b0de0182680b014124050400740c80880a01c0b00502700a0114a80700c12c0404901201c048070360241f03901201c3780900c0c4048070120f82386e08a020158b507e0240404301202437809032061ad = true := by decide +kernel
theorem c32 : R 32 8 0x80f07e02c028040760100a80418c1740280507e0041f83f07c0e41f83f07c16c0083f0ee1dc0283f022014021e50020282a8010021dc0209b07e03c0280006a0040209b00600c18803012014010590062bc0380300601c0180100a010c680f15e02c048000de0382c80101602c0586701602c0080b00202c0280429603c038070fe02c0580501601063 = true := by decide +kernel
theorem c40 : R 40 8 0x2e8070120240280700601c0404b00c19c0306300201c0380500e044028043c81743f048036010370670060180d80507e01c1f83e0b600c0380307e0f82383f00e0fc1f80717e0048280700a0145b0644fe00c0106300600c0301b00e00c0380303600c0180707c1840380300e00c0380300e4cc3704500601c0193300e2d48293307e01c0d81a0bcdc40005700202c0080410a02c078030001040080b0082c40080407e0140206f01e03c0205d0020040280f02203c0780e07a0040280f02203c0080501e0440780500a0111e = true := by decide +kernel
theorem c48 : R 48 8 0x100e01c0580700e0243780701201c0380702c1b4038070041ac0380300e01c0384c42203c3b80a0d601c0180b01602c0580301602c0580b00602c2680b01602c0580b01602c3123d01e1fc058050000840580416203c1f80100202c0280b0160280f80b01601405811016014028043441a40780500814c0201d0082c03487f00a01028804036014020c701e1fc0280409e0100c80416203c3f80f00a0102680501e01063 = true := by decide +kernel
theorem c56 : R 56 8 0x80500a0140280500a0140206f00a0140280500a014028110060140280500201c0283e44e0140281b00a0140280500a0140080300a014028040e20140280100601402805032014038050360145180517e00c0381b264c640280f00a0040780a10a0140280500a0140280500a0140206f00a0fc3d13500a1ec078010141bc0580e0da0040580410a0fc0706b0020103780f16a02c0380b0041b40180b00601079 = true := by decide +kernel
theorem c64 : R 64 8 0x100e014028050081d40280400431c078070041d40180301602c0580b09a01c0380b01601c0380b01602c0480b0160280080500894c0107300a00c0180b016014028041ba038398030e202c0180a0402c4078030060fc0580301602c0180b0160280f80b01602c0280431a03c0180307e02c018030161340580b00e02c0580b0160240a80701602c0180b01602c028044a603c3f80b00a010108050160106380f07e0040280100a02c0580a03e0040280b02202c008050160440580500a010fd = true := by decide +kernel
theorem c72 : R 72 8 0x40180319600c0187100601c0180700600c0184d01600c0380309a01c0180b01601c0180700601c0584d0161bc058030220418c8050020140880100a0040280114e36c0280100a004008015220040080100229c00803002004008024fe00400a910020040080114e36c008030020040080100219c018010060040080101602c0186709a02c0580300202c052ed002004028010220040180100e0140081100a004028042c20040080100a00408807002014008110060140080500a010bb8070065540180300601cb580700e01c0380316a01c3880700600c0180239e03c5a80900602c0396a0e80186380f0ee00c05ad901602c0380301602c0580701602c0580b0160280280b00e02c0580b01602929 = true := by decide +kernel
theorem c80 : R 80 8 0x40783f0060fc050840f2008080c61042040386e0fe0083e80f01602c0580b01602c0580b0160280780500873c0707b0041e40180301602c0380b01601c2680b01602c0580b016028068050087ec049b100a0140207700026c0707701602c0580b00a02c3180b0160140080100052c0180319600c0187100601c0180700600c0184d00e00c0380309a01c0180b01601c0180709a00c0380b09a02c3780b0060440832f00600c018cb00600c018710de00c0380300601c2680300600c018cb00600c3880300e00c0180700600c018030fe0040030300600c658030061c43780300e00c0384d00600c0184d00e00c0380309a01c0180b01601c0180700601c0584d0161bc058030ce199a2 = true := by decide +kernel
theorem c88 : R 88 8 0x80810a0140280500a0184d08b0c2014028041060140201c18c22c5f80700a2fc02805008204028040342208f8bf00a0103f80410c0604d8bf00a0103e804030214048020f60143d80500a0040280402c3cc3d86100a0140207900a0100a0c700e01c0b80a10a00c0380300601c0a07b00e00c0483f0de0240380700e01c039b100e01c0301300a0114a = true := by decide +kernel
theorem c96 : R 96 8 0x80f07e01c0180b01602c0580b01601c0580b0060140216100600c658030061c40180700601c018030061340580300e00c2680700602c0580700601c018070161340586f01600c0881063203c3d80700602c0580700602c2680b00602c0580b00e02c0580300a010e780e11e01c0180b00e00c0584d01602c0580b00e02c0580700a010d180f00600c3d80b01600c0180b09a02c0580301602c0580b0120540580301602c0580b0160292980f00a0145f80b00a004020b101e0140287b00a0140180101619c0280b0160140280b00602c0281100a00c0080b01489c0708d01602c0580b0ce02c0580301602c02801002000b0 = true := by decide +kernel
theorem c104 : R 104 8 0x1006008488030060fc0180700601c0180b00601c0184d00e00c0580b00e00c0380300e02c2680a03e02c01811020b5c0780500a6f40208d00026c078050020140580b002014058050160140586300a0040280b01619c0080b0ce02c0280447a03c0580500a2bc0580500a02c0880b00202c0e80501602c0580500a02c0280b00a044008050160293f80f01e01c0180f19603c3880700603c0780301e03c0780701e03c01805008794078710160082c80300600c6580300600c3886f00601c0180300e1340180300600c0380700600c0180b0061fc028044fe03c3880700600837 = true := by decide +kernel
theorem c112 : R 112 8 0x80e12e01c0180b00e00c0584d01602c0180b01602c0380b01600c0280439e004008130020040080100e004018010020040080012a00c008030020040080700600c0981514e17c0180100e01c0d2ed002044008010020040009300e004018130020040080100201c0980100604c0c80100201c018030260540780300604c0080700e0c1a280100219c0080012600400801002004008010020040080100200c0580101c7940180300a00c02805002384008010020084980300c244018050060140780501e0110880100a0040280100a0042f09500a0040080100024c0080100200400801006004052110060084880900601c0181500e00c0180301200c0380300e00c0a80f00e01c0180700601c0481501205c0480302204176803006008488030e21bc0180700600c0384d00600c0180300e00c0180301600c0102100a01129 = true := by decide +kernel
theorem c120 : R 120 8 0x20240381616200c0180815600c0180902a0240183f0121b8478090120240a80701201c0380901202012805008b040480215201c0180902a0205380615e020568090121bc0380900e024028043ca0385580215200c0580301600c0580b01602c0580b01407c0580b00e02c050230160140223d01e00c010a701600c0180b09a02c0580701602c0580902a01c0580b00602c0580b00a0111e80300426c0480300e00c0a80700600c0180906200c0380300e00c0a80f00e01c018070060240b80700606c0d2c100600c0109b0042905180300e00c0180709a00c018030042840380300600c0580204e0140225301200c180a100600c0409900e00c0481501025c0309f0102740480804a01c0480700e014022530060084d8030042640180700601c0180b00601c0184d00e00c0580b00e00c0380301408c058030c61894a = true := by decide +kernel
theorem c128 : R 128 8 0x4018030042d40187a17e00c0180702a00c0180709a00c0180300600c0180709a00c0180b00600819805008aac04803006020598070060240a87b00c2f4040bb0120240403100e0240380900a011088030060085a80300600c0180300600c0180f00e01c0180300e00c0180f00a010fd8030060085a8030e21bc0180300e1340180300600c0380300600c0102f00a010fd80300600c0a80300601c0180300600c0180300e0540180300602c0102d00a010fd0b30061c4030b816c0a84d8030042d40180216600c0384d00601c0180b00601c0180b01601c0180700601c0584d0140a4058030220415580f07e00c3d8030142c40580a04009879 = true := by decide +kernel
theorem c136 : R 136 8 0x8030060085a8030060fc0180700600c0180300601c018030040dc0080039e00c0180300600c1f0c300601c0180300430401803006004018020d6004001e501e0fc0380300602c0580b01600c0580b01601c0580b006014021a300600c0180700600c0384d00600c0580300602c028042c201c0380300e01c0380300e02c0380300e00c0280429600c0180300600c0180309a00c0180300602c0380700601c0180700600c058050088440180300600c0184d00600c0580300600c0180700600c0384d00600c058050087ec0180216a0240180700600c0180900601c0a80300e00c0a80f00e01c0180700601c0481501205c0480302204160 = true := by decide +kernel
theorem c144 : R 144 8 0x40180300600c0380300e00c038030060fc0280426a00c018150060084880300600c0580300e00c0380300600c0180301e00c0380300e00c0180f00a0113f80300600c0180300600c0380300e00c038030040fc028042ee00c0584d00601c0180300e1340180300600c0780300e00c0380300603c028043f60386880300e0085a80619e00c0180219600c0380300e0086080f01e01c0180700601c0709b01c0f4078030220416b8030060084880307c3340180700600c0384d00600c0180300601c018020f200c0103b00a011290cb00600c1f8070060f8640b307e01c1f83e18c2a41f8760720186280707e0140221100600c0180300e00c0180709a00c0180300600c0180f00a010c6 = true := by decide +kernel
theorem c152 : R 152 8 0x8030060540180301200c0380300e00c01802192024018070060540380301601c0380300e00c0380902a02419809006044083181ba01c0180810200c0183e1920241f83e18c2f41f8710de01c030b907e01c2680707e1c40380816e2d4040af07e1d82380500a2d86d35b00e0186c8081020240380900e0240380907c35c048070120185d80900e1c4378070103545a86f00e024040ad0121bc9804501201c0d81a1a4e1c0480900600c040c500600c048150120085c87b0120240481500e01c018090120202180700e049348030060540180301200c0380300e0540180300430c0380300e00c0a8070061c41f80700601c018070120540486f01200c0981265e00c0a8030060086080900601c0181500e054018030060240a80300e00c0780700e00c0380300e0240a80902e02401813024c640180309a00c010c100600c0180100600c0180700600c058030041b4008003ca00c0584d00601c0180300e1340180300600c0180300e00c0380300e00c0180f00a01113 = true := by decide +kernel
theorem c160 : R 160 8 0x1d600c388020fc2002804e16200c018021d201c0180300e1bc0180300600c0380300600c010e700600872805008844018021be00c0187100601c0180700600c010cd00e00c378070042fc038030e20fc3780700601c018070f438c5a86f0e200c0881068a00c018021c200c3886f00601c0180300600c0380300600c0107d006008278050088440180319600c0187100601c018070061340180309a01c018070061340380309a02c0580700601c018070161340586f01600c0881068a00c0180212200c018030061c06f80300e00c0180719600c0180300e00c07803004134028044a432c0480f00600c078090e20186e8081b20240480809601c04807012014021e41961c43880210012042 = true := by decide +kernel
theorem c168 : R 168 8 0x40180302a00c0180900601c0180700600c010ed01200c0380302a01c0180b00e01c0180700601c048150120cc048030220418c80300600c018030060087680300600c3886f00601c0180300e00c0380300600c0183f00a0112980700e00c0380700601c010ef00601c0180731a01c0180700603c0780701e03c018030208f4038021de01c0380700601c018061da01c0380700601c3b80b00c1540380700600c0280447a00c0180300600c0180309a1c40180700601c0180300600c078030060fc028043f600c0180300600c0180300e01c0380300e00c0180900a010bb80301e32c0180700600c038cb00600c0180f00601c0180700600c0180900a010fd80300600c010ea1d200c038030060187080300600c0380210600c0105300a010fd = true := by decide +kernel
theorem c176 : R 176 8 0x4018030060140280302200c0180300a0140180300601c0780700a00c0880500a0140280302203c0280452a00c018030060fc0180700600c0280300614c0280429600c028061f20107b80507e0107a0dd00e01c0b0f300601c0180300e050788070060fc0480700e01c0380737a01c0380700a0111e80f07e00c5780a1e60084d80e1e200c0180301602c0180b01601c2680b0160140580b016014021b90060087780300601c0183100e00c0180301201c0380300e5540180f00601c0183100e0c40180901201c0a8150060640c30300e0087780700e01c0381500e01c0380b00e01c018060ae01c0180300a010f2 = true := by decide +kernel
theorem c184 : R 184 8 0x203c0180500a004020f100a0102c0dd01e2bc03805016014028050060140280500047c0780500a0040280b00a0140080500e00c0584d00a02c0280b0c602c02805002014058050160440580b0ce014028045da00c0180300a0140180300600c028050060440180300e2bc038050060445780500a014578022021fc0280455601c0380300a00c010f900e00c0380900e01c038af00a01c0380700a010e78021ee0140180701201c0280300a0140180500a0141f0fe2ee01c0380700a014038061fa014028070360240380900e024028070362bc0280515e0140280703601c0393300a0107d2ed00e01c028050003d40280500e0440080903a0140180100e04c0280515e014038050220040280700e0494a = true := by decide +kernel
theorem c192 : R 192 8 0x8b00a014008050061ec0780500a004020f707c31c0287b00a1ecd487b0f60143d8050be0145706f07e2b82d805118409818010020040080500600877805002014009a9006004008050060140080500600c082110060140280100a00c01805006014018061da0140180500604402805002014058050160111e8030060140180500a0140080500601861801006004010950f60140280100a17c3d83f0f48f4018030060140180500600c0086100601860801006004010930060140180501e03c0780e47a03c028050f60140280300202c3380501602c0280501602c0281100a00c0080b0148440080100e004008050020440380100a004088050020140080500a010dc80f00a0107980500a0204d = true := by decide +kernel
theorem c200 : R 200 8 0x200c0280300a0140086100a0040280302200c030d100a00c028030220140280100a03c0780f01c9a40180300e01400805002014018110060186780100a00c088050020140780500a011088030060140280500a0140181100200c0384d00a0140181100a0140080500a0fc0280444e00c01805006014028010c2014008050060440180612201401805006044028050020140780501e0113f80300a014008050060140280100a00c030cd00a00c028030221ec028050020142f87b07e1e92980500832c0208b008174028010026307980300a0140080500600c0280300a00c030c900a00c028030220140280100a02c0280b0088f0828050060107c80500a0f858 = true := by decide +kernel
theorem c208 : R 208 8 0x40180500201400805006044018061c2004028030220140080501e014028043ca00c0180500a004028030060140384b00a0040280302200c030df00a00c028030222fc02805002014538bf0fe2f96b80700e0140280420a0140280702201c0180902a014028070362bc028050020140280702201c0381300a0115580211601c028041ba0140180700a00c0280500a004028040cc428d110a11243c461035243fc5b0db11a1642c85911a2dc4606511a230d108b00a0140080500e024028090320140080500eb6c038081b20140380500e06c5f80700a2fc0280700a01c0d80700c18c0210865c22c028050020143d87b00a1ec020fd07c35c0287b00a1ecd487b0f60143d8050be0143d07107e1e8308051184196b10811243c461075243ec5b0d311a2342c8850b22342c88511a2dc4605f11a230fd = true := by decide +kernel
theorem c216 : R 216 8 0x80f00446c0580301602c0511901601c2680701601c0d8062ee00400807002014008050020440380100a0040880100a004028050086e4028041d6010458610081a40286101e03c1311f01e014028bf0160140008700831c018050060140180300a01c3080500201401811006018748050060140181022e0140280100a1808910f04caa88b84b00a2fc0280500839c021102184508411300a0145f8050004404d10f00a0107280421a0104d = true := by decide +kernel
theorem c224 : R 224 8 0x100a0109780500a06c0280500a014028042620140212b00a010901a30084c40012d0020109480507e004008062120140212f00a014028a300a0140212d00a0140280500a0040280500a18c0280501449c0580100a18c0511f00a004052ed01c4ac2f8070044a40580a24e01c0180b02a02c0580b01602c0580700e02c0580a23a02c0380b0120cc0380858203c038062484808d08501e0fc0580b0160289180b0160288f80a21201c038170104940480701201c0486f00e0240512301201c048070660240380a23a02c0480b0120288c8090120c96b80e2420fc0580a23e02c0580a23a02c0080b01606c0380b00e130d1 = true := by decide +kernel
theorem c232 : R 232 8 0x2038a714d00a02c0580b0145140580a27e02c0280b0c6028bb8030060c40114b006018a414700e00c0380300600c0380a28a01c018070061340384d0644f40380309a02c05807014bb40180306200c018062845040380300e00c0180300e0289f80700601c0180700601c0180709a0c89e80301602c0580b00e0198c80f00e0109d80426c484050b10044ec038042720140213500a0fc0280621203c2f13900a0140280b00a02c3180b0160289980b01447c0580b0006e4071370bc4d4048070160289980900e02c1980b01602c0580b01602c0511d01201c0584d0160240427f00a0109780500a0140281100a0140280500a0140280501e014028050020140280f0020191e = true := by decide +kernel
theorem c240 : R 240 8 0x80701e17c0785f01601c0480b01202c0780b01602c0580b01602c0580b01602c052102e6038b880a2de178b680e2d603c0516901602c0580b016028ae80b0145140513301602c0580b04c48c0580a2acb5c0380702e020b38082ca01c048070120cc038090145740480701201c0580709a02c0580901602419833012024192d701e018b11602be02c0380b0145740580b01602c0384d01202c0580b0160240580b01489c0380702e020ad8082b201c0480701201c0480a2ae0240380900e0240383301601c2680b016024058090660c9608030060540580700e008a780300e00c0314b00e17c6d80700e010d180f0be17c0314c29050c020b02a854c018da2a203c0580b01602c0580b016028a380b014500c6 = true := by decide +kernel
theorem c248 : R 248 8 0x10120041b18f01200c0418d01201c04833012018948090be024048090121bc048090120211e80f0be01c0118d01e02c0180b01602c0580b01449c0180b01602c0580b01448c0580a44e0240417101205c0380900e0240381701060c0418100e0241b80701201c0780706203c0780901e0240b8170120240b2ed01202c0580901202c048070120cc0480701201c0384d01201c04807012024041fb00c62c071703121f45180630e020c280f010588c180b0145f8bb80a2dc598a480a28c4d8b08222485694a80700c6040417f0123140380900e0242f16d01201c5180900e02403165012178be8a22f617c538082be02437807012020bc3190120041b17701203c62807002020b580900e0241980900c4d404175012024048090de01c048090109fc0380700e05c0416300e0245180701201c0380900e024038082d201c0180700e01908 = true := by decide +kernel
theorem c256 : R 256 8 0x101e2bc0180900a0140209b01c6540280b01602c0580b0c60140581101602c0280b0c45dc0787d0120140280b0086485880f0be0140280500a02c0280b0c60140580b01602c0580b014640d180700e05c0419301228c0380900e024038090146440480701201c0480706602c0384d01602c0480b0120cc198090120c98180f00e01c5380701602c020b101e02c2c85f01602c0580b01602c0580b0160140580b01602c05805016188f280f0fa0240180901e018c780a25449079 = true := by decide +kernel
theorem c264 : R 264 8 0x100a000c780a2601bc028050085cc0206f01e03c0219900a0040880500a03c0280f0360140780e2e203c0280e25e0140780f01e0111e80f0be17c028050085b8a680418c664038050be0142f85f0be178b685f0bc65c0285f1460fc0283f0ec6e40080700a02c0216a2720f858805016000c612d07c2140180306200c04807004654018af00e01c0380300e010b0 = true := by decide +kernel
theorem c272 : R 272 8 0x100e01c028050be0140280702200c0280500e020c285f00a0140380700a01c0180642203c5380700a0140218301e0106319900e0240480501200c04807010600d180633e0140380500e018d119900c5f8a98040dc68c018062a60242f8070be178cb80300e00c2f85f0bc5f42f85e34201c0280703629c038be4a600c0119f00600c0315300e7b40180700600c018070bc6740380300e00c0380300e28c018071b6288bd8030bc66c45807168c640080700a010bb80a27426c058042ea29c0380500601058 = true := by decide +kernel
theorem c280 : R 280 8 0x80f0e201c0480914e02c051ac18e03c1f80f0161640580b01602c0580b01602c0580b016028d580b01602c051e501e01c0280635a0040509b01e00c0280500a02c0580a3560140080500202c0180b016028c680700e05c041ad01201c0480701201c0480a3560240383301201c0480701202c0480b0120cc058090120cc048090660241983265c6a0d380500a010c51550082c0d41a500a014021882a6010581a634a014021862a20104d = true := by decide +kernel
theorem c288 : R 288 8 0x8070046f40511a0de03c0380e37a01c0580b0160240580b0120cc0580b01202c0580b01602c051183f60040080102600c00801002004008010046ec00802234584078070086ec0280501602c058090660140280b0160240280b01202c0580b0144640522701e1d8da1b3000508421b836e03c0580b00602c0580a3620040580a2804d4071b500602c051af00202c0580101602c0513e26a01c038170106c8d880900e0240380900e024051af01201c1980900e0240383301202c0580b012024198090120cc048330644f197 = true := by decide +kernel
theorem c296 : R 296 8 0x100c784071d7010730ef809262038ee809066410ed80b016028ea1ce3946f0d980a360718e11253109fc0380700e05c041cd01201c0480700e024038083a601c0380700e01c031cf00e03c3b80f01202c0480b0160241980b01e02c0580b01602c0580b01602c0580b014898ec80e3ae028ea80a3a62bc0780b12602c051c901602c051d101602c0580b016028d780b016028e280b01470405123310c0c0380702e020e780906601c0480701201c0480a3920240380900e024058090160241980b012024198090120cc04833064c0c0780639872c05807016028e480b0160240580b0120cc0580b01202c0580b0160290880700e05c041c701201c0480701201c0480a38a0240380900e0cc0480701202c0480b0120cc058090120cc198090120cc0e82c65e01c0381701070c0480701201c04807012028e080900e0240383301201c041bf01602405809016024048330660240483302a0b197 = true := by decide +kernel
theorem c304 : R 304 8 0x101e00c0280b0147440080101602c0580a21203c0380700e01c0580b0002c40780b12602c0580b01602c0580b00202c0580b01602c0586700602c0580a3ca03c0480f012014041e4376028920dd01201c0b1e5012014031e301201c048330120243b8050120240480900a0240c80901202437809012024042ab01c78c0787700a02c0580b00a0140580b0160140580b01602c0512300a02c0580b01489c048083ae0240381701201c0480701076c0480701201c0480701203c0480f01205c0780901205c0480902e0240b8165da0240580b01202c048070120cc0480901201c0480701201c04809012020e7 = true := by decide +kernel
theorem c312 : R 312 8 0x101e01c021dd0020284280f00e014031db0020384d8030087940180a0de014028043b01640780501e00c0180501e038eb8050020140080f00603c0780e31a03c3b805014754001b413600c0280a3c600c0283e13600c028050060440187700a004028010061bc0183f002000bb = true := by decide +kernel
theorem c320 : R 320 8 0x101e1ec02805002014028010160140581b00a02c051e90160140586300a0040580b016014058044d201c038170107ac048a300e0240380900e024051e901201c0480701201c1980b00e1340580b01202c0483306601c04809064c64078b500e0240487f016028c90c701e1dc0780b0a602c0580b01602c0580b01602c0580b01602c0580b014640f280f14e01c0280500864c0580418e03c2f80500a0140280b00a02c0d805016028c880b00a02c3180501602c058043f479c0280e3c2000dc0843ce01c021df0006d842 = true := by decide +kernel
theorem c328 : R 328 8 0x4008010007e40080100e0040080100200c00801002000f81b700a000dc1f700e00c001ee36c21400801002004371f500200400801006004001ec36a0140017701e0fc1f1ed006028d91ea1607c8f88071f07bc0780b01602c0380b01602c051b101602c0580b0146e40480b0060fc048090120fc0486f012024038070120245180831a038f683f00e00c0580b01602c0580a35e02c0580b00e02c051e900e028e780f17e01c0280700a004021eb01601079 = true := by decide +kernel
theorem c336 : R 336 8 0x4072010087fc0280501602c0580a3f60140280b01602c0580b01602c051450147ec0780100e014038023fa004050c701e004018050020140280b016028fd8050020040280101600c05801016028f280700e05c041fd01201c0480701201c0480a3f60240383301201c0480701202c0480b0120cc058090120cc0480906602404833064d140180300200c0180100604c04803002014018070060040081a31a0040080500a0040280500204402801012014008010260040080700a0040280500c840fa8010060fc0087700e004030c7002004001f83ee00400803002000f91b900a0009a = true := by decide +kernel
theorem c344 : R 344 8 0x10020040080042083c008010020040080240e004011542c20040080042200400807002004018130020040080100200c00205002008a91e441e01c0180040483042801002074008010060140280102200402800402014008010de00c0280100a000a7211002004008010dc82c008010020040080100200c028003fe0040114c37201c038170148240380900a0140381840201c0280907e1bc0480500a01c0080500e01c0314b00c9a40783f00a0fc032083fc7f4051481b8819028070dc80c0580b01e02c0580b01602c0580b01602c0580a28e028e7 = true := by decide +kernel
theorem c352 : R 352 8 0x40480702c8640480900485c028050120640480507e024378090120140280900200c028090105640427f01c85c0280b00602c0280b01600c0580b01602c0580a38a02c0380101602c0515700e02c052124d203c3e80301200c0480b016028e12143244240785f00602c0180b00602c0180b01602c0580b00e01c0580a38202c0380b01484c0580b014641348090160240380301601c0180902a0240380701201c03807012020df80900e0240483300e0212980700e05c0421501201c0480701201c0480a4260240380900e0240380b00e024058090160240a8150120cc0a82d01202419809064d110580107e01c028010bc26c0080103a004018110020040220900a00401801006018b0 = true := by decide +kernel
theorem c360 : R 360 8 0x203c1f80700602c0280b01602c0180b0147440580300a01c0580a44a01c051e501e1ec028090120240180b016028e71662120240480900486c02805012064022230108840480900a0140480300a024041650108440787100a02404802398588588090120240580a3945804d21b00a0110f8084385784d80e4360140580b00602c0280b00602c0580b01602c051c90160140580b016028ae8070148f40783f00a0240480243202c051c62b485084 = true := by decide +kernel
theorem c368 : R 368 8 0x40180b014790c706f0161c40280901200c038090ee1786e80500a01c011d82e42140780501e03c078024560140180f00603c0780f01e03c071d701e0140780f01e038b880701c94c0783f00a0fc058023fc7b0ea16e1b88ac0480300a0141f9d04360fc0283f07c8a41f87700a0111380300a17c1f16d0bc8440180a3c61dc0518d0161785880f07e014058023a45a04d = true := by decide +kernel
theorem c376 : R 376 8 0x8fc1f805012009011ee3bc8f06380e47601404803016028ee23818e03c388050120240180f01c768c10dc4560240780f01e0240180446e021198090120140280900601404808302020f222b012024022050145f84d23700e0140420500a0141f9d10120fc1f2284461dc0423500a0110f83f012014048710108741f8090de1c42f83e2fa1798180700c8cc0420501201c0480701201c0483e4620240380900c884048070108bc3f80845a0243787f0120245186e2f6024048a265e024048050120091380500a0240c80900887c0480900a00401805012020bc80901207113 = true := by decide +kernel
theorem c384 : R 384 8 0x100e01c0080500091c0280500e044028090320040480100e0140080700e0140080100a01c038124d20fc0280b00624c2c08500a0040224a4920112385f00831c0380702c9140380900a0140381848601c0283f012014028070020140380700e0190880f07e0140380648871c0580418e0392180500a0140580b00a02c0580a38a0140480101602c0580b002040e72410088fc0780240c7c8f018a18c9041f23b006011021f03bc62063 = true := by decide +kernel
theorem c392 : R 392 8 0x40080106e0040080300a014008110020140080500200c0280100890c001943ca03c0380100e0140380100471c028010160108f80f002004018050020040280501602c051c50020140586300202c0180100a0040580301602c31801016029558010020041b80100201c0080100604c008010020040080300071c0080100200c3380444e0040083700200400801006004018010020040180100619c00801002028e28010060043380300200c3380100602c312ed00e01c0280300a0112580700a01c048050020140380700e01c008103720112480100a01c0480700e0140080300201c2f80429601c038070060040380649a00c008070260240380100e024038070060040380700e36c018070020693f = true := by decide +kernel
theorem c400 : R 400 8 0x10020f9051f50ee0040085e1620040080100600c028050008ac028010008440080300a01402198346004008050020140280100a0012780500201125801002178bb8010008440080100200401801006004008010020440086f0060040193300200400248452004018010f60040186f00200c1f19665e0040280100a01400803002014008010020140180100e00400805002000e780500a0140280500a014028050be014028050020041f8010146340787b00a0140080500a0040580501606c0280b0148940580501618c0280101602c0280b00894c0080106e004008030220040080500a00922801006020b0 = true := by decide +kernel
theorem c408 : R 408 8 0x4078bf00e014038050020111c80b0083cc0380700200c0224f00a01403811012004028090320040380300a0040380700e06c0080700094c00805002044008010008440080100204c02801002004018050020040023700e0140080300a00c0080100604c001a25da01c0080300a1ec0080500a01c088070108d40280100200c0280100e04c3d80700201c0323d0020040080042200c00803002004098010020740080302a004018010020040323300200c0080700200c09801006018cf303002001088010020040080300200c008010021ec008030de004008004988c4008030021ec008030de0040183e338b5c038010060043d8010060040381300e021178030020040187b00e00c038071b47ec0080b0ee00c0085f00201058 = true := by decide +kernel
theorem c416 : R 416 8 0x100a0140280500a0140180500a01c0080100a0009a80500a0140a80500a0440280500a0140d80500e0040080100a004021b900e0046280101200c0080701201c0380700e00c3887100e018c680100a0040080100a00c0080500a0012080100a00400800422004011f900879c0780500a000d42690008f9071f63ce004002501620140083f00e01c03807002004530dc4a229c038050088f10680416200400801002004028030020140080500a0040880100a004088050008ec008050020040081300200c0980500e02c028050022f997 = true := by decide +kernel
theorem c424 : R 424 8 0x40480b00617c078090121f40185f01228c048090120240417701c97c018030be02c0591501602c0580b01602c0580709a02c0380b0160292980a42203c1183e4b095c020844ba08c0125b01e02c0580101602c0525500847c0725900202c0586f0160292980501602c0580b00a000b080700e05c042564aa0240380900e0240380901494c0485500e0240383301201c0586f09a0240580b0160240481d0120241931900200400813002004028010020040e80101200c018030020140080300073c0280500a06c0280500a014028050360140380500a06c028070020040080500201108 = true := by decide +kernel
theorem c432 : R 432 8 0x80f0089bc0480f00a02c0584101602c0480b0aa02c0580b1b60140580b01600c0580901602c052684ce00c0285f00a00c0180507c31c028044da0140280500a0113526900a014028010089912e17700a0140226b00a014028050060140280500a0140080500a0113125a3709a4018010089812d08500a0140280500a0145126700a0140280500a004028050089792c1a301e08c2f85e4be00c058024ac3193282300c98c018da4c203c0180b01602c0580b01602c0580a4aa028dc = true := by decide +kernel
theorem c440 : R 440 8 0x4008050020040280100204c0180500a0013a80100204c02805016004028030060110880100a0040280100200c0e80500a0041f80100a0040081300a0040080100a0040d8070088f40727500a2a40280610a03c0280707e0140380b06602c0580b0160140c8050160140580700a02c0580b0160240580a4a603c7b877002014030850020040280100200c0280100a00400813006014028004e60040081300a0140580100a011388030089fc0727307e0fc05807016019370c701c9c43b80b0149b842 = true := by decide +kernel
theorem c448 : R 448 8 0x80f114a140080a0de03c0180b01602c0528300202c0580101604c0580b006018bb80f014a141180f01602c0528301602c0580b29a02c0580b01602c0180b01602c1980b01602c0580a4fe03c0180b00600c0780e5020040780f00203c0980300a00c0318d0149f4012710160084288b01ca040588b0149fc5380e4fa03c0580b1b602c0527b01602c0586f01602c0584d01602c6d80b09a18c0580a4f202c0580b0160c9ad8070009dc0505901c9dc0480f0ee02c058090161540580b0160cc0480300602c0180b01202c198090160291e = true := by decide +kernel
theorem c456 : R 456 8 0x101e0114580901e014058410109fc030f300a0142080f0149f14a80901431c0780a52609c0780b01602c058550160294180b01602c0580b00602c0580a4a602c0580b0160293480f008a440580901e0140580b0820240585501602c0527b00a0140580501600c058090160cc05809016024052c1000a3c0780e51a02c0586f0020040580101602c0584100e02c0780b0aa02c0580f01602c0780a4d203c0228b01603c0280b0161040580b01602c6d80500a02c0480100602c05809014844078045120240780501602c2080b01202c2a80b0160293c80500a02c0280b01602c0180b0160240583301202c0480a5da039438090060c40780b01202c2a80b01602c0480700e02c058090160740580901602913 = true := by decide +kernel
theorem c464 : R 464 8 0x21fc0080301e2494780b0042c40780912600c0428d116014008070020008480f00a0144580501602c000b101e22c0280f00a0195080b00c31c032a101e1040580f1160143b80501201c0480b00c52c0280901e1b407809014a7c0480452e024dc80f01ca040280501e0140780301e0240781701e0240780901caac078770ee0240580a5260e1422561ba0114e80f0d8a6c458db00a0114529900a36c0780b000a5c0580b014a41478030149b92a28850c9d93f = true := by decide +kernel
theorem c472 : R 472 8 0x4058030060040380901ca7c0180101600c0080f01e0040180901200c011cf014a99528005389740009a54e22c0029b00202c0009a54a22c002984b60015109b01e02c45805000a5c0780016200c002a10160083780f116014002950160004d80f0ee1dc002924b20004d = true := by decide +kernel
theorem c480 : R 480 8 0x40785f0020140080255a004050c701e0115680901e0140580b08202c0480b0aa02c0580a5520140280b00a02c0580b01602c0480b06602c0480b012029768010020740080300200401800556004018034320140216101caac0580b01602c052a901602c0580b01600c0214b01e0040180b00202c0580a5520040580b0c6004058670060140180237200c018030020040480300200c0080300200c0180100604c008010286e40180300200c0180100604c038090060040180100604c00805002004001cf00600c038030060040480300200c0080302600402801002000c6 = true := by decide +kernel
theorem c488 : R 488 8 0x203c5480500e0193f0850120293e8f64e41bc0785f00a01c0580500e02c1980b0160293d80b01600c0280b00a02c018043ca0395880500e0140380b06602c0580b0149e405805016014058030086e40780500e17c0580500e02c1980b01602c058050320140580100a02c0584d01602c0580a47a0040081d0020140080100200c002af0060140080100a000bb80e55e024038410120141f809004aac0310901e0fc0283f07cabc0580a55a0286e = true := by decide +kernel
theorem c496 : R 496 8 0x2004028010020140080102600c028050022a4008010260140280b002014018030088440080106e004008030020040180100200c012b34320140217701e004008030160040080b0160293c8010160040180b01602c0584d0060140180100489c0080106e0040080100200c008030020040080100219c01801006134008010020293c8010060040180b082004088110060018c80e56602c0580b0160293c80b01602c0180423e03c0580500217c0280101604c0580501606c0280b01602c05801016014088050160040280b0160293f80f00a01c078c501e02c5480500e00c0780e50203c0780300a03c0280f006010fd80500e01c628071523e40280700a0640380500e0040280700e0240480900e01c0488b00e02929 = true := by decide +kernel
theorem c504 : R 504 8 0x100e01c0380700e01c0a80700e01c0483301200404807014a1c031a301e01c0785f0120240109b00e0041f88b00a0140009b01e2a41f80650a0284280f07e0240380b01602c0580a50602c0580b01202c0480b016028d180f0020043e80500200c000b10020140080118a00c0080500a00c018070060140280100a00c0280437200c008c50060040080300e024018030020008f = true := by decide +kernel
theorem c512 : R 512 8 0x21040380e58e011648090120186380f00a0196380500e02c1980b01602c058050320140580501601c0280b0161340580b0120292980500e01c3680700e0216280300a01c0380300e00c0780500a01c0280701e03c0480700e01c0326900a01c0386d00cb096080500e0140c80700a01c0380100cafc0480900e01c0380857202c0325300cafc0784100e0395d80457a024048022120395d80500e0140380b06602c0580b014adc0580300a02c0280b006014051e501e0115c80901e0140580b08202c0480b0aa02c0580a56e0140280b00a02c058090160cc0480b0120294a80700e0215a80300e01c0380306200c0080700e01c0380301e0240780700e018fd = true := by decide +kernel
theorem c520 : R 520 8 0x20247b933002024008370120040480900600c038090da03c0780901201c042ce51e024058090109a40080901e0040380902e01c0480701203c0480f01e0240480901202404809010b410880500e01c3680700e0216880300a01c032cf07e0240380701205c018a900a0140380500ca340387101201c0380700cbb40280700e1b4038070120140380300e00c0780500a01c0380101e01c0380700c7ec0280700e1b4038a91f20140380503201c0380100e0240380900e01c0428b00c7ec208071520116680210a03c1f8050be014022ca51202c0180a1e60216580f08201c0780507cac4038090060208f = true := by decide +kernel
theorem c528 : R 528 8 0x100e0140380300e00c0280700e1b403807010b440180b00a0140380500e02c0380b01201c0380700c9fc0280700e1b4038a91f20140380503201c0280700e0040380901201c03807010a540380b00c94c0380700e01c042d100e01c0180700603c0780900e0240380f00e03c0780700e01c0322700e01c0386d00e0f96d80700e0216c80701201c0380900e01c0480900e01c03807010a4c0325f00c9fc0380500e01c0180500e01c2080700e0240b8030160140280700a01c058010160240380700e01c0327f00e01c0386d00e0216b80300a01c0180700e00c0780500a01c0280701e01c0780900e01c038064d2014038070da01c2f2d500a01c0281900e01c0281900e01c0080700e0240380906601c0380852201c058065561040380f0be0116980901200863 = true := by decide +kernel
theorem c536 : R 536 8 0x201c0280700e00c0280700e1b40380701205c0180b00a0140380500e02c0380b01201c0380700c9a16f80500e0245880500e0fc362d30121dc7485f07e2a47c8050ee01434807008b34048010ee0f9648710120fc518090fa0242f32f08201c0780459a17c038090060206e80700a01c0380300a01c0384100e01c0481700602c0280500e0140380b00202c0480700e01c038064fe014018030da00c018065ba0040180500e0141d80300a0240280300e00c01801006004018c5012024018005560240186d012024018090120040480901ca840480b0060240480834601c0280700e00c0280700e1b40380701205c0180b00a0140380500e02c0380b01201c0380700c9a40380500e01c0280700e1b40380900e2a47c80500e0140c80700a01c038010ee01c0480700e01934 = true := by decide +kernel
theorem c544 : R 544 8 0x201c0380700e021718065dcbb403807010b9c0380900e01c0480901201c0329d00c9940323c5de01c1f8065349894c80a16201c038065da01c042e500e0240380701201c0480900e01c03807010bac0326300c844038065c22a40380900e0240380900e024038f901201c048065aa0249980711636c548090bcba47b83f1b602404809010c0c0280700cb9c0383e5ca0140280700e0040380901201c0380700e0214c8064c201c0322700a01c0386d00e01c042e300e2a17080500e0140c80700a01c038010120240380652e01c078064d21b4078053722a4022df012024010dd0da2a40280701600842 = true := by decide +kernel
theorem c552 : R 552 8 0x203c1f8050be011792890142c40280700e01c0280700e0cc5480500a01c0280700e0040380701205c3b80701e0190880700e01c0180700601c038070820240380900e0240380701205c0180702a00c0380900e0240480700e01c032c100e01c0386d01e01c0480701201c0380300e00c0180701201c0480900e01c038064220040480701201c0380b00203c0480f01201c0486d0160240580f01202404809010844038065c603c038085ba01c0480701201c0a80b0120240380900e01c1386d01ca7c0780901cb140780f012024048085e0c0c0380700e01c0180700e0196d80700e01c048e90062a41f80900e0240387700e1c42f80700e01c0327f00e01403807006014038065b201c0380701205c0183f07e0140380500e1dc0383f0be01c0380700e0194a = true := by decide +kernel
theorem c560 : R 560 8 0x40785f00a004028010020094480700202c0211f00a0040083700a014008011f2014028010020040080100600400803000a240080500218c0225300e01c038030060040180700e0240480100e0240380300200c038090060040381300601c032f64d201c038070060040380700e00c008070260240485f00201c0480711600c2f8065ea00c018004a61040480500a0240185f00c2c4038010120140280900e01c028050020040380100852c2080101200c028010be0040080500c3cc072f301201c2080900a0fc0480256601884 = true := by decide +kernel
theorem c568 : R 568 8 0x4038010060040080300201c0980700201c042d90060043b8004ce00c018003ca0040080306200400803002014008010060040380300201400805006000e78030021b40180100601c0180300601c04803002000a580700601c018030061b40780700600c01803006070a5801002004008130020040183100200c008110020040080100cb44008030020040080300200408813012004018010060198180102200400801022004098c53f20040381900200c0981300200400801006004018130020040080659e00401801126004018010c600c0037100a00c0086d00200c018310020140280900200c0080300a0140380500200c098030060040380700600c098005820040083700a00402801002004018010060017980100a000bb = true := by decide +kernel
theorem c576 : R 576 8 0x805002004368010060c40280500a00c008050020140280100a00c008050020140180044e00c0086d0060040180100e02401801000424028010061b40180706201402809006004018025f2014028010060040080700600108803004be40180100e01c0180300200c0980701200c008030020040180039e004008010020dc028010020041b8050120140080300601c0180500201400807008844028010021b4008010060c40280500a00c008050020140280100a00c008050020140180047a00c0086d0060040180100601c048030020008f80100204c0080100200401801006004008010020040980300200c09815002004032db00200c008770f600c008a300600181 = true := by decide +kernel
theorem c584 : R 584 8 0x1082004048070be0140280100201c0280100847c0280100204c0080303a014008050020440080300201400a1b00a0116f80100a0040081300a014008010020040080500206c0080468a00c008070060040180100e00c0080700200c3680300200c0080300e00c011e500200400801004b740080700600c0080100200c008070060c40082709a00c0080700200c008030020c40380306cb5c018025fa00c0080700e00c0180100604c038090060040180100200c001cf00a0040186d00601c2680500a00c012fd00a014008030020240180100073c0180300e134008030060097d8010120040180701200c0080031a00c012fb00e00c0380300601c048030020008f = true := by decide +kernel
theorem c592 : R 592 8 0x80100201c0080302605400813002004008025f600401801026004008065da00401800608c04018004d600c002c060a0017525b000c08423010020017f8010042140380100e0240380900200c0486d00201c038085ce00c002a50009a4018030007ec0380107e22c0080300a014000c700e0040180100e0040180100e04c04807010b94018005fe22c0080300600c001fb0020040081300201c0080300204c008130020040080309a00401801026004008065c6004018010160040180100601976801002004008130060040181500200409801002004012fd00200c00813002004032e100200c0088b0fa00c0081100600181 = true := by decide +kernel
theorem c600 : R 600 8 0x80100200400801002004003090020040083f00201c008010062fc008030260042f80044e004008130020040080100600c018010020040080061600c01803002004008070de0040180102601c5a803026004038db024c64008050020040083f0020040030900200c028010be000b080f0e202404803006028c980418e03c1f80700602c0580301602c0180b01602c0580b016028c880b016188e780700200c098010060041880300e021838010120040180300200401807006004048070048f40080100200c008010020040080300200400801000bb9538010060140026a54a03c0180500094c078010021f40280100600058 = true := by decide +kernel
theorem c608 : R 608 8 0x8010020040280100200c09805000c34008050020140080500600402801002028fd80100a004008050020018780300a0140083f00a0040080500a1f4028050020040388c44e014028050b20140086500279400a15000c440030b0f41c0bb80100a0040080500a0040031100200c0e80500a0140083f002014008010de0140287d0020140081b00e2fc462c100a0140880500a0140280500a0040080500a0140280500a0040980100a044028051f201400805006014088010f8b5c0280500a0142c805002194009e50028540030f000c245706e31a00c018030a22013a30d0881cc240dd01e0fc0380301602c0380b02e00c0580500602c0480101602c0580b01600c0380b00e0291e = true := by decide +kernel
theorem c616 : R 616 8 0x40332d01cc89958710de01c0431865202c3780664e02c0580a640c6c7d80a62cc4c000211f60113480700e01c0b8086320240380900e01c04807010c7c038fb00e01c0380239e01c0783f01e02c058a300e0240580b00e03c0580b01602c0580b01602c0080b0160111332501cc8c0532107e03c0531f01614c0531d01602c0531501602c059c701602c0580b01602c0586701407ce380b0161898180700e05c0431b01201c0483300e02403809014c540480701201c058fb00e0240580b00e024048670120cc1980900e0698180f00cc618b80b00e02c0531501602c0580b0de01c0580701602c0480101602c0221100e0118904301cc4c058090fe02c0580901602c3780b0160cc0580500602c0580b0164c40380b0120291e = true := by decide +kernel
theorem c624 : R 624 8 0x101e004058050160298e8050160140580b016014008002c203c038070fe02c0580413603c0585301602c0580b01602c0580b016014058630160140080b016004021e501e1c40480f01600998806162024018306620240380265e024038090660243880907e01c04809012004048090120240480300e0113f80e65e03c0580301602c0580b00e00c0580b01601c0580b01602c0580b01602c058070148f4048086460240380900e05c04807010c9c0480701201c0480701ea540380901e03c038090120740481702e0240381a5da0240580b01202c048070120cc0480b01201c0480701201c00809012010e7 = true := by decide +kernel
theorem c632 : R 632 8 0x19a333008cac0006f01cccc023290001bc0787f01e0119380010a0040033100416400801008c902c80f01e0140080100a03c073230020140780100a0140080f01e004001b901e0fc0580464200042801002029978010020104d = true := by decide +kernel
theorem c640 : R 640 8 0x40733b01200c0580b00e00c0580b0160140380501602c0580701202c0480701601c0522701e2d40480f0160199c33600c31c0787701e02c2980b01602c0580b01602c0580b01602c0180b0140140580b016029088070060119c8000042140780701cce40380b01602c0580b0de01c0480b01602c0580b03602c048010160280080447a01c02337008164073370ee0243f80b0160240580b0de02c0583300a02c0180b0164c40380b01202c0580a478cd40780465a00037 = true := by decide +kernel
theorem c648 : R 648 8 0x80f20a019a38010142140780301602c0c80b014d0c0080100a02c0580b01600c0517720a039a480a68e029a28bf01e2fc0780b014d0c0580a68202c0580b15a02c0580b01602c0880b06619c0580a67e02c0586f01602c3735b00e014e98a5184cf0de8ba67031c0380467a02c0006f01ccf40487f01602c0480b01602c0e80b00a01c02803016024058330160240580b01489c039d33a60899d1ba0ea120588010020040280100a004008030020019d80100a000a5 = true := by decide +kernel
theorem c656 : R 656 8 0x80700e05c0434d01201c0480701201c0480a6960240380900e0cc048070163ec0380901602c03809036024198090660cc04807036069ad80901202402801012024078c316a6ac0728101cd24078bb01ea50d18090fe0e4528c2508d1c5d8fa18e0241c8a50449f9a29e71f42c40480f00a0040780f04e19405827014a0c05343016384059c631a0240780f01e0140080f01e0e42880b0460293d80a68202d1f80b1f46e40480f01e03c0780f072144058230149e40533f0163ec059ea31a03c0180b00600c0780e6920040080500e0040780f006038bb = true := by decide +kernel
theorem c664 : R 664 8 0x80901e03c0780101e03c1386501609c05841014d44058e1014c70d180918e01c0380f0720e41129039e8f98d1090121fc0383914a309451cd3ccc606e80700e0e56f8c269c72d6e31618e0240780f01e004078270ca02c1380b082028e480b3ce0298a18d01cd3c0580901e02c058090161540580b0160140380500602c0480b06602c0580b0120291e80918e01c1c839044a20e334d23c3740480f01e03c0780f00203c1386501609c058410147140534b016098dc = true := by decide +kernel
theorem c672 : R 672 8 0x3586aa09c1c8a45387847032c18cd643f83914a3094d357174ca8633550fe0e4528c253077c5d35218e0243f8071860e4d52963b62e9930dd0ca09c138403b23819209b012024048090020240782704e2940786d01c75c078e101cc88c68090a614c1c8a504ca48ea8e06403740482704e09c201d304cc7858 = true := by decide +kernel
theorem c680 : R 680 8 0x4028053da0140280500a014028010060140284d00a0140280500200c02805002014038130060040284d0160140381500cc09ac80504e2942d2a66ba1819a0c66ba414028066ae0040509a6aa014138a50b4a90f38606b4319ad87f016001a980054426c0780300a02c0580b016029a880100202c0580b002028b080317a4f9501e5216a09980b100603c0186504e100f18271c0cb86e = true := by decide +kernel
theorem c688 : R 688 8 0x40736101600c0580b00e00c0580b01602c0580b01602c0580b01601c0584d00e0290880500a0140280500a0440080500a0140280500a01408805006004011b9002014008050020040181300a024008050020040080500a0040080100a004021fb002004028010020040181300a01c00805002014008010060040281100a004021fb00201402807002014008110020040280102201c0080500a0040280100a0440280100889c00801004d7c0080100a01c00805002014008010060040281100a004021cf0020040080100200403803006004088010020040080706600c018010020040180302200c00811016004018010060097680300232c0180500e044028010060140280300a01c0080500200402801002010fd = true := by decide +kernel
theorem c696 : R 696 8 0x40737101602c0580b014dbc0580b0160cc03801016028b080f00200c0580101602c0536f0020040080700202c05803014631b380107e00400801004db0588010020040036b00200400803002001b280100a000a536b006001b18006d021400801002001b38010020040080100600400801000d840080500068c0783f07e024018026c20085836535e019b180b01603c0580b01602c0580b01602c0580b016028d1 = true := by decide +kernel
theorem c704 : R 704 8 0x101e0140080501601400805016029ba80100a02c0280100a0140580b0160140080042201c03817010ddc0480701201c04807012029ba80900e0240383301201c058fb00e0240580b00e024048330120cc1980901201c0d34501214411a8c554dc4d88481620240780f01e03c0780f07214405823014aa40536f0162ec058fa34603c0280101602c0280b0163ec0280500a02c0584d0160140080034601c2896d2deb850c3720ec2c40737301602c0580b01602c268010160140080500852c0080103a0040180100200c0037100200c01801002010b0 = true := by decide +kernel
theorem c712 : R 712 8 0x70229c038b1162089bf2041021206e8a71622c4119ae6f81fc240b06f601c588b1044d890137917431c048030b2194138270808003d85a1ba1642c839072099b01fe0f2168638090a601c1c839044ab0fe8ba6ec3740480f01e03c0780f01e03c1386501609c058410147ec058e1014dd0dc80f15e01405805008dd84d = true := by decide +kernel
theorem c720 : R 720 8 0x402801000e3402805002004f680500a0040080100200401801002009bf80100a0004422720a2c45896d2dea29c50861620040080150e0040080100200400803004df400802710581bda43162169b520f0c0e185838700e01400378708da04d8590ca90c2d366416181c10b10122f49f8bc55c820429e8160e01bd8271622c1b220610616863 = true := by decide +kernel
theorem c728 : R 728 8 0x80f01e03c0380b02e00c3880300e00c078050120040780e69203c0780f00e03c0380e44e03c3883f01201c0534613603c38807006019a208501e0fc0380301602c0585501602c0580b016029a180b01602c0380b00e028f280f0f602c0380301601c0581700602c0280900202c0534101602c0580701601c0521101ce3c0380301602c0380b02e00c0580900202c0533f01602c0380b00e028f23830020fc0180507cdb04d80500a0140038100a014008270022c40085b000e3400210116180d1 = true := by decide +kernel
theorem c736 : R 736 8 0x40787b0020140280100a02c0580300a02c0880b00a0040280b0160040280b00a0110880e72602c0580b0160240580b00602c0280100a010a580100e0fc828030020104d8010020040183100a0040180100a0040280100200c03801006004028030087940080106e004008030020040180100200c013910020040217701e004008030160040080b0160299f8010160040180100201c0080b0160043180b01489c0080106e0040080100200c008030020040080100219c01801006134008010020299f8010060040180100604c0980b0021898c80e72202c0580b01602c0533f01602c03801016028a5 = true := by decide +kernel
theorem c744 : R 744 8 0x101203c0780f00a0041c85101608c0596f01610405397014e50c680f00a0140080501602c028050020140580b1f60140580501618c028050020140280b014e540080b0ce029558090a208c222b27226f4240b101e02c5780100a02c0080b0260140580b01602c0180501602c0080501602c0080b00a0040225300e00c28822562111c708f09031c0787b01601c0180b01601c0581700602c0580900602c0584d01602c0580b00601c0580b01494c048512da5b4b7a187242305880f17e01c0080500a0104d = true := by decide +kernel
theorem c752 : R 752 8 0x20240780f01e0040180f01e0e42880b0460295b80a75602c7d80b3d46e40380702e021d480900e0240380900e024053a701201c048070660240380b1f601c0480b01601c0483306601c0d81a5da039d2805012024013a300602c0539a2b48508f80900e059d1809012009ce80500a0240c809008e840439f0120240280501200c02809010564048084fe039ce80501600c0580501602c0180b01602c0580b014e640580b016028ab80b0148491380700e05c0439b01201c0480701201c0480a7320240380900e0cc0480701202c0480b0120cc058090660cc048330660b1818030020fc028070020104d8010020040280100200c098050021c4008050020140080500600402801002010fd = true := by decide +kernel
theorem c760 : R 760 8 0x4013b100601c28822770af1d009f23c3cc033b700e1640380700e02428809044ed1d980873e0204e80923c68c0180300600c0080900e09c0383900e1b40789d00c26c0382631a00c013b10ca09c2039d04c264130dd00e00c28822576111d709709031c073af00e00c0580b00e02c0b8030160140580900202c053ab01602c0380b00e0290880875a01c1c839044ae1cd3a923c3740480f01e03c1386501609c05841014e64053a7016098b0 = true := by decide +kernel
theorem c768 : R 768 8 0x401851044b19e184414e1205880e78601c0180b01601c0581700602c0280b0120040580b09a02c0580b00601c058070148f40787b00a0240480300602c058023243cc0480277a01402809032024023c1010efc0480900a0140480300a024048a30120210880e77a014058030160140580b00602c0580b01602c0584d01602c0280b0060140580b0146440580a4fe00c033ad00e144402c2748ee85291e1e600c018030061640185900601c288070460196083f08a018518070906e4018bd27caf9d18bc1422f058 = true := by decide +kernel
theorem c776 : R 776 8 0x80700e01c038087a200c0380300e01c0180500e0140180501e01c0780900e01c0380644e01c0380700a0640280500e0140380900a0240c80700e01c0434f00e02c038063f601c073cf0120240108500e2f49f2cb178860589e8162009e280300e144113cc590f005791e1e6019e58070b201c0380701214404822790f1c043bf0102b40491e34601c018590061941384104c8585585a1e6009e286504e101de82615209863 = true := by decide +kernel
theorem c784 : R 784 8 0x40180300603c0280300e1940382700e1040596300cf84038e031a00c0180300631c6380300e1440382300cb543d84500c2fc03822346009e980300e00c288227bcb49110bd044424038067ba31c0380700e01c038090a2024113da7b202110808176024111cf00600c03851044f596621e1726586e3d300601c288227a8f390e0b732c3740180300200c0480300e09c0383900e1b40789d00c2d40382631a009e986504e1010d82616609863 = true := by decide +kernel
theorem c792 : R 792 8 0x4018030ca09c2082644c314130c700600c0780500601c3280704e01c2080b08a019f28071c05dc0080100200c0180100609c0186d006274010ef01209c0185a31a00c0180300603c018070ca01c138070da02c4e8061da01c2d18d01e0fc0380300a02c0580b01602c05803016029a880b00e0040380b00e028f280300600c0780300601c3280704e01c2080b396019f18071c06340380700e00c0280700e01c038090060240280300a02c0380701201c0380700c7ec0180302a00c0180900601c0180700600c013e101200c0380302a01c0180b00e01c0180700601c0481d0120cc048070060418c = true := by decide +kernel
theorem c800 : R 800 8 0x100600c0080900601c1380707201c3680f13a018688070b45dc018030020240180300e09c0383900e1b40789d00cfac038e031a00c018030020240180704e01c1c8070da03c4e80612201c2d18d00600c018590a600c0386500e09c032db07e114030cd00e168c680300600c2c8030a600c018070ca01c138065b20fc228067d201c701b870209ce686c4560986585a16200c0180300603c018070ca01c138070da02ce880619201c2d18c70200c2c8087a6164298530b0f141386507e09c1f3e707c8a41f0c704e168f2 = true := by decide +kernel
theorem c808 : R 808 8 0xe042c8587ba164298530b0f2c1386507e09c1f3fb07c8c41f0d704e168e78070a601c0385300e01c0380700e024288090461d9fc80845e0245d808800791ee8a700e01c288227fcfd9160d532c3c9fe8046fe0245880507e0f9fd3db0121dc7485f07e2a47c8050ee011fc8a9008fdc3b83e7921c40483f1460243e83f146021fa8b61a4d6c028047e60140280500a014028007e20140280500a014023d90024cc1f8051b60147c805008f1c7b8051f2004548f9000fb98c8030060540180301200c0380300e00c018027ca01c018070060540380301601c0380300e00c0380903a0241980900e00c0831900e0140380300e01c0380902e00c0280700a01c018050ee01c0380900e0540380700e01c0325300600c0180f00600c0386500e09c03841016114033ed00e380c6 = true := by decide +kernel
theorem c816 : R 816 8 0x40180300600c018590061fc0180300e1440382300cb941f84500d02c038ba3ca00c0180281a00c1f40b00601c0180300e1340180300601c01803006019bc8030050240223d00600c0a8030060240180700601c01803004fa40380300e00c0a80702e00c1f83f00e00c0a80700601c048150121bc04807006041a280300600c0180700e29c3f80300e08c0383900cb843884500c37c0384839e009c080700601c11838808b791b0dd0904240385300e01c2980700e01c0380700e024288090461dc3480846a0245d80880c7ea028046fe0240180507e0f9f33df00e1dc0b80307e2a402805152011ea80700a1dc1f3cd00e0241f80900e0fc268068062d86d32e70201c0480901229c0380700e01c048230122c1fe3f30108cc040d9012120f2 = true := by decide +kernel
theorem c824 : R 824 8 0xe01ac35504e291772408403ac2d0dc8421c40283f012019be80a6ad0786e80300600c038068390640180704e01c1c8065d9054228061d201c2d1b883a164588b104506a090e709031a0c83914a309754111750585841507c8ec028068247c20840e18e00c0180300600c638070a201c118065d21ec228061c601c1118d00600c0180700cdec0135500600c0382700e0e4032e647e2740340d00e380f2 = true := by decide +kernel
theorem c832 : R 832 8 0x4250020240280501201c2f80500a0040080715e004020fa2ee0140280500a0140280500a014028110020140280500a0040280500a014028050220142f8010009a4328272e2101250f904c26c028050ca09cb84224903dc130c700a0040286504e5c42082648c3d06e80917a4fd202f24883ccf40b101200c3282704e101210f10b431c0380700e01c042d100e00c0380300e0140480701200c0380700e018dc = true := by decide +kernel
theorem c840 : R 840 8 0x100600402803002014018067c20040280100a01405805002000c680f15e01c0280b00a0140234d0003740780500a0040280b00a0140080500e02c0534b00a00c0280b0160140280100a02c0280b01602c02801000aac078af00e0140580500a011a680500a0040280026a03c028050020140580500a00402807016029a5805016014058630160140280100a02c0280b0c602c05867008b04008010020040180312600c2880304600cb78025ea2bc2280220068a1180100e0140280700e01400801006004020fe26a0140286504e5c21224c1fa09863 = true := by decide +kernel
theorem c848 : R 848 8 0x2014018050ca09cb884049c414130dd002001c68010020040080300200c008010020041b8010060040181302600400800844f9c008030021dc0030f006004378030f4409a280300a00402805002014018067ca004028050020140280b00a004001b9002004138010b60043680113a0043080304c47c0280100209c0085b0021b40089d0021840182626a03c3d80100a0140080501602c018050160440580100a02c0580100a02c028043f600c0280100a00c0280100a00c033e30020140280100a01405805002000e7801006004018010020140081100e0040280500201400805002010d1 = true := by decide +kernel
theorem c856 : R 856 8 0x80100201c0080100200c118030920097e80308a01c25803044634038010020040182700616c012fb00611403861006098b080100201c0080100200c118030920097c80284e01c258030446340280484e0140280500e0140280500a0440080500a0140280500200c001cf00a00c01807062014028090060040080500a00c0280100a00c0280303201c0280100089c018050020140280300201c0280300cfb40080500a0040280b00a004001cf0060140180300e0040280100a00c0880300cfac0080500a0040280f00a004001fb0060140080500a004038e900a00c033e9002011c18050020141f805002000f2 = true := by decide +kernel
theorem c864 : R 864 8 0x80700a0040287b00a0040481300a01c044070020143d8050020040280500e01c038050020044626900a0040038d00200c0e805002014008010060040280100a0120280100a0040080500a00402805002004028010020088530300e014008050f60140080903a014038088020040287b00a0045f80500e01c0393300a0040088c4d20140080071a0040181d00a004028010220040180100a0050d805008ff400805002004f680500a0040080100a0040d80117c42197801000e340080100200401801006004008010021bc0087b00200c1b813002002123fb00200c00877000c44018010de00c3d10665e0140280500a0140280500a04400805008fe40280500a014028050221ec008030061f11380500a0140280500a0040980100a0440280500a0140d8050020021480500a011f98050020140280502200c028110021f18180100a0440080100a0440280100a014008010010a402801002009f880100a000fd = true := by decide +kernel
theorem c872 : R 872 8 0x100201c1f90500201c0080a1620142c80300a144408488650c42542e1e600401851102b897f84b0890b06380500201c1f43100e11482801046004531090060140180715a00c0180700a0040280300601a06801008e1c028010090ac0280100089c0180107e01c3f80500e02c020c70060140080500600c0280100e04c0280300d02c0080485e0140080485a1fc0280100089a1587f0160140240870a01058 = true := by decide +kernel
theorem c880 : R 880 8 0x4466660020b8006042140280088a09c1c85a601104221121b9114028031622c4b696e8850f8880dc88212c0080500a0121f09b00200a1e801002004028030020140280082a004028010020021d8010047e40243908a09a1b2530020040043b0020021880100200c098010020040080300200a098010050d0f243900e0120880036c2121b1a500a0140240e86a01058 = true := by decide +kernel
theorem c888 : R 888 6 0x80f17e01c0080500a011c50b10020140080303a0040080100a00c0080500a0021080100a0040080100200c0235d0020040082701c9fc078a700e0140280483ce24020c700a0140041c88a004138011620042d8008920021d1170c05dc008010011240080086600400803002004018010020040141a886014001143c90640282714a169824390c111863 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))) (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160)))) (appendSafe (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))) (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (cs c216)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c224) (appendSafe (cs c232) (cs c240))) (appendSafe (appendSafe (cs c248) (cs c256)) (appendSafe (cs c264) (cs c272)))) (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (appendSafe (cs c304) (cs c312)) (appendSafe (cs c320) (cs c328))))) (appendSafe (appendSafe (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))) (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (cs c384)))) (appendSafe (appendSafe (cs c392) (appendSafe (cs c400) (cs c408))) (appendSafe (appendSafe (cs c416) (cs c424)) (appendSafe (cs c432) (cs c440))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c448) (appendSafe (cs c456) (cs c464))) (appendSafe (appendSafe (cs c472) (cs c480)) (appendSafe (cs c488) (cs c496)))) (appendSafe (appendSafe (cs c504) (appendSafe (cs c512) (cs c520))) (appendSafe (appendSafe (cs c528) (cs c536)) (appendSafe (cs c544) (cs c552))))) (appendSafe (appendSafe (appendSafe (cs c560) (appendSafe (cs c568) (cs c576))) (appendSafe (appendSafe (cs c584) (cs c592)) (appendSafe (cs c600) (cs c608)))) (appendSafe (appendSafe (cs c616) (appendSafe (cs c624) (cs c632))) (appendSafe (appendSafe (cs c640) (cs c648)) (appendSafe (cs c656) (cs c664)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c672) (appendSafe (cs c680) (cs c688))) (appendSafe (appendSafe (cs c696) (cs c704)) (appendSafe (cs c712) (cs c720)))) (appendSafe (appendSafe (cs c728) (appendSafe (cs c736) (cs c744))) (appendSafe (appendSafe (cs c752) (cs c760)) (appendSafe (cs c768) (cs c776))))) (appendSafe (appendSafe (appendSafe (cs c784) (appendSafe (cs c792) (cs c800))) (appendSafe (appendSafe (cs c808) (cs c816)) (appendSafe (cs c824) (cs c832)))) (appendSafe (appendSafe (cs c840) (appendSafe (cs c848) (cs c856))) (appendSafe (appendSafe (cs c864) (cs c872)) (appendSafe (cs c880) (cs c888))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 8 0x21d4190360680cc2b0310660801782005a0801502904207c1081e04e0840f85703c04c10025164034108200460848991260601c0383300e01c040210121d40380900e0240e80702601c0380901807c0480701201c0481300e0440680701201c1480903e0800e80701a01c1480901a0343a80d0220240f8090320240c81897600c0184d00600c0101b0060180c01700e00c0380300600c0180300e0300a80700601c018030060a40380300e0a40f01300601c0182900e07c0180d01a0341280d00e06c0d44d01601c030111360040280700e0340600f0020140380701a0340600d002014068110120340382901201c0680d01a0340681301a0340680c6e201c0383300e01c0400b01201c048ef00e0240380700e0240600901201c0480701201c0480701207c1000700e0240382901201c0f80901a0240600501a3bc0680903a0640481f03e0b24780b13200c4c809016034038052d400c0284b00a000a580b11a00c0280b0026340180301a0140680101a00c0680d0180040280d00a0341780301a0340280d0020340680d0c20340280d05e0340682470e0240485501c00c078570120540780901e0240780901e0300080f0620240a80f01203c0482101e0240682901207c0685701203c0680d01203c0b80903e03c0782101e0841080903206247 = true := by decide +kernel
theorem c8 : R 8 8 0x4038060be01c038080ba0240380900e0440c80700e0244d04d01201c3a80900e0240380900e024039b70121d42b03100e024038750122682d8740b2024638b519626c048ef0123bc048090321d416809032062948090020d82b80900e0040180209601c0480701207c0180100e0240703b01201c01801012074038c701226c4c801012014048091de024008050120241c3c900e01c0380701a01c038090ea01c0480700e01c1905500e0240c80700e02409049002014018070100b40080100e04c0180100a01c0380700ce1c0380b13602c4d80100a01c0380d00e0240680101a094028070220340680b01a0340680d01a0040681300a0340880d01a0301580100a0340880d0020140681101a0140280489814c0505101a0fc0604f1341340504b016034120490220340680d01a0340680d04a0340880d01a034060430180f81c02901a0340980d02007c4880d0180540680d01a0940681001e2440600901a0bc0682f05d4a40180309a0082380300600c0304500e00c0380300600c0180300e0302180700601c0180d0060a40382903e3640180700601c1481f00601c0980305201c0680d04a0340381b03518c0380706601c0f8070de020208090ea01c0480701201c0381f00e07c0480c07e0240380900e07c048070120840381f0120840382903e0241080702207c1680d00e0a40480d01a0340480903207c76809032062948090121540703d01e15c0480e0760241980f01203c0b80902a03c0603901e0240782101207c0780904203c0b80902a0340481f01e0840687501e0340685701a0a40782104001c0782101e03c1080f0420840782104244ab5 = true := by decide +kernel
theorem c16 : R 16 8 0x40589901202c0680701a00c810750041c03580301a00c2580100868c0380700e01c0680700e0243a80700e024038070641d40380700e00c02073002014018070101bc0080100e04c018070020140380700e019b880b11a1840580c0e601c0180d01a0340680d0060340680c0da0340680d0181a40380301a0a40680d01a0340680d0060341480d01a1840680d01a0940680d05cfd4048090aa0383880f1660240780901e0840406f01e05c0481501e0303680f01203c0482101e0840481f01e05c0481501a0240f80f01a0345980903e0345980d05203c0782101e0841080903e07c0782104244a9480700e0cc038070101ac0487500e0240380903a01c0980700e0240606901201c0480701204c0381101a01c048070520240f82003a034038290120340687501a0440481f01206404819031294038070120382880906601c048070120740381100e01c0406101017c0380906e01c0481d00e0441982d01201c0480709a0241985406e01c0481300e0441982d01601c2680901602c6580b022024198090320240c818aaa0240680d0120040280d01201c0481f0020140480700e024070350020140481100e0040280900e01c1480900e0040481300a01c0880900a0140239d00c19c0505100e018328710ea01c0480a0c60343a80500e0403080d01a0302e0570020102a81009e004020440800f0198010080840801901805c008040220400580500a01226 = true := by decide +kernel
theorem c24 : R 24 8 0x101600c0188d00a02c0098d01a00c0280d0020340180d05200c0680d01821c0280d00a0341780d0060340280d0020340680c1020340682f01a0140682e7920240485501c224078310120540785701203c0480f01203c0608701e0c40481501e0240780904203c0480c10a0240a80d01207c0780d01a024078210400740780f04203c1080f0420240c81897602c0180311a014058010720340180301a0a40280d0020340180301a0340608500a0340280d05e0340380501a0341780101a0940680d01a0240a80500e0bc0680d10e0040682501a00c0880d01a0bc0280d00a0341755500e01c1980700e020418090ea01c048070120740381100e01c0480c1020240380900e024098070220240380900e0a40481f0400740380902601c0881f05a034038290120340682501a0440481f012064048190314fc0280500a18c0280500a0142580500a0440280510e0140680700a0140280500a014088050081ec0280500a0140281100a0140280500a0140282f00a12c028047ea0140281900a0140280500a0140880100e014028050081e40280500a0140c80100e01402805076014028050360240281900a214028050081fc0c07d00201c048190ea004048868c60140380700a0140380701212c0380910e014038070641ec0080500e01c0007700a0140080903a0140180300e0a42580500601c0380700cdc4028050c60140280500a014088050220103c8050001dc0280500a0bc0281100a0140080d00a0140281105e2440281100a0141780d00a0bc0282f00a0440280505e0040680d05e1840682f00a0ba68 = true := by decide +kernel
theorem c32 : R 32 8 0x2004008ad002004008010020040380300604c0081104a244008010020041280100200c018010020040080703e00c018130020441289100200401829006044068010060940082f006044084a500e01c7480700e14c0380812a01c0480701205c0383903e5ac0380703e0240380900e0240381f01205c0382903e8340680d0120ec0382901201c068b301a0240681f01a15c0682100e0a4148070520a448513002004568010020040080100201c0180302600408825122004008010020940080100600c01813002044128910020040080100e07c0180100200c0c8030220340080304a0040c8030220425280b13202405809006034039032d424ca808f00802c021610161840588d006034c680d01a0340380301a0340680c1220340380d01a034069a901a0340680701a0340680d01a0bc0680c0120340680d05ce1c048090aa0384980f01203c0480f1660240a80f0420241c80f0182440780901e0241080f02e0240a80f0420240f80d1660240780d01e05c0608d01a2cc0481f01e03c1080f0420800380f04203c0b80f0420240f81f01e0841059701601c0108f00a0140080500600c0680500a0040280300e0340608d00a0340280d05e0340682900e0340481f00a00c0880d00e094028070360340680d0120bc0280d00a0241780d01a0341780d0180140651301422c0189901202c06807006014b58021120140608300a010c6 = true := by decide +kernel
theorem c40 : R 40 8 0x40180315a00c018030062640180700619c0381d0042741409b00600c0180305201c01807006044038130060441489100600c0680d00e0a40f80d01a01c0c8030220340680d0ea0340c80302204268801002004000970020040380300604c0081115a6b4008010020040080100e3a401803026004088ad29e0040080100201c7480300604c0081115a0b40080100606401811016004018cb002064018110213f400801002004008010020184c80100200c098050020440080100200402801022004008050020440380100a0040880500a00402805008d6c0080100025c008010020044380100e00c008010020040380100a004088010020140081100201c008050020440080300a00402805008d6c038011d201c0180100600c0396b00e00c0180100e0940180100e8340380812a00c0180300201c0e80500600c018990022640080300600c0181073a0040080115a004008010020040088700201c01801002004568010020040080100201c0180100604c0080100a00408807002014008110060140080500a011ef8010022b4008010020040088700201c01801002004008250020040180300604c0081104a244008010020040381f00600c098010220944880100200c148030220340080304a004178030220425d80100025c008010020040080100e00c01813002044128910020040080100600c008010020040381f00600c098010220944880100200c148030220340080304a0041780302204231 = true := by decide +kernel
theorem c48 : R 48 8 0x100600c3780302a00c268030061c40180700601c0180302a00c148030060a40380300e00c148070060341485614a00c0a80705207c0680d00e00c038290060c40380d0520343a80d006044084bb00600c5680300600c0189900601c2580302201c1480302200c018030060a40380300e06c0181100e04c0181100600c0380d00e0a40f0a5006044038290060441489101a0340382900604403829006044068b901a21c0687501a21ad68010022b4008010020040080100e00c01813002044128910020040080104a0040080300600c09801022094488010020040080703e00c018130020441282d0020040181900604406801006094008190060440852900200c0180100200c018010ae0040180700600c5680300600c018050060440180100a00c0880700200c02803022014028bf00201c028046e200c0180315a00c0180300600c4c88700600c0381900a00c0880300e0a40280302200c0180315a00c018030062640180300e40c0280302200c0381300a00c0880300a01400805006018518010060040109d00a0140080514e0143f804b8600c018ad00600c0180313221c0180720600c0880705200c0880300600c0182900e00c0381b006044038130060440180300e0340382903c2840182500e0a40182505026c0680d00e0bc0181100e0940181101a2e40682f01a1d40682eb8600c018ad00600c0180313200c03861006044038290060440180300600c1480d00601c1780302201c1280302200c0180701a01c1481e13e00c0880705200c088291220340680705e00c0880704a00c0880d1720341780d0ea034175ad00e01ca680700e24c0380900e0240f80701205c030a303c2840380703e0240380900e07c0480701205c0382903c27c0680d01201c038290320240681f01a2cc0680d166034108070520a4038290522427e = true := by decide +kernel
theorem c56 : R 56 8 0x45f80b15a0345780c18a2640c80b0222644380b01a2fc0680d01a0306180d0220340880d01a0340680d01a0340e8b32120340880d0183040680d10e0341780d022034060a701a0a40680d10e0bc4880d0320341482501a3bc06886b5a01c038170182fc0180500a0040280300601c0a0b500a0140080500601c038081620140380500e06c0180911a21c0480700a0240c8050060440080703a014038381520140280100a01c0280703601c0301b0094a40588d0062342580501a0105f8050082c8578050960140180500a01400805008061080bc17601c430b900612c020b700a02c0680d01a0140682f00a0040280d5860140280100a034060ad00a0340280d05e0340280d00a0340280d05e03406017008fd4050b50042cc028050020140180301a0140280100a00c0680d0182ac0280d00a0341780d01a184028030220340382900a0341780d01a0140682f00a0040280d05e0340280d05e034060150092ec038070660185880702a020570ad01201c0480701201c0381500e0540480c1560240380900e07c0480701205c0381f01207c0b8cf00e07c069b10520240680d01a0240481f01207c0f01301201c0d81a9fa0285480500a0040280d01a0140280100a0340680d3620140680501a0bc0680d0960140680501a0bc028050020140280d01829c0080d04a031c38030021bc0280300204c0180300a0140180300a0140181100600c0a8050060140180300a12c0280300e00c02803006014068c700a011ad = true := by decide +kernel
theorem c64 : R 64 8 0x101602c038030162b4028050020144c8070060140084b00a0040280b29e02c038030160286b8050160140586301600c028050020140580b0960140580501618c0280703602c058ad00202c6580b0060727e80b13212c0280d00a014028021aa01425805008314008002ee00c0180315a00c0180300600c4c88700600c0381500a00c0880300e0a40280302200c0180300601c02807096014008050060440180500a0040280300c34c0280300a00ca880d00a0140080514e0143f804a2602c468070060140280100a0140280100a0340380301a0306780501a0140682f01a034028050020140680d0c20140680501a0bc02807036034060c30020341280d0060921b8030062b40180300600c4c80300e12c0181100e0a40181100600c018030520340180705e00c0880704a00c0880300601c068070520786680302201c148030220a44880d01a01c1780302201c128030220345c80d05e0343a80d05d6b4050dd00a0140080501a034028050020140680d01836c0280d00a0341780701a034de80501a0140682f00a0140080500a034060c10020341280c73a02c0687b21e01c0180500a0340680d00e00c0682900a0140682f01a0340680d01a6f40380d02e00c0681501a0140682f01a00c0280500a0140682f01a03402807036034060d901a00c028049761c4050d7018354298570160340b8701a60306880d0e2034060cf01a0340681701a0a42b0cd01a0306580d01a034d882901a0340680d01a0306480d0ae0342b80d02e0306380d1660341880d05e0ba73 = true := by decide +kernel
theorem c72 : R 72 8 0x40180221600c0a80221200c0110620a00c0382900601c0180302a00c1482820600c0182900e00c0380305201c0180d0ae0340f80703e00c0a80d01a01c1481700e00c1880701a0a40602501a00c088109fa0240485501c404070ff012054070fd0120540780901e0240780c1f603c1880902a03c0b80902a03c0482101e024060f901207c060c901207c0780d01a024078210400740481f01e0840b80f0420801180f0420240c818ad60540a0f70603d07981502e0540b8150620a07881702a05c0a8cf02e0507781f02e0a40f81504008c0f8151da3b16b80300600c010e701200c038190060440381d0060440180300600c0480300e0641b8bb00604c0381d00604c0a0eb00600c0480700e0540b0e301601c03815006044038ad0060440483301206404833012062898030060087380300600c4c88700600c0381500a00c0880300e0a40280302200c0180300601403a83002004008021d200c02805002014018061c2034018050060145d8040d601231801022004088010260040880104a004088070262e07680102200c0981d002004098121d6004098010020007480700200c0980102600400801000394018010060040080100e00c0181302a2fc0180302600403807051554018021ce00c01803006234018071c200c33807052008728030060340180705200c0880705200c08803006034068070520786f80d01a01c1480302201c148030220347080d05e0303480d05d2ec0a8141c60c07085702a05c0a81702a0c4140df02e0540b81519e05c0a85703e05c1481f02a05c108cf0400741081505a0b18c = true := by decide +kernel
theorem c80 : R 80 8 0x80302a00c0a80305200c0a80702e00c0a80702a05c6780302a00c0181500600c0481506201c0180700600c0112100e00c0380302a01c0180b00e01c0180700601c048150120cc0480303606a5d80302a00c0a81422200c188022120242b80302a01c0b80302a00c018150060c40180900601c0a81700e00c0a80300447c0380300e00c0a8070043440380700601c018070120540402f01200c098129ce00c0a80302a00c1480302a0240a85626e00c0a80702e00c0a8030060540a1350060089980900601c0181500e0540e8030044740380300e00c0a8070061c40380700601c018070120540406f01200c09812a2600c0a8022620089780225a00c0189b00601c018070060342b80302a01c0b80305201c0f80302a00c2682900c45c0111300e07c0182900e07c0182901a0340380300e00c0380d0520301580d006044084fc2544a0938282484889081e23e0788e11a23207c1410303e0a0670ab03e0a40f82903c3e87806c05000414891120b5c0380702e01c0380f00e0240b80702a0240380900e01c031170120540b80900e05c0480701a0240481700c4540480701201c0480f02e03c1080f01205c0383101205c0383100e06c0d48f0060540181500600c0a8030060240180700601c0180305200c0a80702e00c0a80702a05c6780302a00c011130120540b8070060540380301a01c0380300e00c0380902a0240f809006044084bb02a0508883021c4340a81719e0540b8150620a08181702a05c0a0cb03e05c1481f02a05c108cf04009c1081505a0b176 = true := by decide +kernel
theorem c88 : R 88 8 0x40380702e0c0b180700c5840780701201c0b80902e01c0a80700c5640480701205c0381502c57c0480702e024038530120240b8062ba0240380812a01c078b301e0840480f02e0381d80f01205c0481700e0540a807032062c080700c56c0380713601c0415900e1340480701207c0398d01a01c0481f00e0a40480703e0240f8070520340680903e01c1480900e0240f8070520304880c10e0240681f0180e40682700e0a4148909ce00c0a81500600c0480300e00c038030060089780700601c0181500e00c0183100455c0381700605403817006054038170060543880700e00c0380300e0240a8090ea024018110211e4018290044c40482100605403817006054038170060540181502a00c0180900601c01807006054018310044b40381700605403817006054038170060540580700e00c0380300e0240a80906602401811021448aa15224e1540a8170284440b815060510a181502e0540b81426835c198162165340a8170a83dc2a0370aa0541682c5da00c018310060a41480f00601c0183100e00c0180305200c1880302a0c46780700601c0183100e00c0680900e00c0380300e05c0481f00e05c0181500e05c0181500e03c1880e06a03c01811021344018150045409812629c5342b14b006054038170044240314903c51c01815006008a28030520a0a080300e07c018070044cc0180224a01c0180700443c038021a82b85680700441c0380300c4007a07006400c018110215ac04808286038a080902a0c40780901e0240789a24603c0480f02e0240a85627e03c0410d01e0242985701203c0b89a27a1589d80e20a24c0480f01c3f4078571640c40780f02e0389c80f02e03c2b80903206294 = true := by decide +kernel
theorem c96 : R 96 8 0x100605401815006008b780900601c0d8030220541680700600c0a80302a00c0180900601c0d80302201c018150060c40181500e05c0383300e05c0181102a0b40580700e06c0181100e00c0381b0120640a82d0120cc04803022042d680302a00c0a80306200c0a8090ae00c0a80702e00c0a8030060540180301200c0381b00601c018030045b40380300e00c0a8070061ec0380700601c018070120540486f01200c0881091e00c018022de00c0181500600c0a80321c5e40180500e06c0280302200c0382900600c0180305200c0180300a01c0d80500600c0180300a0140181100600c0316700e0140181101a014028030220140280302010402804ad60240480900600c02805012020b58070060240a80500a0240c80f01203c0480701e05c038082ee03c0280903243c031750105cc0280500a014048190120243a80500e06c048082e201c04805009344018022de00c148022da00c0116b00601c0d80302201c0180305200c1480d00601c0d8030220a44880700600c1480305201c0f80c2ca01c0f8030220a44880d01a01c0d80302201c01807036034178291220301f80d0060440859700e01c198062d201c0a8082ce0240380900e0240380702a01c0a8090185940480701201c0f80900e0341480703e0240f81719e01c0f80d37a01c0480d01a01c0481b01207c0481f03e0240381b03539c038062b603c0380902e01c0a80900e05c0481700e0540380701e01c0481709858c0381501201c0481700e0540b94f0160240481700e1bc048070123a40381501e1540785501203c0b80f0aa03c2a80702a0541653f00e01c0315b00e14c2b80700e0240b80300e1340480700e0240f80300e0540380700e01c041610060240380300e5ac0380700601c0380301a01c0180700e0084908900c0f41180300604252 = true := by decide +kernel
theorem c104 : R 104 8 0x200400183002004008010020040380300604c0081104a2440080104a0040080305200c088010020040080703e00c01813002044128910020040180302200c128010220340080304a004178030220427380700e00c028050020140380500a0040280700601c0411700a01c0280703601c0180500a0040280d00a0340280500e06c0180304a0040381300600d063c900600c0180300a0140080500600c0182900600c0180500a0040280300600c0311500a00c028030220340380500e0bc028030220040382500a00c0880700a01c0d8050020140181101a014068049a200c0180300a0140080500600c14803006034028050020140180300600c0180300e1840280302200c0382900a00c0880300c44c0280300a00c0880500a0040280d00a0340244d00e01c1980630200c028050020140180300e050bf80500a0040280300e00c8780900e0140481900a00c0880100e0740280707201c0416900a01c02807034374028050020140380500e06c0380608e0127e80b21e00cca80700a0340218100a010be805006010b3805008110d180a2fe00c028050020140180301a0140280100a00c0680d0185ec028030220340382900a0341780900e0340616500a0340280d05e034028050020140680501a0bc0680c0860123180700e0cc038070105f404807012064038110120740383900e01c0480c2f60240380903601c0880903a01c0d80900e0240b807012054108cf00e06c0481f00e06c0f8ed01836c0380905e0341780d04a01c1780903e0240c81f05a0240f81f1b20240c80703606b39 = true := by decide +kernel
theorem c112 : R 112 8 0x80300600c0188d00600c0319b00a00c0880300e0a40280302200c0180300a0140080500a01400805006018b68050060140181100a014008050be0141f8047be00c0180233200c0180311865c0180300e1840280302200c0382900a00c0880300600c0180300a01c308050020140181100a0140080500601892805006014018101660140280100a1840204f009340ca8030060140280100a2340380311864c02805002014031902d62689180511a014469a911a01c4688c31e0140280100a3f40288c0f226c4604d00a0144686111a00c1280100e0944688d3192ec0180300600c0180300601c30805006044018070520140181100600c0180500a0040280500a0040280300c4840280300a00c3180500a0040280b00a02c023df00e000c6807006004098030060740180700601c0180631601c018070105640280700601c0080735201c0180700601c0186100a2340604b00200c0181079200c0180300600c018031186240180300e1840180230e00c018050060440180702600c0280300a00c0311d00200c008021ca00c0280300a1803b073318f240588d00e00c028050020140180d00a0140080501a01c0180d01846c0280d00a0341780d01a00c028050020140680d0c20140680501a0bc02807036034061850020341280d00609a3c80300600c028050020140180300601c308050060440180705201401811006034028050020140180623201401805006044028050020140680501a011d9 = true := by decide +kernel
theorem c120 : R 120 8 0x40180305200c0118700600c0280302200c0381300a00c0180300600c039030060140280100a00c0313300200c008021d2034018050060148107a0ea5a9e480300600c0682900600c0381500a00c0880300e0a40280302200c0180500240c0280100a00c0880300600c018070060140381b00a00c0880100e04c0280302200c0313100a00c028030220140280100a02c0280b0095540180500a0040280500a0040280300600c018070060140381b00a00c0880100e04c0280302200c0312f00a00c028030220140280100a3f40289b008ecc0180302a00c0119900600c018030060340180500e184028030220040382900a00c0880300600c0280150a014008050060440180301600c0280702a0140181100201c568050060440180625a014018050060440280500201405805016012ec8010022b4008010020040080100e00c018130020441289100200412801002094008010060a40181100604c0081104a244008010020040381f00600c098010220941680100200c018110060940081101a00401825002064018110216b4018030060140280100a0140280100a00c0180300601c0180500e06c028030220040381300a00c0880300c4ac0280300a00c0880500a0040286100814c023df00600c0180d05200c018070c20140181100601c148050060440180300a004818050020140181100600c0580300a01c308050060440080630601401811006018948050060140181100a0140080501601405804a5200c0180a33e00c038610060440319d00604401803006008ca80300e180c686100604403827006040c398d00600c0380b00c5b8ad12700604403827006040739a901602c03861006044030970060440586101618c0505101618acb = true := by decide +kernel
theorem c128 : R 128 8 0xd48070060205d80500a00402803006230c980921e230c780500a0040280300e024031751344f40288d00a234a888d13221c0388d01212c028030222340382900a01c4288d13201c028090960144c885002264438050122147e8051181fc4d88c0b6014f81a6cba01c031a500e01c040bb01201c0481900e4c40481d00e2c403807012438d180900e0240c8070360240e8070360240380900e020b985627601c0d80910e01c0d8872a22644380701212c6388513221c038850122e40481910c1f40487510c164048183418c400801002000c68010020041d80103a00c1b8010320040080100200c1884c2c60040c80900e00c1b8010320dca880100200c0b8010de024038031d20040a8030620041d80f00200c1b80107601c0a81529d44c0380031a01c0380300204c0380303a00c0380500601c0180300e020b080500e01c0080758a0340380300e01c0190300815c00803006041b88030060540180300600c0480300e0640181100e0740181100600c018023160240180703200c0880703a00c0880300601c0380702a058af80302201c0a8030220541680d00e01c1780302201c128030220240f8090320240f8090316b40180300600c028050020140180300462c0180500a0040280300600c018062ba014018050060440189910e00c0180702a0140181100601c128050060440380300e06c0280300a00c088fd00a26c024e700600c0a80300600c0180900601c0a80302201c0a80302200c018030046240380300e06c0181100e04c0181100600c0380700e0540b13700604c0381500604c0a0ed1322340381500604403857006044048b901221c0487501221ad680302a00c01803006008c380900601c0a80302201c0a80302200c018030060240a80300e0541b84b00600c0380700e0540b13500604c0381500604c0a0eb01601c03815006044038ad006044048330120cc048330120cab5 = true := by decide +kernel
theorem c136 : R 136 8 0x200c011ad00600c0180313200c0384b0060440388700604401803006008cb80700621c0381b006044038130060440180300e654031790ac52c0181100e21c0181110e5444c88d10e01c2580302201c438030222645c89910e2643a89910d764018030046bc018030062644380300e0140181100600c0180300e014008050060440180500201401811006018a480100a00c080b700a0040206300a014023df00600c5680300600c0189900601c0e80302201c0e8030220a44880300600c0182900e00c0380302201c098030220a44880300601c06807052078a380300e04c018110520b40680d00e00c0880704a00c0880d01a0343a80d03200c08810bb200c0180233200c0180500a0040280300600c4c1ad00600c0381500a00c0880300e2b40280302200c0180300a01c2580500201401811006018a2805006014018110160140280100a12c02061009340ca80500a0040280901e00c0180501e0ec0280100a024a780700e0240714300a02402809032264031a90106940280500201404805012064048080be014028090320240181d00201c0e80901253a681951320240289900a014028022820105d8040ba014008010706340180302a00c018030060240180703200c0880703a00c0880300600c0119301200c038190060440381d0060440180300e01c0381502c4fc0181100e0540181102a0b40680700e0bc0181100e0940181101207c0481901207c04818b5a01c0380300e0140280100a00c0119100a0140080500601c0480700e020d58050060440380702a0140381b00e01c0417700a01c02807036654028050020140380500e06c0380736e01247 = true := by decide +kernel
theorem c144 : R 144 8 0x40180300600c02805002014018030060a40180313200c0280702a0140181100201c128050060440180300a01400805006018ab805006014018110160140280100a3f40289b00918c0180300a0140080500600c018050020ec0280100a00c0880300600c0315500a00c028030220140280100a01c0380500e06c028030220040381300a00c0880900a0240243700600c0180b15a00c0180702a0140181100601c568050060440180300600c0580300a01c308050060440080637a0140181100a0042580500201401811006018a98050060140181100a0140080501e01407804a520040081d002000de80100200c18803022004008010020040080306e00c0880303a0040881d05a0040080100201c0b80100604c0081103a0b40080100e00c018130020440480100607400819006044084fd00600c0a80302a00c0180301200c038190060440380302200c0180300466c0380300e06c0181102a0b40380300600c0380700e0540b8cf006044038030220541690f00e01c0d8030220184c803012064048190121d404803022042d68030060140180500600c011ba36e00c018070c201401811006018d7805006044018030060140386100a0040280302200c0315100a00c028030202f402805002014308040ce012311bb00612c0289900a0140280229e0105c0bb096010328050946e03182239e00c0180236e00c0180300e12c0280302200c0388700a00c0880300600c0180500e40c0280100a00c088030060140280100a00c0314d00a00c028030206d402805002014251b236208a47 = true := by decide +kernel
theorem c152 : R 152 8 0x4048090aa0390580f10a0240783b01206c0780901e0240780c41203c0480f0320240d80f01203c0480d01207c0682f01a0bc0780d01e0340782104203c0481f01e0840782101e0841020701d2ec0380706601c0f8071460210280917201c0480701201c0381f00e07c0480c4060240380900e0240381f0120840381f0120840382903e0241080702207c068070520340680901a0240f81f0120240c81f1d944c048090aa0390080f10a02407817012054071ff0120cc0780901e030fe80f01203c0b80902a03c1080903e03c0482101a0240f80c3920341480f0420345c80f01a03c1082101e084101c301e0840780f04144c5c8323f47e0fb8843ea0c8f98330407c4101ee3da0840f82103e0840f1eb10a078ee1d3172080f482104470c108203ccc0c0180309a00c018023ca00c031e23c201c0180700600c0180300601c061df00e00c0380300600c1480700601c0f80300e0a40f1dd00601c1481e3b601c0f80301a0bc0680d01918c051d91f875c0280900e034061d500a0140480701a07c0680501a0bc0680900e034061d301a0340680d0360340680c3820240380d05203400809010ecc028043a20140280500873c0288500a0140d8050207340280500a0140282f05c72c0280500a06c0281105e0b40080500a0140280505e0140d805022030e480d00a0bc0282f0020342b8010260140d82f0187040280104a0340f59700e01c1980700e020e380900e024038090ea01c03807012030e280900e0240380900e0240380904201c0481f04070c0380900e0a4061c101a024068090186f9fa = true := by decide +kernel
theorem c160 : R 160 8 0x20240680d0120140280d01201c0481f00a0140480700e0140781b00a024071f900e0140280900e01c1480501206c02807022024038090120240239d00c8d40521b00e0191987d1720191880845e014058110120291680d01a0311480444608c0221e4320140220f00882c0d804408800fb1e3018784021d839e014111c638e0122680700c8ac038070108a4048c500e0440480700e01c048fc42e024038b901201c0480701201c048071a6024428070122e4421f500e0247e2271708947e88514e024638090ea01c088090ea024774d10120041b22301203c628070020440021500a0140480701207c0380501e0ec0280900e024071f300c75c02808442024048090121d403809002024043b30120141d21f0120040180700884c0080100e0240380903e01c0080f06e0040480e3fe0240380639a004638091fa0240480900202404875010e1c0380b1fa02c7e80500a01c0380d00e0140481900a0340880901a0340680b01a0340680501a06c0280d0220340680d00a0340d80501a030f780d00a0341780501a034068048988740521b01a17c062191f885c0521504e02c082130160340680d01a0341780d0220340680d01a0340620d01a069048ed01a044062023f87b40680d01877c0682e3a872c0681101a0340682638a030e280d05d4a40180309a0090880300600c0320f00e00c0380300600c0180300e0310680700601c0180d0060a40382903e01c1481f1da00c0380300e06c0f82d00601c1481f0060341780d00e0323c = true := by decide +kernel
theorem c168 : R 168 8 0x101601c0524f0060040380d01a00c0080700e0340624d0060040480d01a0240f80d0120340481501a0340680d01a030df30300200433801002004098010220040024b00600401801002004008110020440080104a00c00803002004088010260040080c4920040180101a07c008110060940a801022034148010060940082501a030df51300e01c1980700e0212324501201c0481500e0240380700e0240624301201c0480701201c0f80900e0240f82048201c048070260240380d01a034068250120240f80903e078ed4630161c403809002024538010008fc068010188ec008002c202c4d80b0020040685f01a0340080101a0340680d0020341280101a0311e80d01a0340680101a0940080d01a0340623901a0040682501a00c1239d0120242a80e47e03c2b80906603c0480f01203c1080914603c0623d01e0840481f01e0240780904203c1080903e0342b80903e0340680f01a03c1080d17203c1082046e03c1080f04203c1080f04139c0380706601c038084760240380902a01c0880900e01c038090188e40480701206c0381101201c0480701207c1023700e0240d8070260240380901a0240d80d04a0240f80d0120540481f01207c0f4e700e01c0480e436024198070120640381101201c038070108b40422b00e0240c83712e01c0880907601c0480701201c2680903615441807022024198543f601c0580709a028e880b022024058090660cc04833012062aa = true := by decide +kernel
theorem c176 : R 176 8 0x8065060293b80700e024052810123bc0280b0209fc0481f2089f40680d0189ec018044ea0140226c4d097c0280100a0012724a48e0312280238c71c223c901200c1827b00e00c038050060613980701201c0481f00a0140480e4ce0240380500631c048b700a00c0480301201c0481500a0240c8090120243a809010f7c0180302a00c0180300601c0380700600c018030049c40380300e06c0181102a0b40380300600c048b300601c0d80302601c0180900601c0d8030ae054e780702a00c038090ea00c0e81c94a01c058b701600c0280700e0240680501206c0280d0220340481f01a0340680b01a0340680501a06c0280d0220340680d01896c0280100a0040680301a034063f44f20293b80d0ee0313a2730166513880b0220343b80d01a0340680d0360340880c4de0340680d0189a93225901a0340d80d04a0340680d01a0340d80d04a0312180d01a0a4061c5018714224bb00e01c1980703e01c988084da0240380900e0240380703e01c0f8090189ac0480703e0240380900e0241080703e0241080702607c0482100e07c0480d0120340481f01a0240481f03e3640481501207c0481f03d4fc048090aa0393480e4ce0241980f01203c5980903203c0480f0189940782101207c0780904203c1d80903203c0480f0420347780f01a03c1d80c49203c1080d01e0840782104070c0783b01e0840780f04203c10820aaa3bc192624c097c1025d10e0cc109310409692c82103c95c1081f04207c10255040934102411de084102530420812882038662197 = true := by decide +kernel
theorem c184 : R 184 8 0x10120242a80e530a5c0729501203c0480f01203c0b80902a03c0629301e0240780901e0241080f02e0240a82119e0340f80903e0340680f01a03c1082048203c0780f0420240f81f01e05c07821040a340781701e082aa80700e0cc03807010a440488700e0240c8070220240e80700e01c0480c51e0240380903601c0880900e0240380900e0a40481b04220c0381101207c1028d00e0340382901a0bc0681101a0740680903e07c0381101207c04818b2e02c5a8070120040487e5160340080d00a001431350162dc058030020341f80d01a00c0080d01a0340680d018a240180101a0340680d0060040680d0020341780d0060940680d018a11a28090121540728b01e2cc0483301e0240780901e0840486f01e0314480f0420240f80f0120840780901e0840481f01a2cc0481f01e0340780d01e0840687501e0840782101e03c1080f04203c1080f0420810352900e01c1980700e0214380917201c0481900e0440480700e01c0480c50a0240380903601c0880900e0240380900e0a40481b04220c0381101207c1020700e0340382901a0bc068110120340481f03e0240f8090314fc038070120393b80900e0240a8070220240380700e0213e80906201c0481500e0440480701201c048330a898c0380903601c0980900e0240580903602c3380906602c048150120cc048330652ec0480d01a00c0280d01201c0481f00a01404807012039308050020140080901201c028090360040382901201c018090120218c = true := by decide +kernel
theorem c192 : R 192 8 0x80700e0cc032b500e064042b25620240380900e0240380703201c0c809018abc0480701201c0f80900e0240f82055201c0c80907601c0f80903e0840680d0120340481f01a07c0480903e078ee80901207a8980700e0cc03807010ab40480709a0240a8070220240380700e024062ab01201c0980903601c0880900e0240380903e0815480701206c0381301201c0480d04a0240c80d04a0240f80d0120540481f01204c0481f03d5540180300a00c0080303a00c0080300a00c018010060040280301e00c0080300200c0180100600c0080900600c0281b00200c0e80301200c018130020040c3df00600c0080700200c02805006064018010060740280301e00c008050060095380100600c048050060140d801004a940080501200c00801030e1c0080100219c008010020042b800546004008010020040080300201400801000a6c0080500204400801000a64008050020040082500600123805002001483df002001508010020014f81328e0014e8010020043380104a0040082500200c1480100604c008010020040080300200c008250020041280c52e004018010189140080105e0940180c8f20040081d0020040080104a00c00803002044008010020042b801002074018010060040e80100200400813010a54008030020040085703a73c018010060540480103604c0180910d1e4008010ce00400801000a6c0085700200c008030260040880100200400803002004008010020940629300200c098010220041280104a00c1480101890c0080105e09401813018a3a3c = true := by decide +kernel
theorem c200 : R 200 8 0x4048090aa0396e80e5b60240c80f01203c1080901e0840481501e0316980f0760240c80f01203c0b80902a0342280903e03c0680f01a03c1080d04603c108204ae03c1080f07603c1080f04203c108203d603c0b80f0415ac058085b0b596a80501a0340180901a0316980d00a014068070060340685701a0240f80f01a0340782101a0345c80d01a03c0680f01a0340680c4aa0340280d01a034061e900e0323c809012154072d101cb3c0481901e0240780901e0840481501e0316680f0760240c80f01203c0482101e05c0481501a1140481f01e0340780d01e0840682301e0841025301e0840781706e03c1080f042080f380f02e03c108205896b4048090aa0396580f10a0240a80f0460240a80f01203c0480f018b2407831012054078170120540780901e0241080d10a0240f80e58e0345c80f01a03c0680f02e05c078210409440782101e05c07821040b140782101e08410206b5a0040081302613c00801002004122c100600401815002004008010220040881305a004002b90060040180100204400813002004032b500200c008010220040e85739e00c0a80102200c0980102200c00803026004018063c96040080100219c008010020042b8050020416180100200c098010020040080058201400801006014028010020015b805002004002b255a014008030060040080304a000f14370020015f8010020015e81339e0015d801006094008250020043380104a0040082504a0040182900200c008010020040080300200c008010020315880100600406801006094148030187825280100219c00801000ae4008110020015b80300200c008010020040880102200c0080304a0040081100209400801018abc008030020315580102200c128290060a40080304a0041280301877a5d = true := by decide +kernel
theorem c208 : R 208 8 0x40780e5d203c2a80903203c0480f01215407855012054072fb01cbe40481901e1340480f01203c2a80902a02c4e80906603c0580f01603c2a80b04603c2a8544c603c2a80f07603c2a80f0aa03c2a8543f603c0b80f0a95ac0780d01a03c0280f01e00c0680f01203c1080500a03c0380301a0240780d00a03c1d80901207c0780901e0240380f02e0240481f01e0393080f00a03c0780f01c7e40380e89a0218180a5d0c042985700a0240c2ff01e15c0580e5b0bf4078210061c4512fb01a0317b8045de034118025ce014022dd00e00c222b3018ac16b299018a5c1128a4d097c228045a20890023e3ee019654fd0120217c80e5ee03c0480f01203c2a80902a03c4d2e501e0ec048190ae8440780901e0216d80f01203c1d89a5ea1597980f0e20396a80e52a1c4078b301e0ec0783b01cbc40481503203c078850ac7d40780f1094fc07803098bbc0780501200c0780f00cb8c0280501e0240782101e0240385301203c072ed01e1f40780e4ce03c0780f16603c0782100a03c0780f01c7fc0780f01e03c1080f01e2140480e94a024048090aa0396c80901e15c0280903203c0480901e0840180902a0240780900a03c0480f0120097080500a0240380308a01c048230120212e80900a024048090107c4038088c60240589b01626c0280d0060340685700a0240c80f01a03c0680d01e0840180d17202c0680501a1140280d2c60340680d01a01c068390060353a80d01a0340680d01896c0680501a0340680c3de01c064fc5d60297480c5ce2697280b088b8c0580c5c20341383f4e60342280d3960340680d018b4c062df01a09c06845018abc0680d01a0340629301a09c062884c89640684501a0bc062cd01a09c061fc4787b40681f018b22aa = true := by decide +kernel
theorem c216 : R 216 8 0x80100219c0031f00204400801002004018010060040081100204400801006004018250020040880104a0341231a62e0040880306e04c00801018c140080306e0041280300200c12801006031064d100e01c1980700e0218e80903a01c2680902a01c0880900e01c03809018c6c0481d00e04c0481b00e0440480701201c0481f04094c038130120641091300e04c0480703e0241480d04a0240c80d04a0240f80d0120540481f03e3b40481301207c0f61b02604c928130260718c81509a054098130260741231702a04c0a81303a04c0f253026054098d90520940a8d904a0540f8ec6320240480f0120240785700a0240c80f012024078210060240a80901201401809004c340280501201c0187b00e024578090124c4048050120240480914601c043f50160240490f00a0240180101200c06803002011838074160340080c4da014002050020111e8090120240180101200c048086160140280903200c0080903a03c0480501e0ec0380862a0040480f0120118980862200c00809012014018050360240430f0060140480917200c048010312940580c618c2c028030020340180d01a034028030020341280d0060340680501a0bc0680c60a0040680701a07c0680d4e2034068030020340680d0189ac0680300a06c0080d04a0340680c40601c0181301a0041753f00e01c1980661201c0c80860e0240380900e0240380703201c0c809018c140480701201c0f80900e0341780703e0240f8204a601c0c80902e0dc0480d0120340481f01a0240481f03e0240481f03a0b27e = true := by decide +kernel
theorem c224 : R 224 8 0x8010020040080100215c02801020cc4008010060940280102200400801002014008050020140080500a0018680100a0040080100a1dc008010bce740080100219c008010020042b8050020419780100200c12805002044008010020040080100a00c008050020140080500a0017380100a0040080056e0040129b0089d40080043118c0080065a0040080100200c0080302a004088010020040880102215ce880300200c2b80100200400811000ca9852e500200c008010220042b85665200c008030ae0040127111a0bc0081102200c4d2169fa00c0032700600c0280100200c0080300a00c0080304a00c00805004b8c0180100600401803006004018004e600c018064e20040182500484c0180304a0040032481600400801002094008010020040082500a004088010060940280102200400805002004008050020140080500a0040580100a0040080100a02c0580b014f24008010ce004008010020042b801006004018130020440080100209400811006004008010020041280c5be004018130020440080104a00c0080304a0040880c4de0040081102200c0980c6452ec0080102604c9280100204c0080064200c0080302a004008110020440982d0020040080063e00c0080300200408801026004088010ea00c0a80102200c0980102200400806612004018010060040181300200c03210aaa004008010ce0040087500a0040880100201c0080100604c00801002001908050020040080300a014008050020018e31900a0040030700200400803048839ef = true := by decide +kernel
theorem c232 : R 232 8 0x801000cec0080100204c00811002074002bd00600401801002004008110020442b9d1002074008750acca4018010060040081100204c0081d002049892f500200c0088c672004088030ae05400811004a9c0085700615c0a9cf00232c0189a44d8140981266e04c0981c57a0549881502604c0981d0e8cd40a81302a04c0e812620bcc09815024ccc2b81539ea1c0a874448c0c008010020019380106e0040c80100200c1b801032004008010760040e80309a004038030060dc008190022740081d006004038030060dc008230060c40083700e05c008370060dc0083b0060dc018369fa00c003270060140080300200c0280500600c00805004bbc0180300200c0180305200c018070520013d80300e00c0121f006001978010020040080100a004028010020041280100a0140080500200400805000bb400805002004658050020440480100200c0e8050020440080100204c01801006074028b70020047e47900a0140c80500a014028050320140281900a0440080700a0140280464a014028050360140880100a0140280500a06c0281b00a0440488500a0140281b00a064028110120140081d03a0243a8050020740481ea520040080100201400805002014008050020040080100a004088050020440180100200c09805002044028005d600402801002004022790020010e39d002004008670020440580100619c0081100200400801000cb400811004c9c008030ce00408801002004088010ce0297480100604c0086300219c008670060040186700218c0527700219c0186701486a7e = true := by decide +kernel
theorem c240 : R 240 8 0x801002001a4801000d1400801004d040280102200400801002004028030020140080500a0040880100a0140030100201400801000af40080253e0114084500a0140023286cd19a280500202401803000bf95d29c502004003422960240480500200c00809004cbc0280500200c0080903a01c0180500e0240785700600403807088b0c00803000a8c11809012024048ef0020240e8090120240181d0120245c44d00200400867002004008006820140081101200400801002004008050060040280100a01400805002044028005fa00402801002004128010060940227f0020140280067d0dc0080100219c008010020140080500200400801196014008110120040080303a014008110020040080100a00c0080500a0017d80100a004008010ce004018670089f40080045918c008010020019680300200c0080103a0040083700200c18801006054008110020040081100204c042f900200c008010220019d81c66e00c0080303a004018150120640081102200c0422a94a0040080065a004008090020040181d0020040080100200c0180500201402801022014002f700a004002bd00200c1280300a014022286b60040081300204c0081100204c0080100200c008030020040880102200400801000cac018010060040081100204c0333d002044018130020440080100cc540080300204c0180100604c0080300e34a73 = true := by decide +kernel
theorem c248 : R 248 8 0x80500a0140281100a0140281b03620c0281100a014748010020140280500a0140d81b1060140880500a00c1880100a01400813026004028010260040d8010260140880100a00c028090012940380522a01c0080906e00c0180500e0040483700200c0080500e0bc0080906e004038086960040180700e01c0180100626400899008d6c0280469a0140280500a014028050360441680502201c0180500a0140280505e0bc678010060140280500a0140d82f1da0140880703e00c028050020941280104a00c0880104a0141780d0092ec0280500a0140280500a0640d88300a06c0280515a0240380500a014028050320bcce8050360140280904201c028050020941280100a0bc0082500e04c0082500a0ec0080501a0140080894a014028e900a0140280500a0640d88300a06c0280501201c0280505e014028050320bcce8050360140280100e0140280104a09400805002094038290020940283b0020141780d00a0240f80897601c0391500e01c2c80701205c188df00e1340434b00e0240380700e07c0480701205c1094500e0a40480701201c0f80d01a0240b81701205c0382901201c0685701a0840685701a0240681e9760240480900a004018010120099880500a00c0080903a01c0180500e03c0080901e0840080700e43c0380300600404995012024778090060240a801012074048090122e40480303a024008189760040280100a00400801000d2402801020d1c0080100619c02801022004008010020140180100a0140030300201400801000afc00802542011418010008d1ef = true := by decide +kernel
theorem c256 : R 256 8 0x4008010021b40080103a004008026a60140080100200409801002004028010020040081d002024008050020040180303200c0080702600c0080100a01c028127ea004008010da00400801002214008010020640480700200c008010020040e80101200400801002074008030020040e8010120140180100a01c0239d002014028010020040e8010120040080103a0040080500221c0080103a0040480100a00c01803002014008030020040280700ccbc00801002004008010020740984f00204c04807006001a88010020040080103a094bd80102602410807006004008010060a41480305201c0980105e094018290020dc068010060040180894a01402805008d340280500a06cef88300a0440380300a0140280500a0140281b1d225c0281100e4540180500a014028050363a44180502201c8a80300a0140081502a0040a8030220046580503202c024fd00a0140280500a014028050360140281100a019a780500a0140280500a06c0280500a0140d80500a0140d80500e0040080100a0040235b00a0140234d00a0140280510e0140280502a01c0180500a0140280500a06c0280700a0140281b00a014028050360140380500200400805002011ce80500a0147480500a0140280500a014028110120040280500a0640280500a0144380500a0640280500a02400801002014008030020140080500e019d9 = true := by decide +kernel
theorem c264 : R 264 8 0x80b008dcc0380713603c0580501a0342080701a07c0380d01e0349680d01a0348e80d01a0141780d01a0140680d01207c0680901a0340636f01a0340682101a0340780c86e02c023710060240580501a0342080d0120341080d00a0140680c6de0040480701a0346980d01a0340080d04a00c0680d01a00c0e80c6b6014028050c60140280500a08c0280510a011b680500a0140280500a0140280100a0140236500a0140880500a01402805008d8c0280500a0140282f002014018046b5084028046d60140280504606c0236902251c0236700a0140286300a0bc028050220140282f00a0041280500a0140282f00a0140280100a0140280500a0bc0636100a0340280c6b20123c80500a0640280500a0141780500a0440080500a0140280510a0141d80500a0140c80100a0140280500a0140281b010d7c028051a20440280510a0649d80100a024028190020740447900a0143180500a0140236500a0440281100a2140280100a0140280505e0bd6380500a0040280500a014088050220140282f018d740280505e0bc0282f00a0bc0082500a0341480505e031ab8049a20240485501cd89b080f0620240a80e6be0240780901e0240780c6ba03c1892d4960240a80f01203c0480f012084068850520341480903e0340680f01a03c1081719e03c1080f02e03c1080f042081aa80f01e03c1055500e01c1980700e021ad35901201c048070120740380700e024063570120840380900e0240380900e0240380903e081aa80701201c0d80d0ea0a40680d01a0341780901207226 = true := by decide +kernel
theorem c272 : R 272 8 0x40538301202c5b80101a0240682101a00c0080d018e04048070060340680d03e0040480300600c0980d00a00c0680901a07c0480c68a014008010ce01402801000dfc008050220040088500a014058010020040080100204c008010060040080100200c008010260040037b00600400803006011ef80100a0040080100a014008015120040080306e014028050020044d80100a0040085700a014008006fa0142c80100a0040c80300200c0e805012011d980b008dec0380713603c0580501a0342080700e0340780d25a0340680c6f201c0281901a0340282f00a0340280d01a0240f80f01a0840680d01a0340685701e03c0680f019134008010ce00400801022004098010ae0040180b006004008010020440081304a36400801006034018290020040880102200400825018de4008030020041280104a04416803032034428010360440682900200c148010320340082eb5a00c0180309a00c018030065540186900600c0380300e04c0080302200c0180700600c0180100604c03803000ddc0180100600401803000dc40580c6ee08c058b700e0340680d0820340680d30e0340480701a034db80d01a0340680d01a0341780d01a0340680d0420340680d01203406809018ecc0280100219c02805002001ba80100215c0286900200400801002004008010060040280105e004008130020040182500a004008006e600402807000dc40080300201210 = true := by decide +kernel
theorem c280 : R 280 8 0x20140284101e031ce387002009d980901a03401803006008bb80b018ec40180104e02c068030020340682101a0340680c73600c0080d01a0340638d01a0340680301a0540080d04a0040180d01a031ab80d01a0340182501a00c09421000ebc0380301e029d68010020340639700e00c0780901a0343a8010020340380103a00c0682901a0342080300e0340780d0420340780d01a03c0383101a01c0a80700d0dc0580d0ee011d58090160340680501a0342080d0120341080d00a0341780501a0bc0680d01a0040680901a0840380d03e034068d300a0140680501a0040180d0120340f80d01a0940480d0120326880b008ea1d380b16e01c0780b00a0340684101a0340680900e03c0692d01a034068d300a0340282f01a0346980501a0240283b01a0342080d01a0340680f01a0840780d042034068570120340780d01e0341080d01207ab58b7014e9406868744e845b80b018e7cca80a73a08c0583901a0bc068407361040680d01a031cc80d01a034103970720341180c716349c280d05e0341780c72a0341780d0820340682901a2cc068206dcd540680c7260341080c7220341080c7018140580c71e00c1180b01a0340638d01a034068b301a0340680d018e2c0080d01a0340680d0020341280d01a0040681301a0340f80d01a03401825018ecc4580a7120344580d116164058a71a6029c380b01a0340680d1a60340680d01a0343a80d01a034068d31a4e140680d01a0940680d01a0345c88501a034128d31b20341482f01a0340682901a07a68 = true := by decide +kernel
theorem c288 : R 288 8 0x402803004f0402805006009e180500a01c0180100600c0480300e0540080300600c0080302601c0480300200c0080302600402801002001b8803004f040180300600c0480700e0540181300e00c0180300600c0380700e0a41b8030060241080700e0540181300e00c0680300e054018250523640380304a0241780304a00c1282491e014028ad00a0140280500a0140281b0220b40281100e00c0280500a0141780500a0140d82f106014088010060140280500a0140d82f1060140880703e00c028050020941280104a00c0880104a0140c80d0094a40280f0161b401801012031df80f008edc01803002024dc80500a02c053a500600404807016029c480500a02c018050360040586700200c058090160cc0480b01200c0e80b00604a3c80b16e2dc0080901a031d8838744e3c018006b600400161008ef40586d00a011dd88b1a60140280a7720146980101604c0680076e031da80300203406803000eb9d53a874200c00801006031b8359004e0c01812792009da80101e1040680e74e1642c80516e0140180301202401807012034018063f600c02803006004028030061040180100604c018070620040280516e00c0080300200c018d300a0140180300a06c008030ae00c018010060740189900600c0e80300604a1b = true := by decide +kernel
theorem c296 : R 296 8 0x10160342f8fd00a01c0180101a0340280701a07c0180101a0940680d01a031f380501a0ec0280d0320040680d01a034068d30060040682501a00c0280d0060140d80d018f9401805006002528a9014f8c5491d0160341d8a87c22a40580c7bcf740580d01a0341d80d03e4742080d01a034063db01a6dc0680d1a6349c280d01a031ec80d36e0341480d0760348e80d076031eb80d0520bc0680d01a032898010020dc02801000f540080100607402801002004098050020042080100607402801002014023d300201402801022004008570020040180100200c0e8050020440080079601402801002004028010360040252900a0040086700a014008010ae004028110020042b8050d200400801002004008007aa0040180100a004178010020040182500a004003d1002011e780100200c0080100a0041780100923c053d300e011e880901601c0380501a0342080d0120341080d01a031e68070120340680d0ae034063c901a0340280d01a0340680d0120340f80d01a024063df016011e78010060040480b00a0340684100200c0080901a0840680500a034063cd0060040480701a031e380500a004068250060140c80101a0940080d01a0040681301a0240681f01200c1280d01200c0e80d0020baaa80100219c00801000f2c0080100200c0080300200400801002004008250060040182900200400825002004063c900200c0080c78e0040182505200c06a3b0020440880300113401803004f040180100604c0180678a0040280300600c00803002014028090060040180100600c0080703600c0080302600c0080700a04c008010022b1e4 = true := by decide +kernel
theorem c304 : R 304 8 0x4008010ce004008010ae0040081d00204c018010060040080100200401801006094148010020940081d00204c063f700200c0080c71a004018290020bc0181501a1040082f04a00c0048f016031fc89b01201c1180b01a034063f701201c0681f01a0340698101a034063c901a0340680d01a031c580d01a0342b80d0120340480d01a0341080d01a0340640b016031fa8010022341180b01a034068410020040680d3be0340680d0060341480101a0340680d0020341280101a04c0680d01a8ec0380d03e03406801026004068030260340081901a0340680d10e0340680d00e0a2aa80100200433801002044008130ce7e4018010060a4008010020046280100204400813004fcc008030020040086700204400811014f8c00803002029c48010061340081100606c05915002044088030013f40081100204c099f90020440081100204c629470020440381900204c01813002044008010260040980100204c0e801004fc40080300204c008010020040180100605400801002019f080100600445801006004178030015ac018007e600c02803004fc40080100e0140180308200c0080304a01c0180500a2a4018010b200c038d300201c008050b200c0281b002009f780100a00c003df0060140180100601c0080500200c0181500e00c0080304a00c008007ba00c0038700e004018072aa00400841002004008026ea00c0635b002004338007da0040080100200401801006004008010020040080104a00c00803052004068247d4fa40080305200400811002031f38010060040180d0820040881100600226 = true := by decide +kernel
theorem c312 : R 312 8 0x40380700e0140380700601c0381f00a01c0c80701109c0380900e01c0485700601c0a80500e01c2080701201c0380904200c0680500a01c0280701a01c0680900e01c0380689a01c0342500e0640342284201c0480701207c0380902e01c2680703201c0f81f0820240380900e0240b82128a01c1480c7b60341780907601c0f80907601c0f80c7320340480d03e0341180d0420240b80903e0240b80903d6040482101107c5b80901e0240780901d0740483301e0220d80d36e0341280f0ce0241080f0ce0241080903e0842080c72e0340780d042034c380d25a03c0680f0aa03c1080f01e03c2a80f04203c078209fa01c0341900e0640341682a01c0480701207c0380900e1340381900e07c0f84101201c0480701201c0f80904201c0691d01a0bc0483b00e07c0481706e031ca80d0120340f80d01a0240b80901205c0481ea2602c0241282201a0780701e02c0280d01a1040380701201c0680f01a4b40680d0190340680505e034063d901a0141780501a0140680d018e4c0680d01a08c0780d0420340682901a0340480d01a08c0780d04203c0680f0196040380681601c0c80681101c0380900e0240380902e01c2680703201c0f81f0820240380900e0240381f01205c1094500e0a40640501a0bc0483b00e07c0483b00e07c0640301a0341180d0420240b80903e0240b80903d5ac0380680201c033fe7fa01c0481706237c0384d01201c0480700e01c0f80900e0240b82128a01c1480900e0240381f01a0340481702e0240b80701205c0382901a15c06821018e440680901a07c0481701207a9480100200433801002004008c5000fec0080100600400801002004018010020040080102600c00801000fe1c780300a009fa8050020b9ad = true := by decide +kernel
theorem c320 : R 320 8 0x40381900d13c2086c89912c8e44900e064044470761a4038330120ec0341701207c1b80700d112208070110d40380904201c0481f00e07c0480701201c048068460220f806750e81bd808825021bb3726c202404809010ffac04430091040380701e0e40289b136104048071350fa1080f16e6047e89b1524740280900a0ec4d89a87a0145480482a2dc4d40f0a603c4d35f16e01c0443b01e2dc2b8fd00e0a40785901cff25d80700e01c0381f00a01c0c8070110e40380900e01c0482300601c0a80700a01c0380700e00c0280700e1040380701205c0180b00a0140380500e02c0380b01201c0380700d1340480286e0140480886a01c0180901203c2a80700a0240484101201c044330120240785500e2a40280900a0ec0480900a0ec03808862014043a716e0340485301e024048086960240480901205c0480903e0240453f00e01c0342500a01c0c80700d05c4d80701201c0380902e00c0384d00e0140381900e0240380900e00c0382900a01c0384100e01c04817004f7c0280500e0140339f00e08c0480700e01c034bb0120040283b01203c0280700a064008090121040480901d0740380900e022173dd0020040480101201c0442c73a0241180f16e0340480901202404809012021fa80700d0ac0381f00d0a44d80701201c0480701209c0384d01a01c0480701201c0f80903e084a280c7ee0342080904201c0f80904201c0f80c7360340480d03e0341380c6ba0240f80903e0240f80903d3f4048050120240380900e0140480908201c0480901203c2a80701a0140480507601c0484100a0240280901a0240680f01201c048070120240b80700e0a40480901202210 = true := by decide +kernel
theorem c328 : R 328 8 0x100e01c028070320140381913601c0480700e0240b80300e0540380500e00c0380300a01c0384100e01c0481700617c0280500e0140387700e1ec0480700e01c0340b00a01c0386d00e0140c80700a064038fc8d20140380503201c018050360040381300e0040380700e07c038090060240a80100e01c03807006004038130120222f80100e024033ab0060040381301a00c038010354fc2080700203c0280501119c078091fa01232805002004048028c6024018010087ec0546100e0122f80901601c0380501a0342080d0120341080d01a01c0f80501a0bc0680c72601c0680d04601c0381501a031f380500a0340280d01a0340180d01a0240681f0120340480c94a01c0380500e01c0180500e01c2080700e0240b80300a01c0c80700d1740480701201c0480700e0240b80300e0a45480500a01c0280716e01c3880900e01c038068160140381f00e01c2080d00e0240380900e01c0445b00601c2680700e0140380300e00c0280703201c0384101201c0480701201c0380902e00c038230160140280700a01c058070160240380700e01a7380719201c3642b0da02c0380900e024034250111622b45500e08c0381900d112218070110dc0380900e0240b807372029f180b0c60241d8071f20241d806832029d280b01202a0580b04602c2a80902e0248a80902e0220058100e01c0342b00e26a2980700e0222880701201c0380902e01c0380703e0240480700601c1480700e01a1480700e0241c8027f0f4404807012019d1807044d8c0380700e01a26 = true := by decide +kernel
theorem c336 : R 336 8 0x100201c0347900600c0380906600c018068e60040080f00e00c0380300e0040080900e0040e80300e0540180708201c018070060240480700e01c0a803006074038030060722680302600c018130060540180300e0cc0180700604c0a84f00600c018030110740180702a00c0980700600c0180700600c0981500604c0a80f00601c1880306e01c0180702a0240b80701201c0a80702a0523b5290020040081100204c0986d0020040180100604c0a477002044008010260040880102604a3a8013020040147300200c0981509e004088010360040880100201a0d80100604c00811002314008110060640081275a004018cb00206401813000d430280100219c008050020023880100200c0e8050020040081300a0040084100200c0e80500200402801022004008750020040180100200c0e805002044028048c200402801000fb4028050020040080500206c00804a7e014008010ce004008750020140880500a0040091d00a01400801002004008008e200400803002004008010060023746d00200c0080100117c008050020b9ef80b0091bc008010060040480b00a03406841002004018010120341080d00a0140480d018e4c0080701a07c0080900e034063eb00a00c0282f0020341280300a0640080d04a0340080d01a0040681301a0240681f01200c1280d0020bc0480304a0340082ec8e00400867002004008110011b4008010060040181d00218c008010020440082504a104008010060040181d0524240082f002044008110020740080c7260040181d00206c00825048fa4008110060bc0082501a0041280304a0040c8251da00c1280105d8c40380700a01c0386d0060040381300e0223580300e01c0280700600c008070060140381900a01c0c8090160040380701205c0180702a02c0280500e00c0281b00201c0980b006004038130160240380700e00c0980700206ac0 = true := by decide +kernel
theorem c344 : R 344 8 0x80100e01c2080700e0241980300201a4280100203c0280700601c008010120140081900e00c0348300e00c0480900200c0380300a04401803024e7400801026004008010220040980100200a4280100604c008110020040081100204c0986d0020040180100604c0a477002044008110020440080100d0bc008030260040880104a004088030320040980d00200c1280103200c0980110d70c0081100204c0986d0020440081100204c629470020440381900204c018130260040081300204c0080100200a4180100604c0081300200400801006004018150020040080685a004018007660040180105e00c0053f0020040081300201c008030260523b80100200409801026004008028fa004018130020440081300204c0080100d0ac00803026004088010ce004338027820040980b00200c338010c600c0980069939c0081300204c0986d00204c0081300204c2b48100204c0347f00204c0181302a00409801026004098010020040147b00200c098010260040080100200c008030260540080100d0a400803000ec400803000d9401800aaa00c0047d00600c0147b0020040180704e0040180100604c0180706200c018090060040180100600c0480700601c0a80100604c018010060040380700600c0980100206a1b80700a01c0180100e00c0280700e1040080300201c048170060140280701109c0180100e00c0680500a01c01805036004038130020340080d01201c0380700604c038010351340181d00604c018152668f4018130120dc0181500e0540a80702a00c098150da00c0a80300600c0347900601c0a80302a01c018130291d40180301107c0180700601c013af00601c0182500e00c0380300e02294 = true := by decide +kernel
theorem c352 : R 352 8 0x100a00c0186d00a0140180292e01402807006004018030052540180300600c0080700601c148030060040181300e0240180100600400803000e1c018008fa00c0080300e0c4018030051ec0180300e2f4008030060240180300200c0180900e00c0381500600c0080700e00c00801034d6c018029261043680300600a4880301201c0e8070520740180300600c0380700e00a468068f200c018030110d40180702a00c0380276a00c0380300e00c1280901201c0181c89a00c0048f00a00c0148d00200401807062004028030061b4018070620040280501200c0080300200c0280500e00c0281b00200c0980300200c0080700e00c018130020040d44d00200409801002004088010260040080300200c0980102200400801022004098130da0040080300200c0981509e004088010220040880100201a1980100604c00811002094008110060640081301a00401825002064018130020bad680300522c0280300520c0080700601c1880500600c3680300200c0980700a0140480300200401802912014028070060040180100201c01803026001d980100204c00801002044008130020040180100604c008010020040880102604c3680100200c0080302a004008110020440080100d0c4008030020440081318a51c0081100e0640081300604c098b700200c0081900604c03581002002438010020040083700200c028010020041b8010020140081b002004008370020240080500200c0180700200c098050060040080500e019ce = true := by decide +kernel
theorem c360 : R 360 8 0x2014008010da014028010023140280500200400801002004008030020040080100204c01801001104008050020bc01803006014008106b6004008130020040081100204c008010060040181300204400801002044008130261b4008010060040181302a13c00811002044008110020040343f00200c098010220041280102200c0c8010260340080304a0040c803026004175ad0020040080100a00400805002004028010021040080303a01402801022014008110020024f80100200c0e8050020440280500119c008050020048e80500a0040080100a0040d80100923c0080093a004008010220040980100200c0080303a004588010020040880102615c3680100200c0080303a61cee801172004088010220040046487a0040181d00206c0085718a51c0081111a1a400813006074098b7000df4018cb0020642b93b00615c00886cba01c0280700200c00807006014038070820040180100e0240b80300a0140380887200c008070060340280500201c0980300a06c008070260040680101a0240380302601c0380302601c0082e976014018030da00c0383100200c0180500606c0180292a00c0080100200c0383100200cdc80500a024018010060040180500a01c01805036004018130060040180100e01c018030260040081a97601400801082004008030620140080100a0040d80100210400801006004008030020040183100a0041180500a00c008050020140280100a00c0080500201401800816004008010360043647d0da0040080100200c1849a932004118010360040d80100200a1b80100e00c01831002074003f30020440183b0023e40381900522c0180100e004018230020ec018170024540383100521a9f = true := by decide +kernel
theorem c368 : R 368 8 0x100e014038010060040380300a01c0347f00200c0080702601c04817006014028070111440180100e009fd86900a0040381b0060140c80100e04c5b801044db40380302601c0380302601c0082e9a2004008010260040380100604c0a4a300204c0081300204a594af00204c034a900204c0181302a004098010020040149300200c098010260040080689e0040180077a004018006d600c004a5002004004b30020040080102529c008010060040080100200400803002004008010020040081300600400801001131dd801006014003687712c4018050020b9fa8010260040981295e0040980102601a5280102600c0981500200409801026004008010052440080302600409801002004008130060040181500200400806896004018009592ac018006d200c004d102604a5081302631409497026054098130260740994702a04c0aa3d0260748e46889204c0a8131a6214aa85728e0544230300a01c034a900a014034a694a0140080703601c0080700e0240080301120c0080700e0040180100e04c0480701111c01800772001b3803006001ce801022004098130da0040080100200c00803026052518010020440081100204c624a10020440381900204c01813026004098010020040149500200c098010260040080688a0040180076e004018010c600c0052900a0040086d00200c1b8050020140081100200400803002014009b900a01400800886004028010023140280100a0440080093a014008010020140081900600c0080303a0140081100201252 = true := by decide +kernel
theorem c376 : R 376 8 0x1006014018010060040180100a00c0184100201c0180100604c018070620040280501200c0080300200c0280500e00c0281b00200c0980300200c0080700e00c018130020040d46300204c008130020040080102600400803062004018130020440081300204c0081300204c09841002074008130060540081300604c0a84f0020440982d0020040080100d16c008030260040880100200c0080102204c048010060740081900604c03814c62014018030da0040380300e0c4008050060040080300123c008030020140280900600401801006014028070060140d80100604c018010060040380700600c0980100206a1b80102600409801026004098130da0041b80102600c188010260040080100204c008010060c40080302600408801002004008068b20040181300204400801006004008110260240080303a0040c80302601c0a52900600c018130060540180300d26c0180702a00c0980700604c0181500604c0180301115c0180702a00c0980700600c1480302601c6480302a00c098150da0340180705200c1b80700601c0a8026a601c0451302604c098129460dc0983093204c0a81305a04c0981d0391aa2a81302a04c1281c78a04c098270d8efc1b83106e0525a30300e01c0280700200c008070060140380708200c0080702601c048170060140280900201c0481f00201c018fd00a00c0281900e00c0281b00201c098b70060048780900e01c0034f00e00c0980700206a7e80100204c0080100204c008130020040180100604c008110020040081300204c094810020040980300200c098153ba004088010260040980100201a2980100604c0081100231400857004f0c0081316e234018cb0022140181300221ae1 = true := by decide +kernel
theorem c384 : R 384 8 0x40780300617c0580301602c0180b01602c058270ca0341380d0820325b80d08a0304380d0b494c0780300617c0580300602c2680b01601c0080b01602c0481500e02c0380b01602c058390a20344080c6f20326080d08a0304280d1a8d6c008010ce004008010020042b80100602c01813002044008010020041280100200c068030260a42780102200400801002094064c100200c098010220040082502200c068250060740980d052004018250520040880d02600417597002004008670020040080110e0040480b00200c0e8050020440080100200400803002014008110020040280097200402801022004008250020140080300a001438008420040081d0020040080100601c01801022004008010012ec0080103a00c038030020040080100204c0485700200c0081d0020025f81c97a00c6380303a004018150120040c81d0122e40e4a500200433801002004008009760040180b00604c008110020040080100603401825002044008010020041280c96e00401813002044128910020041280301a00c128010220341282900200417825018a14125130120242a80e97203c2b80901e0240780901e05c0481501e0325b80f01203c0480f012084078170120540680903e03c0680f01a03c1080d05203c1082101e03c0782101e0841080f0420810380f0420848951300204400813002004098010020040080300200c098010020440081302636400811002044008c50020440181900204c018130260040080100200c00803026054928010020040345d00200c008b700200c00863006002aa = true := by decide +kernel
theorem c392 : R 392 8 0x4048090aa03a7480f01203a7380906603c0480f0420240a80f0193940780901e0840481f01e0241080f02e0240a80d0ae0240782101a1d40780d01a07c0481f01e0840782104203c0782101e0841080f0420840781701207ac087506538a704df0ae0cc104dd0421bc104da9b20840f82103d35c1081f0ae3ec0f8209a93440f8210424241001d1f60840f8ec65e02a6980d0020245f80d0060040480d01a21c0680c9a200c0680900e0340681f00a0340281100200c0680d01a0347780700600c0480c6b60140280500a0140280500a0440280500930c0280500a014028050220140180b00200428801102004248006fe0026780108822c2534500a0140280500a0140280498a0140280500a17c0280502201c0280500a0045f8010a2004b68012de002668006fa0025f88c0fccbc028050360140280500a014028010060140280500932c0280500200c0280500a06402807146014028a300a01c5a81d0a2074b681d2dd3226381c97a2183e3df00a0140280500a0142f80500a01262801002194009e500285400a890012ec009e51181e11e80e98600c3e80900602c1c839100dea5c844112120a5 = true := by decide +kernel
theorem c400 : R 400 8 0x202a828b70020245f80d0060040480d01a21c0680ca0600c0680900e0340681f00a00c0281b01a0040180d01a3bc0380901a0340682e6b601c0380901d3d40480701201c0481d00e044038070113ec048070120dc0380903a01c0880900e024038090661527180701204c0381b0166cc0380901602c098070360240481903a024198330120740e4fd0120340680100a0340480701207c0080501201c0480e9c20040280d0020140480701201c008090260140381b00a00404809002001a2806a0202a7a80700d3fc3887500e024054fd01a21c028070213ec0680d0193e4008049e6004024ec9d137c008051c6034004d30260140280010638c008007be024008369f201c008030060dc014f100e0240380903e00c0080901d39c048070060044c8c701226c0380100a00c04809012074048090060040180903a00c0381081601c0589b0160040280700e0340687500e0240680101a04c028070220340680b01a0340680d01a0040681300a0340880d01936c0080501a00402805002034068010010827b80a9ea0341f80c9e626c054f10160341383f0220340680c9de0340680d01a04c0681101a0340680d0193aa724d901a0340980d05e034ae80d01a0340681301a0bc0680d05e094060812ba034128249fa01c0383300e07c0386f0113b40480701201c0480700e07c0381f0120327580900e0240381f01201c0482100e07c0482100e07c0482100e06c0f8ed01a1d40380901a034038090120640e80903e07c0481d00e06a9f = true := by decide +kernel
theorem c408 : R 408 8 0x202a8b8030020245f80d0060040480d01a0328a8030020240380d01a07c0280d00a06c0080700a00c0180d0120340f80901a034068126b6014028050360140280100a0140280500144c0280500a004e98013a6004118010920028880049423c2529501e01c0151300600c0580b01602c268070160241980300e02c0580b0160240580b0160e42880d0460328780d0820312480c11a0342435b002004338010020040051100200401801006074008110020040080104a0040080300200c09801022004008010020328780100604c0081b0020941280101a0bc008010360440680d04a00c098010320940181d01a0baaa80b16a0240580d00d432845040160007980b16e02c0683f01a0340680d01a0340650b01a0340680d01a0340680d01a00c0180d0180240680d048a54048090aa03a8680f01203c0480f1660241980f0420243780f01942c0780901e0241080f0420240f80f0420240f80d1660240780d01e0840650701940c0481f01e03c1880f0420800380f04203c1080f0420240f53f01601c055090020140380d01a0040280700e034065070020140680d0ea01c0480d01a0340980d01a0a40480d00a0240c8010020340600501a031ce = true := by decide +kernel
theorem c416 : R 416 8 0x80700e05c0453301201c0480701201c0480aa620240380900e0240383301548c038090160240580906602419809026024198390a2084113930d208129820a5e0848f42101e03c0080100203c0752d00a0140180f01e0140781101630c5a9ab016124053890154840584b0166c94a80f0fd4ac028050722944084871d47c258e223e03c0080b01549c0280500602c058050160441386501a09c0685b018e340651d01a1840695c4a61fc0752d0154ac0587f0154a45a80f01602a9380b0161bc0580aa4a02c0580b01602c0581b01602c3380b0161bc0580aa460e49e8b3184e29c28b2a3608c5d8b31f50848280aa420348280ca3e264058bf1de02c5f80b01a0340680ca3a0340680d01a0344380d01a034068ef16546c0680d01a0940680d01a0340680d04a0bc0681f04a0345c80d0ea0341480d0e92ec03803001464e98a51021228b24f0954208480f00e03a8c80701602c0580b0161bc0380901602c0581b0160240080b0724f4068c301945406841018934068bb01941981 = true := by decide +kernel
theorem c424 : R 424 8 0x20240454501201c0480702e02403808a920240380900e0240380ea5a01c0480f01203c0480903a024048170aa30c119aa74a3242a2630aa2ec2a4e27660240580b01202c048070120cc0480b01201c0480701201c0080901e4f4078c301a1a40782301c984078bb01d3816b806a9e03aa254d0e21bc03808a7552c0486f01d5240580b01550a9e52b0154e28c800a660e41c83914a08c613a2740a292f8231754326f37100e01c038170114ec0480701201c0380900e022a0806a5201c0380907202452809044e7c348084ba024f38089b8b5c0380f07e03c0580b14601c0480b01202c0780b01602c0580b01602c058010160e49e80d0460341180d0820312d80d1760326d32ea8e03aa280aa860fc0780aa821dc0780aa7e02c0580aa6e02c0580aa4e02c0580b01602c0580b0ce02c0553104e194138267361014425904e382854d879201c038170114f4048070120cc0380900e0240553701201c04807015494038090160240580901219c048090660e428821044e64348204ae0851f8209acf2407806a754e40580701602a9b80b01602c0586f00e0240580b0160240080b0724f4068c30194d406395018954069e70193518c = true := by decide +kernel
theorem c432 : R 432 8 0x1002014055510020040186504e16c202730c209a7814b002004008050020441f80100a0040080500228c008030ca00c138030b600c208024e22343080304c9fc0780100a02c0580aa7e0140580501602c0280b02209c3280d04e0342d80d082032aa80d0c20327727f01e01c0387f00e02c0283907208ca93aa4da12a7614b01e02c2980b01602c0580b01602c0580b00a02c0580500202c0586304e1940682701a5c4068410189ac068610193a97680f0e20240780900554a8983914a201d42681261227416101200c1855301200c0155101201c048330121c40483f00e024048090020240480900e0240a80901e4f4078c274e1a40726701e08c078bb01d399ce80eaa203c1f80301602c0580b00e00c0580b01601c0580b01602c0380b04e1940682701a104062650182440685b01939181 = true := by decide +kernel
theorem c440 : R 440 8 0x1572ac804a9e0141383914a169de2830c14008f55d0fe012a680500a0e452881090eeaad84a9fc4d2ac87f00952c0283914a204243b850212aab11f01e1fc03804a9201461839356121db27d0953e89a80100954c008bd27e691da27b20642a7c10900a004025470ca09c1385b0809e4304f621203c078050020040280f01d5140080501e0040280500202c1382714a02c2d80b0da0293b80b0c202a7a29501e0fc1f804a860141c8a504e169d82750c13c89a = true := by decide +kernel
theorem c448 : R 448 8 0x801002002b28010020040056900201c0180100559c008010020040380100a0040880100200c0980500e0040280100a0040080300201408805002011d9801002004008050020040080104a0040183700a0040080f00201400801002004588050020040280100200c0e80501200c0080303a01400811002011d9801001594008010020040080100e00c018130020440080100200401803006094145630020040080100e07c01803026004088010020940180302204c018250520340080304a0bc4880102201c0982e9ce004028d1002014028050020040280102201c0080500201400805006144018230061240184100638c0384b0060896b803006344018030fa00c0380300e00c0180309a01c0180700601c0184d01602c0381500601c0180b0de02c0380b09a0e42881f04607c208571c60785281f090fd4008010020040980100201c00803026004088010020040080100201c7480100604c008110266b400801002004038e900200c0980102204c1680100201c098190020040881b01602c018130020640982d00e2b40953f00e004748070020040180303a00c0380300201c098030060240380100e0040381d00e014038010060144c80301a00c0080703a01c0380700d581ce80700e3a4038070a601c0480701201c0481700e0e40380703e0240380900e0240381f01205c0382901a0340481707601c0480700e0540c80d1660340480d03e0240f80d04207c6780903e07c0481f03d57a89 = true := by decide +kernel
theorem c456 : R 456 8 0x1002002bc801002004d78130015dc0080304a0041280100219c0082500200400803052004018250020940080100200401801006004008010195c400803002034008250020bc1280301923c008010ce004008010015d40080100600401825002044008010020940080300200c0980102200400801002032b780100604c0082f002094128010060a40080105e0940680104a00417825006094068289fa0240485501d5cab880f01203c0480f01203c1080902a03c0656f01e0240780901e0241080f02e0240a80d35e07c0480d01a03c0680d1720840782101e0840780f04203c1082101e0840781704233c0781701e0829f801002014008010020140081100e0040280100a0040080500204401851006204018d5004f0c0184500e12c015685ae0040080500200402801036024008050020040080100a0040d8030a200c4080309200ab680254e02425803160b040280500a0140280500a0140880500a0240280500a06c0280500a0140281100e004028010a20044080109200434800ad600152809094d6c008010020140380100a004028010020140081100609c0183900616c013c10062740386100559134801002004005650020040380300604c0b84f002044008010020040080100e05c01803026004088010020040080702e00c018130020440080100600c088130062b40c80900200c0e81905a0040880702604a89 = true := by decide +kernel
theorem c464 : R 464 8 0x40380702e022ca80900e0240380900e0240559301201c048070660240380ab1201c0480b01202c0480906602419809066024048330721441082279a1a4102a90422ec1058c89a01c0383300e01c0459101201c0480709a0240e80702201c0380901963c0480701201c0d80902601c0880900e0240380903e082c680701204c0381b01961c0380901a0bc0682500e06c0480903207c0481f03e0240880903a072cb80500a0640280500a01402804b1601402800b0a004288010460042480151a001e5800b002a42526901d62c0580b01602c0558901602c058390a20341180d35e031e480cafe034d880d1a889c0780500202c0580501602ac480500a0140580b09a014058630721440688101a354063c70195f40684b0196196080eb0a02c0580b0160140586301602c26805002b242880d2da034b780d5160351d80cb060305326900200433801002002c080100200401801006004008010020040080104a00c008030520040080104a0040080cafe004018010195f40080304a0a46c80300200c0981301a0041746300200400867002004008010ae002bd80100200c0e805002044008010020040180100a00408801002002ba80100a004005730020140080100200c008050020040280100200a26 = true := by decide +kernel
theorem c472 : R 472 8 0x100a0140c80500a0140280500a044028050096640280500a28c02805002014028050021940082700216c00827002104002b816a181a280500a014028a300a012d280500a014028050020140259700a0041c801072004138010b6002ba80056c2cc302c100e01c0b80ab4600c0380300601c0a59900e00c0485f1460240380900601c0358b00e01c038090a202411809044f4c3480856a02058809090e1c0785f00617c2f5a2b2d6541c8390455c9e82b215e120b05a0b3e01c5159d00566c0780b01602c0580b01602c0580b0162c45880d1620341180cae20315880c15a034242c101d6640159700600c0580b01602ac980300e02c0580b01602c0580b04e194068270195bc06841018abc060ab01a1697680f15e01403805001654028050720e44084879cab4255902ee03c0280100a02c0280100a02c05593002014058050020140280b0160140581104e1940682701a16c06841018aac0686101963997 = true := by decide +kernel
theorem c480 : R 480 8 0x202c0687b21e00c008070060340680d0060040682500e0340b80301a0340680d0197040080d00e0340b80301a054068050060040480101a034778030020341280d01a01c0680701a0540680105d3443880ab7e032de8530ae02c2980b0196ec498170161340680cb720340680d01a034065b701a05cc394501a0a40680cafe0bc0680d01a0340682104a034598b2a360340680cb6a0342b8b301a05c0688501a05c06884aa96940285f00e014028050a22042457b0d0b0c255b22960140281900a0140280500968c02805002014028050022f40093f0027a4008bd000f54002c017e4093f80500a014025b100a012d480500a014005a100a00413801162004588010b6002bc80057c2f43026900a014025b100a0140280542e0140380500a01402805002012cf80500a014008b10022c400823002124005af000af05d84a6320140280542e0140280500a0040259cb5a0045880116200411801092004d7800b542e42523cb5201c00804b36014588b1102122bb2bb0956989a = true := by decide +kernel
theorem c488 : R 488 8 0x203c028050f60140280300202c3380501602c0280501600c058050220140580b04e1940682701a16c0684101973c068450183099780eba602c0580b01619c0580b00602c058050020e42880d1020356580d2de0342080cb9a0306026917e02c5680d15e032e889910e02c4c80b01a0745f81101a0340680cb9e0340680d01a0340980d0220340680d0197340685701a0340a80d02221c1680d01960c0682f01a0340e80d0220345c88701a0340980d03221c0682f05d65c00801002004338010ce0040180100604c1484f00204400801002004008cb00200ae480100604c00811002004008010ce02adf80100604c00811002004338110060040181d02602a9080100619c2680b02a0046853f0020040086700200400801196002e580100200c0e801002004008010060040280100200c098050016f4008050020040080304947c00803006011ce80300172401803002004018070620040180300200c1280300e0c4008030a600c0080300200c0280300200c0089900601c7780100601c0389900600c0e8010020ba0580100219c008010020040085700200c00803026004088010020040080300200c1282921200400801002094065b900200c098010220040082504a00c0080304a0a40651d00200c1282901a0a40082e9ce0040086700171c008010020040080300200c0080100200400801002094018010060a40080100209406824b8970c0080304a0a400801019704008030260040180100604c0980d0020ba47 = true := by decide +kernel
theorem c496 : R 496 8 0x100600c018d100600c0187d14600c0180702a00c0380300600c0180700e01c018030161fc0180707201c1c807186019f087108a01869807090e1c0787d00e00c01529072294113df0896e86899626a03c2f80700602c0580b01602a9380b00e02c0380b04e19406827018fdc068450196e4060cf01a1693f803006344018030fa00c0380300e00c0180309a02c0180700601c0184d01602c0380300e00c0586f01601c0584d31e1440f98f03e1042b84503c3340f8487be03c3d80700602c0580700602c2680b00602c0552501601c058070160e42880d102031ed80d08a032db80c196035662ed01d75c0380301601c0180b09a02c0580b01548c0380b00e02c1c85101a204063d901a114065b5018324069ea58203c018030f602c0580300602c2680b01600c0580b01602c0481500e02c0580b0ce02c058390a20344080c7ae032ea80d08a0306380d044dc40780500a2fc038050020141c839102121fa5d1088310b0 = true := by decide +kernel
theorem c504 : R 504 8 0x10020146880100a0140080100a00408807002014008050020140185100663c01a390061040184500e12c0198e5820140283b00a0140280500a0140280500a002ed5d30021440082300211400849000fb4005c61ba1293f80f00a0140080b0160140280b01548c0280b00a0040280500202c0580b01619c1c85101a20406967018fac065c501836c068e265e0140283b00a0140280500a0140080500a014028050c6014028630020140280500a0140552300a0040280101577c1c85104a08c12967048fa4125c2bba129ef80ebb602c0580b01602c0552301602c1c85101a20406acf018f9c065c101a6f4069ea44e03c0580500a2bc0580500a02c0880b00202c0e80501602c0580500a02c0280b00a0440180b01602c1c85101a20406967018f94065d901a114060d876603c0780700603c6880f0fa01c0180101e00c0780ea5a03c0380f00e03c058c30a66ac053e3016274055bf01435c0584860603c3e85f0054ac1c8a5100fe4225bc1aa1208f = true := by decide +kernel
theorem c512 : R 512 8 0x200c015fb00600afc80300e00c0380301600c0380300e00c2680b01601c0180700602af880b04e1940f82703e102f384503c3c40f8266b603afb80700602c038030161340580b00602c0580abde01c058070160e42880d1020320280d08a032fa80c1de034f52ed00e01c0b808be60240380900e024038090157c40480701201c0480706602af780701202c0480b072144108228061a4105e50417b41091e6e20240485501d7ac075e90120640780901e024078210120540780cbce03c1d80903203c0480f012084078170120540684501207c0780d01e0340782101a08c078210417940782101e0840782104079c07821040b129f80300a17c3f80700201428881090fec225cb095788a580500a014028051a201402805002014028010060040280100200461801092001f980113a002e480109600cff2c1002014688010020140080100e0040080100200ce680310200d688027e200c2280709600ce625300a0140280500a01402805022014028050fa0140280500a0140281100a00c0580100214400881002124003ef00178400845132129a2 = true := by decide +kernel
theorem c520 : R 520 8 0x101201c0b61900600c0461300600c0481501200c2f80914575c048090120540480300e0240480901203c2880f0450443480f0460396780e1fe03c243b301200b088070060240a808c1e01b0b808c2a0240480900601c0480f0a203c1140f0d203b0480f0460387e80f23cb5c076130058440180b00602c0180b01602c0580b01602a9880b01602c3380b01601c1386501a09c0684101981c062cd0183ec0682668a03c01802c1e02c018030161340580b00e02c0580b0120540380b00e02c0580b0ce02c1c85101a2040640d019834068450183e4068486b60240485501d82c076090120640780901e024078210120540780cc0e03c1d80903203c0480f012084078170120540684501207c0780d01e0340782101a08c0782104233c0782101e0841d80f04203c1883b01e0840782104081c0782104176401802bf60240180700601c0181500600c0483100601c1b80300e00c0780700e00c0380301205c0481704605c1c40b1921544e8161ee05c8f38700600c015fb0058130180300601c0a80300e00c018030058040380700600c05802be601c1c80707201c118068117ac228061ea01c8f35b01200c1860100600c045f900e00c048150117dc035ff0117f40480901200c0380901e1440782280e1a4075e901e08c070f301e479a2 = true := by decide +kernel
theorem c528 : R 528 8 0x80900600c0462100e00c048150f601b15808c520240480901200c0380901e144078228421a4072db01e08c0710d01e0898180300600b1180300600c018030060040180f00e01c0180700601c0780300e08c0383900d87c034190162740310b00e0898180300600b118030fa28c0180300e0540180300601c0180700600a9d80300e0e40383900e08c034165b21140310900e6598180300600c0a80300601c0a80300e00c0180300e00c0381500600c0553900601c1c80707201c11806c38b5c2280620e01d69318c4200c3e806c4d89428822c350516a82220a6589a80300588c01802c4200c0380300e1340180b00601c0180b01601c0180700602a9b80b00e02c268270ca07c1381f080b4c2281e20607c1337100e01b0f80700d8730d80701201c0481f00e0240b80709a01c0381f01201c0480701201c0f80902e084a28070520340680907601c0481f07601c038150320329a80d0120340f80d0ae0341080902e0240f80903e07aaa80f0be00c3d8030118640580aa660041c83910104b052d0202478d1 = true := by decide +kernel
theorem c536 : R 536 8 0x203c2f80700600c0580b01602c0180b0154fc0580701601c058270ca0341380d0820342280cc6e0308d80d0b4b040180300600c0363500601c0180301600c0580300e1940382700e09c0384101a72c0311900e1693480700e00c0380700e00c0580700e00c03803012194048270121040684501209c041170121692980300600c0180300600c2680300600c0180b00e01c0180700601c0380b00601c2880704601b198070820342280622a01c6a31900600c0a8030060240180700601c018030058bc0480300e00c0380302a02c0380700601c018090660240380903201c0381502e4f40b8c284e1a41096302d8c40b8ba84200c0180300600c2680300602c0180300600c01806c5e00c0380301600c0385100e63c0398f00e1040696300c44c0384860600c0162301200c0380300600c0480300e0dc0180702a00c0780700e00c0380301205c048070120540b82302e0e2128c90aa2740b11102e089c380300600b118030f58b40180300e0540180300e0540180300600c0180700601c2680301600a9e80300e0e40383900e08c034225ba1140310f00e089d9 = true := by decide +kernel
theorem c544 : R 544 8 0x100600c0180300600c0180700601c0180700551c018070ca01c1380704e01c202eb08a018958070b49fc0180b09a00c01806ca200c0380300600c0080f00601c0180700603c0180704e01c1c80704e01c2080b08a018948070b4c0c0764f00601b2680300e00b1180300591401806c7600c0380301e03c0380300e00c0754501e01c075fb04e09c138388561b17489c2b449c1385a73a00c01802c9600c2f64900600c0364700601c0180300600c0180700e00acb802a8600c0383900e0e40382700d0a17384500c4940385a6b5914018030be01c0185ec858842f8070be17b2083f0bd8441f80300d8fc1386513609c4d841134b944d82713448c1385a60600c0180300600c0363d00601c0180300600c0180f00601c1c80707201c1380708202c2280624201c2d29500e0031d8070060040380700e00c0363900e01c03802aa20fc0580700e01c0486501209c048405c61140415901209c0485a63200c01802c4600c0185f00601c0180300600c0380300e00aa080300e09c0382700e09c038405c21140311f00e0996b = true := by decide +kernel
theorem c552 : R 552 8 0x40180302a00c0180900601c0180700600c0163d00e00c0380300e00c0a80b00e01c018070060241980900e0240c80700e0540b93d02e30a1c8690421140b65502e2ea108010018ec008010020040180106e0040080302e004048070060040183100203c008030020dc0480909a08a1b8c909a274261630aa4ac2684870e01c0063b00e01c0080700e01c0380b00601c0355300e01c048bd0124fc044345de114041610122f4048bc55600c0181500600c0480300e00c0380300600b1c80900601c018070060540580700e00c038030120cc048070120540b85102e08a198c90422740b15f02e121ef80300600c0180300600b1c80300600c3e8a300600c0381500601c0180700600c0183f00601c2880704601b29806860bb4228062ba01c2437100602c2680300601c0a80300e00c0180300200c0180700601c0180700603c0180704601c1c80704601c2080b08a01898807090cbc0180300600c0380300e00c0380307e00c0386500e09c0382700e1044d84500c4bc0385a47a00c0181500600b2580300600c0580300e00c0380300600c0180101e00c0380300e00c0780300e08c0383900e08c038410161140312d00e121c3 = true := by decide +kernel
theorem c560 : R 560 8 0x200c0181500600c0480300e00c0380300600b2380700601c0181500e00c0a85f0be01c018070060540486f01201c0481500e01c0a8170a205c114510d215c22816cd605c5d44d00600c0164b00600c018030f99a40180300e0540180700600c0180700e03c0154900601c1180707201c1c806888bec4e80628a01c2435ac8a0240780300603c0787d00d99c046610120240480900601c0480f04603d404431920397c80f046038a180f090b5b2287d01200acf83939a08a202f70445042411f00600c0a8030060240180700601c0180300590c0480300e00c0380302a02c0380700601c018090660240380902a05c288170450fc648214220589f817090f7b33807006022cf80300617b218090be17b2062b0be1f45180707e0233280300d89c2f87d00e0243e808c4a0fc2f6170721444d82313598c4d43d134bd44d13d0461221080700d9840459f01201c0480701201c0485ecbe0240380900e024036290fa28c03808cba29c0465b0121bc048a30120230a8b10a215c11658cae1597985627608c24421012024018030118fc0180301205404802c4e1ec04809012054048030120240180901e144078228761a40782301cbc40713901e089a2 = true := by decide +kernel
theorem c568 : R 568 8 0x200c0180300600c0180309a1f40180700601c0180300600c0780307e00c0385100e46c0382300d1744d84500c55c038d460600c0180300600c0180100e01c0380300e00c0480300e7840383900e3240368101e2740315500e1213f80301e3440180300e0540180700600c0180f00601c018070060040480300e08c0382300e0e40386d01e2740315300e1218180300600c0167ecf600c01806ce200c0380300600c03806b4200aa780300e09c0383900e0e40344e6062740315100e1698167f00617c0159cb3d532a583914a20226300cf853c2416100600c0167b00601b3780300e00c0180300601c0380300600b3c802cee00c0383900e0e40382300d12b3a84500c5340384863200c0166900600c3e80300e00c0380300600b2480700628c0380300e00b1687d0be28c0380300e00c3886f0fa01c3d6730721442b8228a51242b8450ac52c1184881600c01802ce200c2f66f00601c0180300600c0380700600c0159b00552c0180300e0e40383900e08c034465fe1140366d00e2e997 = true := by decide +kernel
theorem c576 : R 576 8 0x80700e01c0080500e01b4880100a01c0d80900e0240380500e2bc0380100a01c0380100a01c0d8090a2024118092a5a3b46808622020b9809044e740380700a0140068700a014038110020240e8050060240080500a2bc0280700a0440380100e01c0485101208c049528c61a404823010c3c0417073a00c018030060040280302200c018010020140180300e03c028030020140780100a00c0880704e01c1c8072e201c3680b13a018b780704cdc40180300600c2f80300e00c0180100614c018072e201d6b80704e01c2030d08a018b680704c94c0180500da2b44805001a1c328272e2101858262d6098b080700e05b4280300e00c01807029a0c038030be0240380900601c035db00e01c038090a20241180948118434808612020b4809090d140785f0062bc03684a660e41c8814f91798316723c52c0768300600c0180b01600c0580b0154c40180b01602c0080b04e1940682701ab5406841018c140616501a09960 = true := by decide +kernel
theorem c584 : R 584 8 0x40780500a0040280b00a0140080500e02c0553100a00c0584d00a02c008050020140580501602c0280b02209c3280d04e034dd80d0820318d80c2f60334d3df00e01c1980700e0234e80900e0240c80709a0240e80702201c03809019a6c048070120640381b01204c0381101201c0481700e0240f820a5e01c0d80902a01c0d81f01a38c0380905e0341780d04a01c1780903e0240c81f01207c0f8090220240e81cc62014028050760140280500a36c0280700a0140280500a00402804a660140280500a0041c801072004118012ce00236800631a642534500a0141d80500a0140280500a0040280500a014318050020140280500a06c0280aa620140286300a0040280b00a18c1386504a09c129bb04a10412316d2e181fa80700e0cc03807011a64048070120640384d0120740383900e01c0480cd2e0240380903201c0d80903a01c0d80900e0240b80701207c1052f00e06c0481f00e06c0f8ed0197740380905e0341780d04a01c1780903e0240c81f1da0240f81f1b20240c63100600c0180100a00c018030060040280302200c0180715e014018af0020143f80115e00b4a8070a201c118072a601a3490f08a018bc807044e1c0380700600401802d1601c0180701201c0480315e01c0380100e02428809046025204670d20218a8082ee024112d7005a240280300e0240380300e0040280100a014288232a5a4a323122ea088f2 = true := by decide +kernel
theorem c592 : R 592 8 0x8010060040080500a01c0080500a0040280100a00c1380307200c2d80308200c4e8070c200b50269002003508010020040080100201c0180302600408801002004008030060441480304a0a4008010020040381f00600c098010220040080300604401825002044068010060940081100e04c174bb00200409801002004008130020040180100604c008110020040081100204c0080102600c00803026054008110020040080100d8cc008030260040880103a004018190020040881101a00401813002064018130020baaa8030060540180300600c0480300e00c038130060440180300600b4f80900601c0181100e04c0181100600c0380700e0540b63100601c098030220340380700601c098030220240481101207c0481100e04c095290060040280300201401806c5e0040280100a0140580500e1940382700e6ec0384101a58c0386100da794a80500a0ec0280500a0140280500a0034280500a014008bd0024fc008bd0027a400471000c80c084a4fe0140283b00a0140280500a0140880500a0140280500a01400804d06014028010ca0041380104e0042d8010820018f17f0c0c64078af00e0140380500a0029980300a0141c83910259a3731c2f9a70dc = true := by decide +kernel
theorem c600 : R 600 8 0x100a0140280500a0140080500a00c028010022f40082700216c00841002114009030062f11e80500a0135480500a0140280500a0140063b00a00c0080500a004028030020040280300a09c138270b51f4363271386343082704cd1400804d4e0040280100201c0080100200c5e80304e00c2d8028f600c228070c200c132270020135380100a01400807002014008050020140186500609c0185b0061b40189d00e184018264d20140281100a0140280500a0140080500a0140281100a00c0280500a01402802c7201402805002014058050261940982702616c0986d04a270c586076603c028050f60140280300202c3380501602c0280501602c0281100a02c058270ca0341380d0b60342080cd4a0342280c308c64008010ce004008010020042b80100600401813002044008010020040882500600401825052004008010020940663700200c0980102200400825006004018250020440655500200c0981301a09c0082e9fa00c0280100a00c0280100a00c036350020140280100a0140580500e1940382700e16c0384101a72c0386100da896b = true := by decide +kernel
theorem c608 : R 608 8 0x20140281100a0140280500a0140080500a014028050220040280500a01402802c92014028051460040283f0f604c3281304e04c2d81290215c221970c0f24018050020140280100a00c0880300d91c00804b4a0140080507e0140386500e09c0385b00d1f99784500e184036b05da0140280500a014008050099140280500a012d8805002004008270027340085b0021b40032d002098ca8605560140281100a0140280500a0140080500a0140281100a00c0280500a01402802c8601402805002014058050261940982702616c0986d04a740c98607660140280500a0140280500a01402804d5e0140268b00a0140086500209c0082700209c00841000ca8c8860556014025b100a0140280500a0140080500a0140281100a28c0283b00a0040280500a01402688c82014028a300a1ec0283f009314138650ae09c1385b0adab42b32831e1821b80300a0040280500201401806c7a004028050020140280b00a01c3280704e01c2d807082034228070c201b552c1002004008010020040280500a01c008050020140080500609c019e300616c0186d006274038610060994a = true := by decide +kernel
theorem c616 : R 616 8 0x20040280100a00c008050020440380100a0040280100a00c3280304e00cdd80308200c228070c200c1329500a0140280500a01402805002014008050020045e801046004d28010820042280120600c5e25300a014026a700a0140280500a0140280100a0140180500200547801046004248010820042280150a00c952ab0060140080500a00c0080500604401806ca2004028050020140580500e1940382700e16c0384101a1140386100dad17680500a00c0280500a0140280500a0035480500a0140280500593c0280500a0040280f01e04c1381307204c2d8130da19c4e19f0c0d140180500601402801009a9c0280300d9340080500a0040280f00a01c1380707201c2d8070da02c4e8070c201b592d700600c0280100a004008050060440380500601c268050020040283f0020140386500e09c0397100e1019884500c66c03826632014028050220140180500a0140280500a014006a700a0140280500a00b2580500a0140080501e014098270260e40985b0261b43389c332181c3 = true := by decide +kernel
theorem c624 : R 624 8 0x400800d7a00c0080100201c0080100200c5e80327e00cd280292200c2280720600c5e22700a01402804d4e0140280500a0140280500a0041b80500600402805002014018010020140180506e08c1b84891e3241b89d06e12c1892a6e2004026a7002014008070020040080317a00c9f80334a00a4680313a01c8180317884400805001a9c0080100a00400807002004006bb00a01c0280100e0040180304600c24802d6e00a4580313a01c25803044c0c00804d4e0040280100201c0080100200c5e80327e00cd280290600c2280720600c5e2270020035d801002014018010020040280102201c008050020040280100a00c2880304600c2480291200b5c80709600c1130300600b5b8050060040380300e074008030060040181300601c1880100a02401801006004028050060140d801002014018010060040181d00e01c00801034f7c00801026004008010220040080100600401813002044008010020040980100200c0080302605427801022004008110020040365300200c098010220040081100e06c008010220445b80100604c008190260b40181300e0bac0 = true := by decide +kernel
theorem c632 : R 632 8 0x100e014008050f60140080500e06c03808cba0040287b00a0040380700a01c0d8090a2024408090922336280866602425808d94cbc00800d9200400801022002d780100200c0080303a00458801002004088010ea15b6380100200c0080303a61cee801172004088010220040068ecb20040181d00206c0085718a51c00811119b140088516e002648031960040c85727600c2b88d10c68318811021b0c088110220440d8a3025b04088110220440d8110268f43a811021a332b8110260446981098e55408947166211818030060540180300600c0480300e00c0880703a00c0880300600c016ab00e00c0380302201c0980302200c0180700e01c0a816caa00c038130060440680700e00c0880704a00c088090120440481f012064038130255540280500a0146880500a0140280500a0140280500a01400801046004118010920043680113a00425803254aac00800d7e004008050060040080100a004088070020140080100a004028030a200c1180309200a4b80308a01c25803044c0c00805001a9c0080100a00400800d7e0140380500e0040080100608c01a8f006124014950062740384b0060896080100a00400800d7a0140380500e0040080100609c018bd00616c014930062740386100609929 = true := by decide +kernel
theorem c640 : R 640 8 0x40180302a00c01803006024018070060440381d0060440180300600b5880700601c0181100e04c0b84f0060440180300e01c0381502d9ac0180702600c085e2b6601c0181100e0940181101202404875012064038130255ac0280500a0140880500a0440080500a0440280502201402805001afc0280500a01402802cd20140280542e0040287f17e04c1181307204c2481294232c221ad09502c0380700a004026af0020140381100e02402803012054028af0020040280700e0040280702202428809046024a949f0d20219e8083560241138700a0140281100a014025b100a0140281b00a014028050020140280500999c028050220140380500a0140280100a014008230020e400849001b340049d000ce8d484a84201c0280100a1ec0280100a01c08807011994008050f60140080100a01c0d80700e014038110121440488101212446869010ce40484b011b39c3801001b3400801002044005af0020040180100607400811002004008110021d42b6ad0020040180100604cc384f0020440081100204400800d2598c008030260040d8010ae314008110055b40088500206c088b7001334018130020642b8030ae234141a6c8e014028050096c4028050020140281b00a0140c80500a0140081d00a0140280500a01b3080500a85c0280700a01c0281b03a08c0e8b103a123646c3038cd8d284a816014025b100a0140280500a0140080500a014028a300a1ec0280500a01402690cbe014028a300a1ec0283f00932c138650ae09c1385b0adb1c2b334346181ef = true := by decide +kernel
theorem c648 : R 648 8 0x100a014026f500a0136e80500a0140280500201402678dd6004588011620041180109200379800dc86d4252aade20133b80507229440848959b8c256ee211bb402804db6014006eb0720e440848955ba4221b229600400800dce004006d900200401341002004008010020140180100a004028050020440080302601402800cea0040280100200372801004a7c026e308a08b703f50060140180300e01400806d4e01401806ce2004025a900a0040255900a01c1380707201c2d806950d1c4e8070c201b6b3030060142f8070fe0140380700a1444084894cd136f84ada85dc018050020140180300a0040280302200c0366f0020136e8050020136d87f00a01c2880710201c24806949b642280709601b6932f00600c016d700600c016d4da600c038050060440180705200c0180300601c0280100a00c0880300a0040381300a00c0366d002012d380500201368805002001fa = true := by decide +kernel
theorem c656 : R 656 8 0x801002074008010020040080100600c0880303a00408801002004008270020040180302205401813062004088010020040080702e004018130020440080100e00c01813002044048010060740081900e04c0c5290020040080102604c00801006004018130291dc008010020040980100200c1880100604c008110020040080100da04008030260040880100200c0080302606c048010060740081100604c0081a9a20040180500a004026a700a01c008050020140080500609c019e30066ec0186d006274038610060993f80100200400827002004018030220540181d062004008010020040080306e00c0880303a0040881d05a0040080100201c0b80100604c008110020040380300604c008110120040181d002064038130313f40280500a0140280500a0140080500a0140267f00a0140280500a012d855d0095640780104e004528010b6002598006920037c1bb0c0d6c0780500a2fc038050016b402839072204244b0df6110dc177002004006f90020040080119601400810dbe0040080303a00400801002004028030020140080500a0040181300a0140067d002014008010016ac0080304a012ad801002004116f68f20140280300a0140880500a0440280500a0035e80500a014028050059ec02805009bd400804de1bb4098270260e40985b0252bb7384436e181c3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))))) (appendSafe (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (appendSafe (cs c104) (cs c112)))) (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (appendSafe (cs c144) (cs c152)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c160) (cs c168)) (appendSafe (cs c176) (appendSafe (cs c184) (cs c192)))) (appendSafe (appendSafe (cs c200) (cs c208)) (appendSafe (cs c216) (appendSafe (cs c224) (cs c232))))) (appendSafe (appendSafe (appendSafe (cs c240) (cs c248)) (appendSafe (cs c256) (appendSafe (cs c264) (cs c272)))) (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (cs c304) (appendSafe (cs c312) (cs c320))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c328) (cs c336)) (appendSafe (cs c344) (appendSafe (cs c352) (cs c360)))) (appendSafe (appendSafe (cs c368) (cs c376)) (appendSafe (cs c384) (appendSafe (cs c392) (cs c400))))) (appendSafe (appendSafe (appendSafe (cs c408) (cs c416)) (appendSafe (cs c424) (appendSafe (cs c432) (cs c440)))) (appendSafe (appendSafe (cs c448) (appendSafe (cs c456) (cs c464))) (appendSafe (cs c472) (appendSafe (cs c480) (cs c488)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c496) (cs c504)) (appendSafe (cs c512) (appendSafe (cs c520) (cs c528)))) (appendSafe (appendSafe (cs c536) (cs c544)) (appendSafe (cs c552) (appendSafe (cs c560) (cs c568))))) (appendSafe (appendSafe (appendSafe (cs c576) (cs c584)) (appendSafe (cs c592) (appendSafe (cs c600) (cs c608)))) (appendSafe (appendSafe (cs c616) (appendSafe (cs c624) (cs c632))) (appendSafe (cs c640) (appendSafe (cs c648) (cs c656))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 8 0x201c039df00e01c0380732601c0484b00e0a40483d00c1a40481700c19c1e06500e01c0380707a0240380905601c2180908601c2180902e01c2183c0c601c0380908e0241e8340c201c2180907a01c2183c0be0240b80702a0f43c84708e0241583b11e01c218070860646084712a11c1584712a11c1584712a11c1a80708610c398151e22182e82a0b60a82c89504815c1484309c1541c0532d60ac1582b0541441582b08610c2184f0561c827a0d0560ac1582b0781342184309e0ac1604b1e60ac1584311e10c3989505610c6e82b11e10c39872a52024048210120240704901e0240784b01207c07895012054078350120e40480901e1182380f01203c1a80907a03c0b80902a03c1a80907a03c0480f01203c1a89e08a0241e80f02e0241e80f06a0241e8352a211c4a80901e0d4238eb01e05c2304308e2540483d01e0d41a88f01e0d41a00701e0d40783506a23bd38090120840480901c104078310120540789501203c1d80903e03c1b8090720240480f08c0fc078310120540780901e0ec0483d01e0dc0483d01e0240783113e66c0481501e0241e80f06a2781e80903203c1a8090320d4478460760240a8470120f40785d08e3ac2382b0120f4078350680e40783506a23c0783501e0ec1a88effe0640c9130320641d03707625c0c82d0740d40c8360660640c83b0b80c41d8970320b41d81906e0f41d81907625cada2f0320b41d8191820d40c88f0ba12c0c82d0ba0646082b07a0d44784b06a23c1d88ea26024048210120240702f01e2540480f0960240f80f06a0201680f02e0240a80901203c2302b01e024078350120f4078350120f4078170120540780901e0241e80f06a2781480907a03c1a80907a0d01380f02e0240a8350f211c0483d01e0d4238eb08e2540483d08e2542384301e0d41a84b01e0d40783506a2240783506a23bff9c903c0941e8740440847801f03c0740f83511006c1683d07a0d00c01706a0f41a83d06a13c1e82d06a0f41a83c02a0d00901001e0f41a84f07a0b0068f31e20f0058351d65946e0090e60d00383511e0d44788ea7e024048210120240700501e2540481501e0240783b01207c078370120e40480901e1180180f0620240a80f01203c1d80907a03c1b80907a03c0480f0620241e80f01203c1a89e0020240c80f06a0240c83511e11c2180907a11c4a80901e174238eb08e0ac0483d01e0d41a84b01e0d40783b06a23c0783506a223d3 = true := by decide +kernel
theorem c8 : R 8 8 0x40380703e0186b80702a01c038081aa0240380903201c1480903a01c1c80702a01c0a80700e024230d301201c0481900e06c0481d00e06c2384300e0f40483d0683440381b02a0b40483d02e1e40381b07a3040480701205c0b80907a0d0628070360241e8070360f46084610a01c0485d08e1742382b00e1740483d0120641e8c10120f41e0150120644c81502833c0a879028334180ca1920540b88302a0b40b81502a1e40a8790621086381702a05c4181505a1e47981702a0c4cd8150f205c5583c18a05c5581505a1e47908307a05c418430e60f40a8171060d4478791e60d00983502a0b4165d902e058618321823340b85417e05c6785502e154558170720cc1e0bd0aa05c2a8ab02e1e42a817156154558170f23341a8551560f03785507a0d0268170f22782289e07a1544f8ab13c0444f82302e1e43c8f2a502e85c0b61682c8580af1542b4550ab3342a0530a41462ac3c0a11561e040075154278308791542704d02801c0043c8f31e4c640a8141320540a83012e2540a8171760546c8170f20504a81502a0c42109302e0540b88302a0b40b84f02a0b42181506a0f40b8791542444a83d02e1e42187307817c0a87306a2ec1a88f06809c1a88e9fa2640608f08e43c2308d3262540684702e260459930960344384712a2641c84708e11c2308908e11c2381708e10c4a08708e1742385d08e0ac2385d08e11c2384610a11c0b84702a118418cc10211c2e84712a11c2e8952a21183984308e1742385d08e0ac2385d08e6644a84b08e174238f108e1744a82308e1740b88308e2544a07f08e0ac4a8dd08e254188891b601c0381f00e01c0307d00e0540407a0f20240380903201c1480903a01c1c80700e01c0a80702a0242307701201c0481900e1740481d00e1740381500e0f40480701201c0483d0681d40381b0120f40381b07a3040483d06a12c0381b02a0b40483d02e1e40381b07a3042307308611c2e8470ba11c158470ba0241e8090320f46080907a0f0058090322640180346a00c0180302a00c148030061ec018060e200c0880708600c0880300600c0a80308600c0184300e00c0381b00604403813006044018150861e40181500600c0384700e10c1e06f006044038430060442187308e10c4a06d006054038430781ac2384700e10c0b87900e10c018110621cc238eb08e3ac238eb08e3abf4 = true := by decide +kernel
theorem c16 : R 16 8 0x40480822e0240480e22a0240a83101e0ec0488701e0dc0483901202407a6c1d603c0480f02e0240a89422603c1d80903203c1b80903203c0480f01203c0b808222038648cc1620240c80f12a0240c8952a264c4a80901e05cf810f1284340784b0f63acc989501208c0799901e0ec4a03501e3c44a01f01e0ec0783b12a12c078950622240783702e2240789512a0e47880302a00c0a80302a00c0a80308600c0a80702a05c258030220541680702a05c3c803022054168030060540180300600c0481506201c0c80302201c0e80302200c018030043a40380300e06c0181100e04c0181100600c0380700e0540b0af00606c0381500606c0a8ed01a01c0382f006044038250060440481f0120640481f0120641580700e05c1b10b00e01c0380621203c0380702a074278090620c4bd80702a01c0380700c39c048070120ec0381501205c0381502c41c0483100e05403807012024048170a82fc0381901205c0381501205c0381d02e544c980901205c0307101205c0310501015c0381501e12c0783b01e2540783501c0740783700e0540a838ffe00c0a80302a00c0a80302a00c2180302a0240a89420600c0a80702a05c258030060540a10100600c018021fe0240180702a00c088151b201c0a81709e00c018030043940380300e06c0181100e04c0181100600c0380700e0540b0ab00604c0381500604c0a09513201c03815006044030690060440484b0100cc0402d0120e3ff80302a0087e8021f60087c80300600c01a6d00601c2580302201c2180302200c0a80302a11c4a80302a01c2e8170f200c088430e601c1583c1ee00c0881505a00c2180308600c1484300c374010d900e06c1e8c10060442187300e04c1e86b0060442187300600c0384700e10c1e0a9006044038430060442187308e11c0385d0060440382b0060442384b08e1742301908e174990f41e43c4210ef0843b0750e81ce18414a6b07a0987298d086108710e107a1842187307837c2187308610c1e0d30783185e0a70861cc1e8270861c8499a81101dc1e8610861cc1e0510861c82386007c0c01501600609ab580700e05c0380700e01c0780701205c038150120ec0381b0120dc0381b00e01c038061ba0240a817012064038190120740381900e01c0480901205c0381501205c2a0a500e06c0481700e06c0b88308e0240481700c36c0485d00e06c0482b00e06c0783501e0ec0783501e0ec0481902e20c038310622240481d02e13c0383106208c1580302a00c0a8030060540180300600c0480300e0640181100e074018110060540181500610c0181500e0540b84b0060440a82d00e0540b8790060440a82d00600c018021b20240a81700e0640181100e0740181100600c0380700e0540b0a3006044038150060440a82d08e01c0385d0060440382b0060440483d0120640483d01206415 = true := by decide +kernel
theorem c24 : R 24 8 0x101202410809012038ac80f1e20240f80f06e0240e80f01203c1a8091720240480f08c55c078350120f4078370120740780901e0d40483d01e024078350120f40783713e5e40481d01e0d44f15501203c1a80907a11c7880907a11c1584705603c2380f06a11d0780f06a0d0a980f06a03c1b83511203c1a831111e9d0781e2a20f45c14e29a660a581e29208c0f82c28e07c1e83d068510a183507a0d44183d05a0d41e83507a0d41e14106a2089fa3707a0b41a13c2744e41e9990784d89a13341e1cc1a8eb06a088988342620d44753f0060540a80300600c0180900601c0c80302201c0e80302200c018030043ec0380300e06c0181100e04c01811006054018150060c40112f00e05c0181500e06c0b8830060440a86b00e04c0b84f0060440aaad00600c0380700e0540b0bb006044038150060440a82d13201c03815006044038f100604404a0f012064049c90120640a80302a00c0a8030860087e80906a00c0a80703205c258030220541680703a05c3c8030220541680302a0540180300600c0480300e0641ba310060440381d0060440a839006054018150060c4010f900e05c0181500e06c0b8830060440a82d00e04c0b84f0060440a82d00600c0380700e0540b0b9006044038150060440a82d01a01c03815006044038870060440481f0120640481f012064c58150284b0950f10420540b84b02a0b40b12902a0b40a8150604608b81502e1288584b02a60c0b82302a5388094f0620540b81f02c338610b702a0b40b82302a0b04c95011e07c0b84b46a60cef05d02a08c1084b04244c1002504244ae180302a00c0a80306200c0a80912a00c0a80702a058938030220541680702a05c3c803022054168030060540181502a00c0180900601c0c80302201c0e80302200c018030043bc0380300e06c0181100e04c0181100600c0380700e0540b0cd006044038150060440a82d21e01c038150060440305b006044048b901206404875012064158030060c40180300610c2180f00601c1d80302201c1b80302200c0180300610c018310060541887900e00c0381b00604403813006044018030060c40181500e024038310642d40181100e0c40181106225c2380900e1740181100e0ac0181100e05c0483d00e06c0b8830060440a86b00e04c0b84f0060440a86b01e12c0783b01c08c0783b0ae00c0a8022483f07880302a00c0a1222422508f80302a01c2581709600c088291220188e83c23600c0881504600c0111900610c018030861088a80300e12884903006044038230060407f96b00600c018021da01c0180703600c0880702600c088030060186a8061943005980302201c1180302025ca808c0f41e40384b006044030590060402484a0800d81702000a08c83 = true := by decide +kernel
theorem c32 : R 32 8 0x809012084048350106e4071b701c6d40481901e0240783101207407835012054048350120d40784636603c1d80903203c0480f0620240e83511203c0b80902a03c4f80906a03c1d89f2b60241e8343620240e83501e05c4f8ab0120f41aa0b08e1140483d01e11c0783108e0ac0783508e08c078350685940783501e0c41d88301e0dc1a88901e0d4078350684f40781706213c0783506e23cc58f10406b8d61ab1986a41084434e0844f1a513e08c2b83913c688d089f08a0d4b189f06a27c1a19f13e0e41a82319a1141a18f13e3c44f19d13c5fc7882313c5d8b116113e1144f95b13c66c4f82313c4e8aa13913e2ac4f198b2e04c098d902604c091970260b40e1943260541481502604c0981305a04c1681d0546440a82b02a04c0982d0261ac0e81307863c098150260f0c681305a054358790860ac0a86b0561ac0a83c26d3440180231600c01803006008c480305203c0480706200c0e80708600c1c80300600c018430060ec0184300e024038310060742188900e10c0182b00600c0183b00610c0789f01201c1880303a01c2180305600c2180308611c1583500e10c0182b01e0d40184300e0c41d8830060dc2188900e10c0783500e10c1884f0060ac1b88f02a004008250020040081d002094008010023ac008110f6004018eb002044008010020740082b002004158010220040880300200c098010220040e82b1120040e8010020042e80105611c788010060ac0085d0020ac158dd0020440e82d0060ac18889002044158730020ac0082b08e0ac1a8030560042e8471d611c758471d611c7581503a0748481d03a0d8c318506c60c0e83103e0c42781d05a0740e8370546041b81d0620ac1884f03a0b4448f306e0741b81d0d60d0bf81d06213c0e82d0561ac0e86b0860ac1a15b06e0746086b06213c1a17ca52024048210120240717b01e5940481f01e02407831012074078350121d40480901e118bc80f06a0241e80f01203c1880903a03c1a80907a03c0480f06a0241e80f06a278bb80901e0c40481d01e0d40483d08e5940483d01e11c0783108e0ac0783508e7240783706a23c078350622240783501e0d41a174ef69bc0f17307a3b8b816e2da07d5716b03e0b41a8ef07a0f41a1682ce0d41e8351060f41683507a0d41e8342c8588b083d06a20c1e86b06a0f41a8eb06a208af15d06856d378350f20d09883426211273 = true := by decide +kernel
theorem c40 : R 40 8 0x10020041b8010020041582b0020dc0081100600401837002044008010020041580106e0040e8371120040880102200c00803026004088010020041b80103a0040880103a038d680100604c008190020ac0081d006004018370021740081106e25c0081d03a1ac018310020f40181306213c0081903a304071710020dc0183701c53c0a80103a000f88243a20040e80103a000f78e91ba0040881d0587b0f580104a008f4831112004088cb276004001e70020ac008010560ac001e3002044011d900200c1180102200400801000734008110020440180100604c0081100200400811000700db1ab00200c098014160042280032a0a8c9803002008c384230a0041117a2de00422803044560a689903a070f281d03a0d8f183110e0c46f81d05a0740e8371e072c1b89703a0b46ea110620741881d06e0741b897038780da1a903a0c40e83712e330ef8dc3b8624758303061bc1816b12a23c0e82d05a0c47814aa5200c0183106c76c01803006008ec80306200c0c80907a0dc0383100607401803006008e480307600c0c80701201c1880303a0c44480706200c0e80300600c1d80302a038d380300e0c40181d00e0c40181d0061140181501e1ec0383100475c0383100608c0716d0060c40383102c5ac018370622240383101c51c038310622240183706c7542b80103a0040e80103e0744480103a0041580104a0040f8371120040881d05a00c0f8311120040881d05a004008330020040080100221c008110120f41b80303e00408801002004001c700204400811006004018130020440080100204400829012084038030260041480110e0041480900200c0f8011660240f80903e0240f80903e0540081d002094008f100209400801002004008f1002044018010060ac008110020740081d0020ac158dd0020440e82d00610c0082b0060ac1888900204415ab10020ac0082b002094158010220ac228010220acb18030860041580302610c1c8010220ad3a80100200408801056118d180100604c0085d0020ac0082b0060040182b002174231690020ac0182b08c514781d3048744151cf054734661cb04a110e41c708609c2ba730560ac1584505672c2182b084714158270560ac158730546f8d91a105610c3582b4e20ac2282a32210c158423020ac131782ce0ac2284304c558a152902604c6c81238604c16813026070e08150520540981305a04c16813026074151bf02a04c0a8130561cc0986b07a1a8de1bb0260b40a92509e0740983c36204c0a9250261ac2182b02a1ac158150785027e = true := by decide +kernel
theorem c48 : R 48 8 0x801002094008010020440022d00204c008130008ac0080301a00c1b80105e004008010220041582b082004098010260040080308e00c1b8432f20042e801022004088010260ac358010260040082b08c8a40080306e0040c8010560a91380102604416801056004158110e600c2e84733e00c158150d60041d82b11e11c158430060ac2196d0020ec238350021746d8030060a40180300610c0122500600c0380300e08c0182500e7d40181300600c0184300610c2184100600c0380300e10c1e9db0060ac0381500604c0184300610c0180308c88c0180708600c1580702a00c1580308610cea80308601c1e80308600c158430e611c018430060ac2188900e10c0182b00e10c0182af4e00400825002004008110008840081300204c008cd00200c0080306e00417801002004088010560ac208010260ac358010260040080300200c1b8432f20042e80102200408801026004098010020ac2321f00200c1b8010320041582b29600415801056044398030860041584707a0041584643a0040182b0862240182b002173ff81903244c0c8190748690c83b12e0641683a42e0641b81f0320641d85c42a0ec4b95b45e0641683b0320dc2e83b0320ec4b81905a0ec0c8c106884c0c85d26e1cc2e8730323041585d06a1e41d88f0688441d529002001078010020041580041a0040080103a04c278010260240380241600417801002004158010560ac208010020040e82b1120040980300e00c158424120042e801056004158010020040e82b1120040980906a01c0182b0021740082b0020ac0184308623c0184300e04c1e86b00610c0082b08e0040182b0021740483d0ba1ac0a99910c81c2e2050b880c4a82e402208ffab305e240fe8290ba1742e85c3f61742e85d1047e51b85d0e60ac2185d0ba1742e85d1047dd1b85d05a0f0fa8430ba174158790f20ac3c8430e60ac6e85d11e2542e52903a0741b8663a20dc8481d05a0c40e8312120741681d03a0d8f38363ca074168303b60cc1890903a0b41b81d06e25c0e8d90406bc0e83109e0747682513a0746c18b04a0c484825046080b98372120c4848202a14fc0081d002074008370020740081d06e3740081103a0b4041f30020740181d0622240081103a0b40080103a0040e81d0020040081d00204401801006074008110020040080039e0040880102200c008030260040880100200408801026020dc80100604c0081b0021d4008130060040181d00234c048ef0020740181d0122e3f4 = true := by decide +kernel
theorem c56 : R 56 8 0x100200412800552004098010020040880054e0040080300200c0e80105e00409801026004008010220041582b0820040080300200c0e8431120042e80105604c358010220ac39847054a915180102600c158430460040d81305a004088010220041b81d08ca640080303a0040d8010560a93080102200c2e80105611c0082b0060ac008190563040182b0021746280700ca840383d00ca7c0381900ca714d80701201c0481500e04c0481700e0a40383d00e0f40381900e0f41e84101201c048070120540381307a1ac0481706a2ac0384300e0641e88f00e0641e88f0120d42329900e04c1e80902e0d45580702a0f43c8464be11c2e80907601c1e80902a0ec418070260f43584647211c0481508e0ac1e86b08e08c2383501205c0483d01205c0a84f0120f40e8c136ca594a29307a1a14828e518a294481f068a194282303e0e41e88f07a101418405009fc1a83d06a0f13e8351549ec1c83d0449b12e2570d20d4ad83d0820d4ad83c4f08d91a2290689d93a223044879098351560d0fa8351560d1395ad00200412801002004158004e20046680100207400813006004018230020bc008010020ac0082b0549bc00801002074008130561ac018010060ac219ef0021740082b0020ac008010560040e801026119368010060ac0085d0020ac1525300610c0082b08c8cc0080305610c6e8010ba00c0a8464d60042e82b11e00c158010b9ffc628244d20ac8e8f929609415897188999328844c60941582b0560ac158970561aca58410860ac21a790560ac1526105625c1582c4bc974158430569d91882b0867541587308620ccf8410561cc3984305544c0080104a004008004b6004098010220012c80100200c0080303a0041780100200409801026004088010560ac2080100200c0080303a10c448010ba0040980105600408801022004008464ae0040181d00206c2325500204c0182b0863740082b05494c018430020ac2380105600c158010320ac608030560042e7a70060092880300600c0c80249e00c0180900e01c0a80302601c0b80304a00c0180303200c2184249a00c0180700e01c0a80302610c358070860f45580305600c0c80303200c0180906a01c0381500604c038430060ac0184300610c0381307a1ac2380300e0540182b0861ac038430060ac048170ba1ac0182b0060ac1524afd284c0624908e2dc2386848c9150980c4860355a24101a0491f82301a0e42384708e1742384047a1042384708e11c2381508e04c238344760e42382308e1742385d08e11c2323846c8d42384702a11c1584706a11c1e8464669d9188470ba11c2e84733e11c0a85d10611c1584108211c1584308e594238344388442383508e254238350862242322f02a1ac57 = true := by decide +kernel
theorem c64 : R 64 8 0x40081300204c0081300204c008130261ac008110260b4032d700204c0181302a08c008110260b400801026004008010220040980102604c0180100604c008110020040081100204c098410020040180100604c0a84f002044008110020440080100ca2c008030260040880104a004088030520040980d00200c1280103200c0980105e0ac018025a8b496880300600c0d80259cb316580300601c0981d00e0c15f8230060e40180300606c0184056a1040180300e01c03815006049642c700e0c15783900608c0181b00606c01803010a240180702a00c0980706200c0e8024ca00c0d80907601c2080702a06441803024b11612430060192080305601c1180306e0240b8083fa01c1881509e0096081d18236c0081300204c008130261ac0081300206c0986b00204c098d90020ac0081300604c0a86b00204409891002004098010020040d80102600400807026074018130020440080100206c00813026104008010060040181302a33c0081100206c0081b0020040381f00600c098010220044280105e01c0c8010260340680310e0040f80302601c1485700600c0a80303600c0181303620c0181500600c032bf00600c0981b05a00c0180302600c0a81508200c0180700601c0a81655a00c0980702a00c0981457a00c0980302600c0180850a00c0381500604c0381500604c0126300604c0383700605401813028ae91f80300e08c0183700e7d40182b00e0540120b00e0540483cfd204c092b902604c0986b024adc6681256a04c0a8270262440981305604c2181302a1ac3c9770261ac0986b03a0ac1e283026054358130e60a93782b082109268130d48f41584304e0a90a8150d60a8fd4fd0020040e8010020040880103a0040080103a0040980300200c0e801036004008010220040e81d0820040981d0060040181d0625ec0081b002044008110020040081d00204c0428100200c0e801036004158010220040e81112e0040981d08200c1d80103a11c008030560041d80302a01c2180303a0542780103604c3980303a0042e82b00204c0081300200409801002004088010260040080300200c0980102200409801026004098130d60040881305a0195980102600c098151ba0040881305a00400801022004098130820040981d0060040181302a22400811002044008110020040327f00200c098010220041580102200c2e80102611c008030560040c8030260042e82b02a0540a879028ac53d81455e0540b2ad02a3640b8145560544481509e0c4218344f60540b87902a13c0b8150869e42186b07a5e40a87902a1ac3c84047610c1e9db0865e40b84302e1e42120902e0d27e = true := by decide +kernel
theorem c72 : R 72 8 0x40e81d2120740e8366120d98381d06207c1884f03a0b40e81d06e0a98283703a0c41e83109e0741683703a0dc0e86b068c0c0e83109e074168891e60ac0e86b0863ac188890561cc1a8890f20dc1b88f1120d0ba888aaa004098130020040081100204c00801006004018130020440080100204400813026104008010060040181302a13c0081100204c008130020440982d00204c09301002074008130060540081300604c0a84f00204409873002044008110020040329700200c098010220046280102200c0c80102684c008031960040c803026004cc81500204c008130020440986b00204c098410020ac00813004bfc0081300604c0a2fd0020440989100204c0980100200408801026004008025a6004018130020440081300204c008110260b4008130261040081d00204c0181500204c0181302a13c0081102608c008110020440080100ca54008030260040880104a004088030320040980d00200c1280103200c0980110e41c098130263240986c5721b4128125f604c0a2f85ecbd40982302604c0982d024b89708125a8b440981509e04cdc81305a04c1681d048a814981302a13c0982d0489a4128904a23240986c4920941482304a44c0a82241c81ac08010260040980102204c1680102204c1680119a004098065e6004098030260542780102204c1680100204c00813026004088010260040080300200c0980102200400801022004098130820040080300200c0981509e00408801022004088010020194f80100604c00811002474008110060640081316e0040187500206401813000814158010260040981257200409801026004098cc5e2004098065de004098030260542780100204c00813002004098130d60040080259a00401813002044098730020040081300204c092b70020040180100604c0a8390020440081300204c0080100ca4400803026004088004e20012c80249e0040924700200c1180043600c098004060540982d024bb42086d0260b40982c5d4ba4a52e70260b1728690263640a86b09e04c092e30261ac092df024b396581302a1ac0986b02604c0e81302a04c0a2b10260715329c51e04c0a8124888b1122204320510653f00200170801002004088005be00409813006004018370020e400801002044008f119a1040080100207400813198b74018010060dd3d9ef0026640081100204400801002074002da534a340080306e0040c80119a3e4a58010220040e81112e004668cc5b200c3480133e84c0022b0063a40083b19885c012413e210c018373ea3740099f0261cc0182300225462 = true := by decide +kernel
theorem c80 : R 80 8 0x4028050c60140280503601408805008cf4028050020140280500a0440281100a0141780500a004028050220140d80500a0140280c6760140282f05e2440281b01a07c0281100a0bc1780501a0940280d01a0bc1c85105608c15849054ce4158410545702184acba024048210120240733701e0240780901e5940481f01e0d4048750120240784666a03c0480f01203c1a80907a03c1a80907a03c0480f01203c1a89e666024078350120f4078350120f42396501203c2380f06a1199884665e0241e80f0620c40783506801c0783506a2234f9c903ccb41e874654ca47881e64e07c1a8230ea0b41e83d068c919183507a0d41e83509e0f41683507a0d41e834640c798e83d06a13c1e8c11e238c1e8351d4c6c3583d1820d41a88f1120d01c8e306a2244452900a0140286300a014028046320140281100a0144380501202c0280500a014028050220140280100a0140280500a044028046220140280500a0bc028010020e400839002204008490008b40030900211020036a520140281900a0140280500a0140880100e01402805008c4c0280500a0140c80100e01402805076014028050360244280500a21402805008c5c0c31500231c0081d0120dc288372da0dcb722b56e0d9838372da2501a55500a0143180500a01402805022014088046260140080b00a0140282f00a044028050020340280500a0441789100a0440280505e0318780500a0bc0281100a0141780101a0341782504e1941582705616c15841054c141584407c0c2d68090121540731101e0c40481501e2140480f01203c0480f018c3c078310120540780901e024078090420318680902a0340481f01e0340780d01e0841080f01e0841c85113e2011486913cc0c4f84513c0f44f848a7e0140286300a0140280500a0440281100a214028010160140280500a0bc0281100a0441789100a0140080d00a0140281100a0440280505e0318680500a0141781b0020341780505e0141781905a0041280d10e034128050721441588105635415227054c2c1584407612b4f = true := by decide +kernel
theorem c88 : R 88 8 0x20040081d0020040080100200401807002004008006da0040080300200c0980102207416801002004008090ae0040181300206c00875002024008030260044281d2760240081d06214418823062121208690605ac4a84b06208acb80701626c0580100a01c0380d01a1d40380901a0040481300a0340880d01a02c0680d01a0340680101a04c0280d022034063570020140680100a014008390a211c1184704611c24847082118b4847096119925286ea029b980d07e031b889b014dbc058b66da02c0880d01a031b580d01a0340681301a0440680d01a034063666c0d540680d0260341780c6920340680d01a04c0682f01a0bc128270ca09c138270b48f4201782cc11c3033464565c0380706601c0f8070de021b480900e0240380900e01c0f80703e0240636701201c0480703e0240380904201c0f80904201c0f80904201c0d81f01a1d40380901a024068090120640e80901207c0f8ed0721441a82306a5491c8690685941a84b068c83188090121540736501e024073630120cc0780901e15c0481501e031b080f01203c1080903e03c0482101e05c0481501a15c0480f0420343a80f01a03c0b80c67603c1082101e03c1080f02e03c108390a227c402370d2278b189e08a27c2489e63d8143a8326bcd71ad857066081ac8b3066081ab35504207c1081e6a60840f85668e07c10351040d04108212120841034f0724f4118c246a1a0bb1610462e99931c7ea1fc0534d01a1fc0634b01a1fc4c80b16a1d40580d01a0340634901a0343a80d01a0340680d01a0340680d0ea159a380d01a0341780d01a0340682f052034068ef10e0340682f0ea2441c8512ca204b28484648c4b234512a12cb28e2b8602c0380a6860040280701a0340080500e01c0680c6820040280d01a1d40380901a034068290120340481d0020041c85108e2042384908ccfc2384108c57c2384b08ccc21b = true := by decide +kernel
theorem c96 : R 96 8 0x200c028a300200c0281b0060140280100600c008050060440180302a0040380300a00c0038900200c0180300a31c0080d00e1440382300e1240338300e1043d84500c1c4038228c600c018a30060540184d00600c3e80300e00c038030060540182900600c1480700601c018070060a406829108e1c0181501a0340381502a01c0180d0ea0340380d0520e42883d0460f1c083d0823c42283c0de0f424555022044d6811022044088d1020e240881102204408891036044098110220441782f050e1c0882f05e0a40887510e0e42886b0461ac2486b0823747106d094f7c0981270a04c09813026254093830260542781307204c098130261ac0e81302a04c0a84f0261cc098130560ac1e3810260542781305a1ac7982b0560f43588f02604c398c112a2540a86b05623c358f307892c3553f00e01c0480e6e60240380900e0240e80702201c038086f20240380906e01c0481d00e0440480701201c048330a8d7c0380902601c0d80a69a01c0480b01204c058630120640e82118608cd5821090924648202e60842582065965c0480d01a0040280d01201c0481f00201404807012039ae80100a0340080501201c048070020240980500e0a40280101e144078c301e1242386901e08c0717101e12c0732a89a019bf80a6e601c0337d0e21d403809014dec0487500a02c0837901a03406377002011b8801008da1b235b002011a580d002011a133d00a0041c83907229411881046121232442f45b82484a66cca2738090020d9bb80700200c01801030dbc0380900e0240f8030020240736301201c0180113231c0489b00e004028030120240481d0060240e8070120540785101e204078484861a40716d01e12c0782301cc9a89 = true := by decide +kernel
theorem c104 : R 104 8 0x100a0143180500a011d580500a014028050020140280500a0140280505e0140282f0020140280505e0140280500a031d4805018e9c0280100a004063a507214415823056354159af05494c153a20e66c27e81d03a4240e81d06ce81cf83703a0c40f8311120741681d03a0dc1539d06e0741882b06213c0e82d06e0741b81d068e6c0e83109e0746082b35e1ac0e8430560acec88906a0dc4483711e2241888906a1e289801002004003930020040380300604c0081102a0b4008010020040080100e05c01803026004088010020040080702e00c01813002044008010060440980900200c098010320541681704605c1c8170909446418b13a05c258167216b400801000e4c00801002001cc80100e00c008010020040380100604c028010020140081100e0040280100a00400805002044018390060e4018810063540124f0061140384b004e3a3c801002004008050020040080104a004028010320040080f00201400801002001cb805002004008050020640480300200c09805000e5401851006204018490061a40118900608c0784b004e325d801000e4c008010020040080100e00c0181300204400801002004018030020040080100e07c018030260040880100209401811026034008030260041782512209c3284304e10c6a84249a10c2283d0c2109c552902a051c882b02a0a9c738d04a05c0a81709e0941682b0560ac1538b0560ac2181508613c559770560b41582b0560ac0b8ab02a10c2782b05a0ac158430861cc3c8420d623c1a82b086224478f305625c0b86b0d54fc0280500a0440281100a0140880500a00c0280500a0140881105a0140880500a01402803146014028110220b40281100a0140280500628c0280502218cd68050220140280302204c0580b02608c09839026124093850261b41289d46a60aec = true := by decide +kernel
theorem c112 : R 112 8 0x45f80b15a0345780c7c22640c80b0222644380b13202c0680d01a031ef80d0220340880d01a0340680d01a0340e8b32120340880d018f740688501a0341780d022034063a501a0a40680d10e0bc4880d0320347788701a0e42889510208c2426b082251ed89508a2503f69f196091ec82b0ea0a9eb8e91ba091ea88729a13c128910560ac1582a7a60ac1584305610c279db2ee0ac3982b0560ac153d079cf341584309e0ac1682b054e8c3984305610c4486b2c8d14158431ba88c4a8790564daaa80500a06c0d88300a0140280505cf24028050220040280500a0140880502206c16805008efc028050020140281100a06c0280500a014033bb00a014088050322149d8050320140d80103a014088047560140080500e0140d81d0a20741181d0920741125b0d2070cb07d095ad40280500a18c0280500a0144280500a0440280510a011e580500a01402804792014028050020140280500a011de80500a014023b876601402805002014028010720041c801046004248007420012c8003281ec2553f00a011e380500a011e281b276014023c3022011e080500a0143180505e0140282f05e014028050020940280500a0140280500a0040280500a0140280c76e0140680501a014178b11620ac5882b0460ac2482a73e0a8c907909565c028050c60140280477e01408805008ef4028050020140280500a0440281100a0bc0280100a0140880505e0140280500a031da805018ec40281100a0bc1780104a0140680505e09c3282b04e0ac2d82a73a0ac2082a3201dc3059700e01c1980677601c0a808770edc0480701201c0480700e05403815012031da80900e0240380900e07c0481f040ebc0381501205c0381f018ea41480d01a0240680903e0240f80901207c1c85106a08c1a39a4ae1a41a18f0681d41a848bb201c0383300e01c043b301201c0480709a0240e80702201c03809018ec40480701201c0d80902601c0880900e0240380903e081d780701204c0381b018e9c0380901a0bc0482501a0bc0480903207c0481f0120640f82d0721441a88106a1212a8690686341a84b068eb34f = true := by decide +kernel
theorem c120 : R 120 8 0x40280500a18c0280500a0146880480e0140280500a0140280500a0040280500a0140880500a011f8805008d2c003e10020e4008a5002204008490009c400845000f584684a89a01408805022044d680502201408805022014088050223449d80502200c0a8050220140281100a04402805022014028110360140040300a0140280500a044028050020140280500a014013ef00a0140282f0020143f8050260e40983902630c0984902499c6584411612b4f801009014008010020040040300a01400801002001ff80100a004178010020042c80100a0040080100a264008030ea0140389900200c09805001004018510062040184900499401845004f54c984b00608a8980500a18c0280500a0140288500a0140d8050220040280500a0140280100a0140280500a0bc0281b00a044063eb00a0141782f0020140634900a0040980c7be09c3282b04e0ac2d82a4de0ac2282a7a422430529022044d6811022044088d1020ffc088110220440889105e044128110220440d82f050fa40882f05e0940887505e63c2886b31e1ad1c86b08237422087094f7c028050c6011fe80500a0140280500a0140080500a0140280500a0141780500a0bc0080500a0141780d05cfe9fc80500a0140281b00a031fb8050020140080c7ba0e42882b1020ac2282b2ce0a93082a7a02142553f0160343d90f00e00c0080501a034068070060341480100a0341780d01a0340680c7ee01c068170060340a80501a0340180100a034068750020140682f00e03400807026034063f50721442388108e54c2325f08e114233cf08c20c23822bb21f4053f3018fc42c8850160340b87c7de1640580c7da034063eb01a0340681701a0a4423e901a0340680c7ce031d482901a0340680d01a15c2b34701a034063e501a05c0688501a05c063e3072144668804d897466845198f3466081046122f7 = true := by decide +kernel
theorem c128 : R 128 8 0x44e89912c1444888d1122184d03d1021f43d03e0a40f828848fa9da81f05207c143606a8c3c0f41a81e09c3282704ca0c201a10882f0538270b4e740380702e01c0380f00e0240b80702a0240380900e01c0343b0120540b80900e0240381701a0240481700d0e40480701201c0782101e0240781701205c0383101205c038310aa1442a8805021a44f8450aa0e42a0a50aa122c080302a00c0a8030060540180301200c0380300e00c018290060540381502d0dc0181500e05c0181500600a1a80902a05c0380300e00c0a80d00e01c018070060240f80900e0240a81727a05c118170449fc348352c6058518174656b40a8148660c21842f02a05c0a81719e0541882884a05c0a817028f9c0f81705205c148206a60840b82119e0e4288ab0449f43419f08a2a8508ab044ecc0180285a00c0a80285600c0142884e00c0380300e0a40180302a00c1482884a00c0182900e00c0380300e00c1480d10a0340f80702e00c1480d01a01c0b80300e0a40b80c6a20340380d0520e42883d0460f21183c4f06742283c13e0f4cb5ef0120242a80e84203a0f80902a03a0e80902a03c0480f01203c0641b01e0c40481501e05c0481501e024078090420320c80903e031f280903e03c0680f01a03c1082069e03c1080f0420848480f04203c108170721444f8804ee1a44f41713c66c4f09d13e47b2e815029054184128220540b81502e0541882881e05c0a81702a05c0a8ce81a07c0b82902e0a41040b0420e4288ab0449d43440908a2a84d8ab23ce740280500a014318050c60140281b00a044319ad0020140280500a014028d100a0140d8050220020280500a014028050c60140d805022029f980500a18c0880100a029a680500204c058ad04a30c749ab04a1241226904a274123d811e12aec = true := by decide +kernel
theorem c136 : R 136 8 0x47c8f512c2a81502e0540b8148660c23646b02a05a2e81502e051f983302e28c0b42d0a8d7c2a8170a9054118230460e1498c835e270610b7046121d98030060c40182905203c0180700601c0183100600c1480306200c0a83119e01c0180700601c0183101a0240380300e00c0381701207c03817006054038170060540735d01e01c078310661441982307a1a41982235a114190b5066122e180302a00a3c4548951da3a8848e600c0a8068e205a3780309a01c0b80285600c0146d0060a41446900601a2d80300e07c018030051240380300e00c03802860fc1dc3b700e00c03802850d91ad31100d082098390720e41c823044a41471ab08830059823091974048088d603a3480902a0c40780901e024078fc88e03c0480f02e0240a8848ce03c0480f0110bc2c88501203c0b8fc8ca2123180f0fa03a1380f0ae03c4280f01d0740785701e0c40781701d1841185119a089468691986a4668231982c411848c0a00c0a80302a00c1480302a01c0a8168be00c0a80702e00c0a803006054018030120541880700601c018030051140380300e00c0380302a02c0380700601c018090660240380902a05c1c81707205c6128b0d20842281615e05c245ad00e01c0b8368ba01c0345b01e01c0381503a0240381700e01a2180900e0240380902e01c0a8168b2024038170b20240481700e0240b8068ae0240380e6c603c0785701e0840480f02e0240b80902e15428855044a24341a708a1505f8550461542461b006054018150290cc018310050ac04885006054038170060540180302a00c1880301200c0381700601c0a81700600a2080700601c01807006051f680700e00c03803010d64048070120540b83902e0e40b82250e1a0d284502c2b40b822bb200c0a8028aa00a298028a200c018fd00601c018070060344280302a01c0b80305201c0b80305200c2682900d0ec0143500e07c0182900e07c0182901a0340380300e00c0635701a01c068290721441e82307a08c1e8403461141e0a907a352f7 = true := by decide +kernel
theorem c144 : R 144 8 0x200c0a80302a00c0148b01200c0380300e04c0181102a0b4018150060540180301200c0383700601c0980302200c1880302a01c0b80706600c0881501601c0380300e04c018110120cc048070260240c81505a05c1181707205ca92a11920844e81619e05c1165d006054018150060c4018150122140181500e05c0181500600c0a8030060240180700601c0980300600a4480700601c018070060543d80700e00c038030121bc048070120540b83902eae40b82253e1a0dc84502c3340b822b0200c0180291600c0181500600c0a80321d2540180300e0540180100e04c0280302200c0180305200c0180300e0040381300a00c018030020140181100600c0348300a00c0680100a00c083690020140181100e0e40383900e08c0395300ca70db84500c32c03822ce60240480900600c00805012022438070060240a80100a0240c80f01203c0480701e05c038089260140490f00d2440448f002014048090020140481901200c008070260240448d01e1440782301e5494d86901c6d40782301c32407822b8600c0148b0060a40148900600a4380300e00c03813006044018290060a40680300e00c03813006044148910060a40182900e07c064810060441480d01a01c0180702600c0880c6ce0340381301a0bc1489104e1941e82707a5c41e8403661141e0c707a09b2380700e0cc0348500e0540448301201c0480701201c0381500e0540480c9020240380900e0240381f01a0a40381f01207c1034f00e054063f700e0240680901a0240f80903e0240980903e0e4288351020d53e2990d20d0d883418a0d48f5d90060540a8030060240180700601c0180300514c0380300e00c0380302a00c188028fe01c0b80302a01c0b80302a01c0b80302a1f40380700601c018090ea0240380902a05c2881704605c112970d23c42281617605c2456b0060a4014550120840181500e05c0181500e05c018150060540a8030060240180706e00c038030060c40145100e05c0181500e05c0181500e05c0181501601c0380300e00c0483301201c0481502e08c0b83902e0894a8690421140b0b902e12302 = true := by decide +kernel
theorem c152 : R 152 8 0x100a0140880500a014088050220140281100a0140080500a0140281100a0440889100a0440281100a0140880100a014088050220140280500a00a1c80500a0bc0281b0020940281100a06c028010260140680502614409823026354094ab026104158441b612b2e8030060540180300600c0480300e00c038130060440180300600a5380900601c0181100e04c0181100600c0380700e0540b43700601c098030220340380700601c098030220240481101207c0481902e1440b88102e8c95986906a58c0b84b02d2a30d80500a0440281100a0440280500a01402805002014028110222440281100a0140281105e0140080500a0440281100a0440880502200a538050220140280500a00a1a80500a0140080501a0140985102663c0998f0268e4098410565886c84abde0140281b03670402805036014024a500a0140880100a0140880502206c1680500a014024a300a0140080500a0440281b00a044028b900a0640281b0020740281100a0140280500d214028047fa0140080500e0140d81d0a20741181d046074242a90d2070e10d7095a240280500a18c028051720140281100a014028051a60140380500a014024a500a014028050020140280500a014024a093601402804906014028050020e4008390022040096700259c002a70007006a84a9fa0140286300928c0281100a0140280500a0140080500a0440281100a0140282f00a004028050220141780d05d27a4c8050220140280503206c0648100a014178050020140680505e09c3282b04e0acdd82b3760ac2082a37c34c305ad00e01c1980700e0225080900e0240c80709a0240e80702201c0380901927c048070120640381b01204c0381101201c0481700e0240f82069e01c0d80902a08467807036031fd8070120940682f0120940682f01207c0481903e0240f80903207c168390a20d4408352cca943483437a0d068834939d3c0d81b38206c0d8189360640d81d09a06c0d81905d2640c81b03a06c0c81b03220c0d81e69e06c173f90360941781f0323b41c85111208c449665461a4441ba92e12a10 = true := by decide +kernel
theorem c160 : R 160 8 0x100a0126580500a014028050220440080500a0140288500a0140d8050222126480100a0140280500a0140d80498d21a2380500a214028050360144288498a0040289b008c4c0036d11a0941386519a09c1385b19a104661cb19a09875860bb201408805022014088050220140880502200a618050220140281100a0140280500a0440880100a0140280500a0040280500a0140280288a01402805002014058050260e40983902609c0985b026104128441d21829f8010013025f4bd002004008009760040080302206c008010020040380300604c008109712dc008010020040344300200c098010220040080700600c09801020dbc008026da004178270ca09c138270b4ad4201c908839c3082704d6b40281100a044028110222440281100a0440281100a0bc0281100a0140880500a0140280500a00c0881b00a014028050060140280500a0140184d0020140280300a02c0581307204d5d81304e04c2d81308071c228294d55ac028050c60140280500a0144280500a06c028110020140280500a0441780100a0140280500a0bc0281b00a0440643f00a0140282f00a0bc028110020140636b00a0040980c96a09c3282b04e0ac2d82b0820ac2282a96438c3059700a0440281100a0140880500a0140280500a00402805022014088029620140880500a0140882f0020140280500a0140143d00a0140280100a034028130ca04c1381304e04c2d8130820ace50e10c139c0080095e004008010020040080700600c098010220040080100200c088290020040080100e07c018030260040880100200c018110060940081101a004018130020bc1386508609c218d50861042184507a184214acaaa0140281b00a0140280500a0140281b00a0440080500a014028050360040280500a01402805036014088068760140280500a06c028110020140680500204c0182503a1940e82703a16c0e8410561140e8261ba1829f = true := by decide +kernel
theorem c168 : R 168 8 0x100a0140880500a0140280500a0040280500a0140280100a01408805022014088050220140d805022004098050220140280500a00a2980500a014008051360140986502609c0982702616c098411e21107d860a520140881105a014088109a2014088050220140881100a0440282f00a044004df00a044028110220140880500a0140280500a0026d80500a0440281100a18c028110020540281100a014028050051440280500a0040280b00a04c1181307204c1181309204c208250883e4256b5002004024dd002004024db00201402801002004008070060040181300a004088010020040080100200c0180100604c0280102201c00805002014008050061440182300608c018490061040184500e12c01822a520140881100a014028050220140280100a0140280500a004028050220140880502201408805036014088010260140880500a0140280289e01402805002011ba8050261940982702609c0985b026100e98441ea1829f805022014088050220bc4880502200a6c8050220140881100a0140280500a014004bf00a0140880502201431805022002578050220140280500a00a2680500a01400805016014098270260e40982702616c0984104a11079860b2e044088629ae0426a81102204408810996042604bd0220440881b0c522a258110c6189c98106e618c1382704e0e41385a5721b0e889c1e2181c3805022014088050220140880510a014088029a60140880500a044028110220140280500a0040280500a0140280100a0140280500a00a4480500a0140080507e0140982702609c0982702609c0984039e11077860a7e0140880502204268805022014088050222126780502200a66805022014088050220140880500a0440880500a0025d80500a014028050020140280500a0140144900a014023bd002011b88050260e40983902609c0985b024ad8e68441da182f7 = true := by decide +kernel
theorem c176 : R 176 8 0x1002002784dc97a004008009de00403803036004008010012ec0080100600c018009d60040080100201a2d80100604c008010020940380300604c0037700200c008bd17a2f49f8bd348b31651d9088424818bd1794fc0080103a06276801002004004eb00200401811032004008010012e40080100600c008010020040381700200c098010220040080700600c098010220240080303a0040c8310a20c411831090b246483113a05c258310455ac0881105a044088110220640881d022044088110212dc0c81103a0440881103606c0a4590220bc0d82502207c0c84f0a213c1184f090b1c6488913841c253df0020027480100200273801002014018010020025c8010020140081100200400807002014008009ca0040380300201c00803026004028030a200c1180309200a7180258a00c2280709600c114bb00a0140880500a014088050220140880500a0140080500a0140281100a044084b700a0140880500a004028050220140880500a0440280500515c028050223449d80502200c0a8050220140281b00604c0289b00a04c2881304604c248129c2049611d70884142567300a0440281100a0140280502201402803022014028110220b40281100a0440281100a0640281100a0140280500a014018110320140280500a00c0a80100a0140180500e01c098230260e409839026124098c90662740a982b02014028050220140280500a014028050220140280500a0140280500a0140281100a014008050220140280500a00c0080500a00c0280700e04c258133c604c1181309204d5f83d57a054114a500a0440281100a0441789100a0440181500a0440281100a0440280500a01402805001374028050220140880502201408805036014088010260140880500a014028028aa014028050020140580502608c0983902608c09849026104128441fa12b02 = true := by decide +kernel
theorem c184 : R 184 8 0x100a0140d805036014088050360140280500a0140080500a0440281100a0140280498e0140280100a014088050360140c80503601a85805022014028050360140349300a01469805002014038050360742881d0460741181d044b6c3481c3c04442561b00a0128480500a0140d8050220140c80478a0140280100a01402805022014088849920140c8051722126280500a004028050220140d8050320140d8050092423280500a2146893b00a06c4650700a044028851a20140d80072e0144289b008c5c1c85119a08c11849199414662d91987788784ae7206c0d50303606c0c3c503206c0e93103606c0c8b8a020640d81d0360640d81903523a3181b1a24ec0d4ff10a1d40c3151621446e8230461227e4fb1b87708684a81600c0181500600c0180301200c0380302201c0e80302200c0180300530c0380300e00c0880702600c0880300601c0380702a05a2f80300e04c0181101a01c0380302201c0e8030220240481101207c0481902e1440b88102e1216b86906a1140b84b02d3e323801002004004c1002004018030020740081d0020dc004f30020dc008190060440c8010020040080702e004018130020440080100e00c01813002044048010060740081906208c18a7f0621216a8c90622740b84b06208ab580500a014024dd00a014028050360140c8050320141b8049b60141d8050320041b80503200c0c83700a0640280500a0140083700a00c0080500a004028030020040280300a0dcf18370460dc242d30d20dc228374620c53f5810320641b4f697a0ec0c83b0320dc0e83b0320da2e8190620720281902e28c184e906e0ec1883b04608c118485a2320ed89c21612c1192a6e200400800982004008010013d400807006004008009e60040080100200400805006004008050020440380100a004008050020140183900678c01823006124012cf0061140384b00608a47 = true := by decide +kernel
theorem c192 : R 192 8 0x40281100a0440852100a0440281100544c0281100a0140880502201402811022014028009de0140280500a0140880500a0440080500a014028050051d40280500947c00804a3946c098390260e409823026124092e8a321109084ab5a0440850d022044088111a20427a8110220440881099e06c0893b0260440881103634a4a4730223444293a7320443a8870721446e823046121782e71ba1108f84a81600c01802a2e00c01802a2944c018050060440180300600c0380500201a7380500601400805006044018068e2004023c100a0040237b00a01c1c80707201c40807092019721ed08a01c25806a213440180302a00c01803006024018070060440381d0060440180300600a6680700601c0181100e04c0181102a0b40180300e01c0381502d1bc0180702600c0840679601c0181100e09401811012024048750120640b85102e2040b8485de1a0f584502e12c0b50ecba014088050220426880500a014088050220140280100a01408805022014088d0a1a0140880302a0140880502201402811022014028009e60140280500a0140146d00a01402863002011bc80502608c098390260e409849024b88f389c23212af780500a014024cb00a0140080500a06402805076014028110220041b80500a0140280500a06c0281b0111ac028051a20140281b0094240c503002014048050320040e80903a0dc118375020dc242e11920d8f283704445c2558100a014024cb00a014028051a20140480500a0140280500a0140080500a0140281100a0123480500a0140280478a014008010020e4009cd00208c00849000b7c001e30020888a84a8f20440882d022044088110320440e811022044088109920640881d0220440881b0360523381105e06c1281103e0642785109e08c278485ba32444a10226129ef = true := by decide +kernel
theorem c200 : R 200 8 0x8050220140880500a0440280500a0440280500a004028050220140881112201408805022014688050220040a805022014028050220140880500a0040280500a014028028fe014028050c60040289b00a04c2881323604c118131aa049808f10884bc256310020040e8010020040080100200c0181100607400811002004008009be004008030060440a8030260040881d05a0040080100201c0b80100604c008110020040380300604c008110120040181d00206418851062204188485fe1a41884502e12c1852ec6201402805022044028050020140280500a014088050220140880500a0041b80500a0140281100a044028050051f40280500a004028050360140d8010260140880900a04cf081307204c2481319204a968371384b42555500a0440281100a044319ad00a0440181500a0440281100a0440281102201431805022002958050220140280500a014028009ee0140280500a0140147b00a0140280100a03c0281304604c1181307204c248130da19c4e12b09565c008010020029580100200c08815002004008010020040183b0060440181d0753b4008110020040080100e05c008030260040880100201c018030260040880900200c0e8010320c5608310720c4242fb1920c44e8170960c29459700600c0a80302a00c0180301200c0380302201c0e80302200c0180300534c0380300e00c038130060440a82d00600c0380700e05c0181100e0540b8cf0060448780700e0540180702600c088090ea0240481d0120640b85102e08c0b9525e61a0f984502c49c0b822d12014028050220140180500a0440281100a0429352100a0440151700a0440281100a0140881100a014004f100a0140280500a00a3c80500a011e3801008dfc0281304e04c1c81307204c2d8125d87c44e1250c14a40280500949c0280500a0140851500a0140280500a0140280500a0040280500a01402805022014028050091dc02805008f0c02805008f11be8046f54940083900229400881002124002eb0007bc0052224612a94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))))) (appendSafe (appendSafe (appendSafe (cs c104) (appendSafe (cs c112) (cs c120))) (appendSafe (cs c128) (appendSafe (cs c136) (cs c144)))) (appendSafe (appendSafe (cs c152) (appendSafe (cs c160) (cs c168))) (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (cs c200))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 8 0x40d81b1da06c0d81a1d606c168181d039c0c81b03a0a40d81b0360b40d82d032170728190360742e81b05a06c608190360640d83c1c606c1e0e10360b42e0df0e60ac2e83d0323041c85121a08c868492183703a8692181280984ab5a0540a0db056054150d81ae0940b81508613c0a82d0560ac1582a1aa0ac1584302a10c2782b05a1e47982b0560ac158171560542184f0560b41582b0861cc3c83505610c2782b11e1e4798390a249c409271a81cc3404908a49c259261a5764088101a20440881105a044488110223ac080cf0220440881105a044398110221cc0d8110260440882d0e63cc0882d0220442e85d0843340885d0e64d86581105a1742e8430e61e4758eb0721448382320e124830c920e1002384402260aec9c903c31c1e87418830c7881e18207cb20bf03e0b41e83d0682f05d83507a0d41e83509e0f41683507a0d41e8341702d85a83d06a13c1e8c11e02cc1e8351d60d4270b015e0d44788907214411881046120388680841000584a1582aae181903244c0c8190742a41d8970320b41d0a70320dc0f8190320ec2e0a507625c0c82d0760641b83d0760641d8972b68bc0c82d076064608341460642e0a10320b42e8191820ac7583511e2241c851316204c58480de1a4c509f31611004006bdc2704d09920c25c838681282484808e118228448230d60e48390720e5248384010e1004208327241c9c9341020e48382320e524839492181f83e07b20e4e49a9072901e03b0750d01cc349070801c03706d0441a834939044198325ad4d22203190c0c01782e9a60b6224220580ae5d4118dd0724348698a0a814cc584521a58cba90d2ea0e486823316434c5a2d2181402704d21a5d49a90d41669c2290c0941202397408aaac1104208262c229750440f81e56a0740e01b9380680c81802e0580ac2587930649c110290724e49c97404c0901102124e99c9c94924e4d49c9492ea4e49301f24c0700d019272524938232725200b95002804c9384a0226080700d2720880584a0100180200200208ad6 = true := by decide +kernel
theorem c8 : R 8 8 0x2044168102c2040af8102ba044088110226640815b0220441681105a1749b81105a0ac3c8110e6044398110e6044488730345040813b0261ac088730220440d85d0844440885d0ba0ac080bd0ba0e42890704641c119071aa41c2005508809c256042b0558aa8722a61c8a814e298528a48730e4518a21430e61cc398c0268498878721f03906a8721742941386504e09c1385a10e1002984404a181ce81b03620c0d81b03606c1d81b03220c0d82d06e06c0d81b036068a081905a20c0e81903606c0c81903220c0d82d02c4340d85d0320644181a27e0ac0d835076074278311125ec2897b1025ec240850d262c2297b07008c255810220b40882d02204416811022044088190220740881105a044168110e60441681427a044168110220440813b0320b44181d0220440881b036050858110ba06c1581107a0642793d09e08c2782309e8c84186921a58810a30b0206c0d8ed0344e40d82d03606c0c13703206c0e8290360b40d82d03606c0c85c26a0640d81d0361743981b1820f46013226206c16819036064418830784940d85c1ea06c1585d07a064608390a24344090d2ce434b307f0d24302801f0957640a81425e0543c81425a0c09512902a05c0a81709e054168150f20543c83108449c0b81502e0540b84f02a0b43c8f306266c0a87902e2ac1e12502a0b43c0f307a05c2181709e10c398341720d40b84f06a23c3c8f30721449382324e5483e86809e1149301d24e08b441222404788e11a2304588a8cf15444ccd11021c430858ab0f22ac3c1081e038c550cd1544185b0b41462a882103072144118220f61a026844034064118487be344171010ba2e42e0ff22a4dc1785d1063407e0fb10e1742e85d0b83e42e85d0ba20c2e87326c3dc1585d0ba1742e85c1ea1744185d0583c87885d0b837c3982b0ba3c05985d05613c4a0ef072144d38810461203c07734e114d30ec02a12af7 = true := by decide +kernel
theorem c16 : R 16 8 0x41682c334660aa91305865c1682d05a258c31850585d8b916512e0b4418ec25c47c161011d8368680c722608c1182307208c2409919018c4e037094ecc0882d0220b4088970220b40c9370220b40a1950220b40881105a0441682d0220440c81103a04408811022040a981b02204c0881102206c0d81425a0445c81b02a0443a81909e0e42783909e08c2782212e1a03084406a12ac081102225c088110221cc3983b0220dc088110220440887302225c0882d12e3cc0d8110260440881102225c0882d0360641811d0221740c82b02206c4181918204c278110d43141d9250a24941192509241c3492504417c220330956b40882d020648b01550220b40882c32063c9b18d0220b0c51890222440881030e044398110221cc391830205c0b7811022044088102a206c088130220440881a26c4a88d8101fc3a0730d9020308548390720e41c82304608c240941241742203109586c0c81830a0640c83a3060641689706e21c0c819076660a783b0320ec4181905a4d8c08370320ec0c83b0320ec418182fc4a08c81922a4dc0c83b106678be9362f435c758f107429c1b0bf12a2241185134e08c118481221a4d305b34e0881784ac0a0441681105a0441681105a0443981105a050bc81105a0440882d022044088110320b44b81d022044088110205340d8110260440881103606c0a1170360bc0d82502207c0c84f07213c1c84f18613c2408f0d22242202d0956040e81c2ec5d0b981d03a0d8b816f06e0740a1631060740e8362b452c1b81d0620541884f03a0b0b616b06e0741b81d02c4540e83109e074160fb03a0586783109c5a0b30c106e0c05f83711e08c2882304608c2408d0d01642202b09608c115ef0220b40882d022364168f30220b4088730222440f88f0220b4088102ca0440881102221c088142c620c08811022040a481b02204c0881102206c1481519e04c4382902a0440f81f0f20e41c8390f208c3c8481161a02b8450f260ad6 = true := by decide +kernel
theorem c24 : R 24 2 0x81105a0b4088110220440c81103a04408811022040af81b02204c0881105a0441681112e040cf81b1060441681309e0443581102206c0d8142460446881b02a044e481909e1442782309e08c2784813a1a53484407612ab581105a044168110e6040b081911e0441681c33a0441681105a0b4088110220440c8110385d40881105a0441681112e040ae81b1060441681309e0441681102206c0d8142420441781b02a0440f81909e08c2783909e08c278481361a44484407212b0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0xc81802f2900b01502804c090110212925251601e0380680c9352928b4a4a6602c050099480200380600a01001c1c85104608c1184800a1a001844002129ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 12]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17242012787963546176 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127599__k13

open PEqualNP.Outside.V_meta_127599__k13 in
theorem PEqualNP.Outside.V_meta_127599__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17242012787963546176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17242012787963546176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,h,by change u ≤ 3; omega,run⟩
  · apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
