import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127425__k13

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
def target : Nat := 18446613011357469647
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
def sparseTarget : Nat := 0xffff88ccab0f8bcf3fffe2332ac3e2f3cffff88ccab0f8bcf00000000000000000ffff88ccab0f8bcf3fffe2332ac3e2f3cffff88ccab0f8bcf0000000000000000000000000000000003fffe2332ac3e2f3cffff88ccab0f8bcf0000000000000000000000000000000003fffe2332ac3e2f3cffff88ccab0f8bcf00000000000000000ffff88ccab0f8bcf00000000000000000ffff88ccab0f8bcf00000000000000000ffff88ccab0f8bcf0000000000000000000000000000000003fffe2332ac3e2f3cffff88ccab0f8bcf3fffe2332ac3e2f3cffff88ccab0f8bcf00000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff88ccab0f8bcf3fffe2332ac3e2f3cffff88ccab0f8bcf00000000000000000ffff88ccab0f8bcf0000000000000000000000000000000000000000000000000000000000000000003fffe2332ac3e2f3cffff88ccab0f8bcf000000000000000000000000000000000000000000000000000000000000000000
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
def pairTargets : Nat := 0x1dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f0743000001dccd53c1d0c0ffff88ccab0f8bcf3fffe2332ac3e2f3cffff88ccab0f8bcf00001dccd53c1d0c0ffff88ccab0f8bcf3fffe2332ac3e2f3cffff88ccab0f8bcf00001dccd53c1d0c00000773354f074303fffe2332ac3e2f3cffff88ccab0f8bcf00001dccd53c1d0c00000773354f074303fffe2332ac3e2f3cffff88ccab0f8bcf00001dccd53c1d0c0ffff88ccab0f8bcf00001dccd53c1d0c0ffff88ccab0f8bcf00001dccd53c1d0c0ffff88ccab0f8bcf00001dccd53c1d0c00000773354f074303fffe2332ac3e2f3cffff88ccab0f8bcf3fffe2332ac3e2f3cffff88ccab0f8bcf00001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f0743000001dccd53c1d0c0ffff88ccab0f8bcf3fffe2332ac3e2f3cffff88ccab0f8bcf00001dccd53c1d0c0ffff88ccab0f8bcf00001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f074303fffe2332ac3e2f3cffff88ccab0f8bcf00001dccd53c1d0c00000773354f0743000001dccd53c1d0c00000773354f07430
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
def rootClique : List Nat := [14757395258967641292,18374966859414961920,18446462603027742720,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [32, 34, 42, 58, 62, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [32, 34, 42, 58, 62, 63] = 2 := by decide +kernel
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
def book : Codebook := ⟨[], #[0xb,0x13,0x43,0x23,0x83,0x103,0x7,0x203,0xe18400,0x183,0xc3,0x53,0x63,0x2b,0x33,0x4b,0x93,0x8b,0x10b,0xa3,0x1618400,0x303,0x113,0x1a49618,0x1b,0x143,0x1574c20,0xc20a08,0x27,0x47,0x171c504,0x17,0x213,0x123,0x107,0x2a8a000,0xd2ca08,0x87,0x24d1440,0xd3,0xd75440,0x292ca08,0x283,0x1608a20,0x223,0x403,0x243,0x20b,0xcb,0x6b,0x1c3,0x193,0xa18400,0x20c1440,0x18b,0xd75c60,0x49,0x1a3,0x73,0xab,0x1c60a08,0x1474d24,0x207,0x45,0x25,0xe3cd24,0x3b,0xc7,0x89,0xa0a000,0x1c61a48,0x1aeaa88,0xe3,0xe1c504,0xa08400,0x2a8a0c0,0xe18d24,0x14b,0x1575c60,0x1c74d24,0x153,0x4020c0,0x187,0x163,0x1c75544,0x402088,0x1efae98,0x1474c20,0xe18440,0x1eeaa88,0x15,0xd3ce18,0x419648,0xf,0xe19440,0x29,0x1c74504,0xd75544,0x383,0x1418400,0xe19648,0x67,0xa7,0x57,0x147,0x5b,0x1649a60,0x2e9a4d0,0x1e7d71c,0x171c400,0x65,0x313,0xc20a0c,0x97,0xb3,0x117,0x1649a20,0x14c2088,0x1618c20,0x127,0x12b,0x1a41418,0x2924d74,0x91,0xa08440,0x151c504,0x85,0xc9,0x2a3,0x4c1440,0xeb,0x171c500,0x1d3,0x1574d24,0x29aea88,0x1c7450c,0x2000418,0x400a08,0x14c0400,0xd2ca00,0x323,0x37,0x109,0x2c3,0x160a820,0x31,0x1a7,0x1475c60,0x1ae8a08,0x1a41474,0x2a88400,0xa0c504,0x1418c20,0xa0a040,0x1c74400,0x1c75440,0xd,0xc5,0x1608a00,0xa0e104,0xa1c504,0x343,0xe18504,0x1618420,0x1608400,0x1718400,0x1608c20,0x2a18400,0x1408a20,0xd24a00,0x1e7d618,0xe3c504,0x24d1464,0xe184c0,0x1ee8e18,0x14c0408,0x51,0x293,0x2a8a020,0xe18424,0x1a49418,0x29aea08,0x8d,0xa228c0,0x24d9648,0xd2ca18,0xa1,0x475c60,0x2a9a4d0,0xce1c60,0x1ae2820,0x1ce0c20,0x2ae9a48,0x20c1464,0x2f,0x69,0x170c504,0xa18d24,0x35,0x1c7,0x1cb,0x1a6d70c,0x1a6d71c,0xa2cd24,0x1574408,0x1a61c74,0x575c60,0x111,0x28e1a40,0x575440,0x19,0xae9a48,0xe1a4d0,0xae9a60,0x5c5544,0x1aeaa98,0x15c4504,0xc22a88,0x156cc20,0x1a00418,0x4c9648,0x16b,0xf3,0x1618504,0x4f,0x160a000,0x2e99608,0xa18440,0xa8a000,0x282ca08,0x1e3,0x133,0x8f,0x1e7d70c,0x1574504,0x1574400,0x575544,0x2104574,0x95,0x4d,0x16dae98,0x1a6c50c,0xd6d544,0xd6da60,0x4c1464,0x2820a08,0x1f,0x24c1440,0x59,0xa8a040,0x2e99618,0x2d,0xdc1440,0xc1]⟩
def extraWords : Array Nat := #[0xaa00aa00aa00aa00,0xfffffffff0f0f0f0,0xcc00cc00cc00cc00,0x3333333333333333,0xffff3333ffff3333,0xffffffffffff0000,0xffff0000f0f00000,0xffffffffcccccccc,0xff00ff00ff00ff,0xffff3333f0f03030,0xf0f0f0f,0xffff0000ffff,0xff33ff33ff33ff33,0xffff000000000000,0xffffff00ffffff00,0xffffffffaa00aa00,0xaaffaaffaaffaaff,0x33333333,0xf0f0f0f0f0f0f0f,0x33ff33ff33ff33ff,0xfcf0fcf0fcf0fcf0,0xff000000ff000000,0xffffffff0000ffff,0xf0f00000f0f00000,0xffffffff,0xff000000ff,0xffffccccffffcccc,0xcccc0000cccc,0xffff0000ffff0f0f,0xffff333300000000,0xffffffffff00ff00,0xffff0000aa000000,0xcccccccccfcfcfcf,0x333300003333,0x30f030f030f030f,0xffffcc00ffffcc00,0xffffaa00aa00aa00,0x3333333330303030,0xf000f000f000f000,0xcccc0000cccc0000,0xaaaaaaaaaa00aa00,0xf0f03030f0f03030,0xffffcc00fcf0cc00,0xfcfcfcfcfcfcfcfc,0xffffaa00ffffaa00,0xff00ffffff00ffff,0xffff0000,0xffff,0xcc00cc00cc00cc,0x303030303030303,0xffff0000ff000000,0xfc00fc00fc00fc00,0xffffffffcc00cc00,0xfcf0cc00fcf0cc00,0xfffffffffcf0fcf0,0x33ff000033ff,0xff000000ff0000,0x33ff030f33ff,0xfff0ff00fff0ff00,0xfffffffff0f00000,0xff00ff00cc00cc00,0xffffbb33aa00aa00,0xcccc0f0fcfcf,0xffaaffaaffaaffaa,0xffff0000ffff3333,0x5555555555555555,0x3333333300000000,0xfffffffffcfcfcfc,0xff00ff00f000f000,0xf3f3f3f3f0f0f0f0,0x3030303,0xfffff3f3f0f0f0f0,0xffff3333f3f33333,0xee00ee00ee00ee00,0xcc88cc88cc88cc88,0xccccccccc0c0c0c0,0xff00ff33ff00ff33,0x30f33ff030f33ff,0xfff0fff0fff0fff0,0xcccccc00cccccc00,0xbb33bb33bb33bb33,0xff00ff00ff33ff33,0xffffff00fff0ff00,0xffff3333ffff3030,0x30f030f,0xffffffff33333333,0x55ff55ff55ff55ff,0xfffffffff000f000,0xffffffffff000000,0xffffccccfcfccccc,0xffffffff00ff00ff,0xff00ff00,0xeeeeeeeeeeeeeeee,0xc0c0c0c0c0c0c0c0,0xffffffffaaaaaaaa,0xcccccccc00000000,0xff00ff0000000000,0xfcfcfcfcf0f0f0f0,0xfff0fff0f0f0f0f0,0xff003300ff003300,0xf00ff000f00ff,0xaaaaaaffaaaaaaff,0xffffffff00ff0000,0xffccffccffccffcc,0x33003300330033,0xffffaaaaaaaaaaaa,0x333333333f3f3f3f,0x5500550055005500,0xf0f0f0f0,0xf000f000f000f,0xfff00000fff00000,0xaaaaaa00aaaaaa00,0xffffff0000000000,0xffff0000cccc0000,0xff00ff00ff000000,0xf3f33333f3f33333,0xffff3333ffff0000,0xffffffffffffcc00,0xffffcc00cc00cc00,0xccc0cc00ccc0cc00,0xffffffff000000ff,0x333333ff333333ff,0xffffff00f0f0f000,0xff00ff00fc00fc00,0xfffffffff0f03030,0xffffbbbbaaaaaaaa,0xaa00aaffaa00aaff,0xcccc0000cccc0c0c,0xffff3333ffff3f3f,0xff000f00ff,0xaaaaaaaa00000000,0xf0f0f0f000000000,0xeecceecceecceecc,0xeeaaeeaaeeaaeeaa,0xccc0ccc0ccc0ccc0,0xffff0000aaaa0000,0xffaaffaaff00ff00,0xcccccccccc00cc00,0xfffff0f0f0f0f0f0,0xffffff00ff00ff00,0xffff000033330000,0xa800a800a800a800,0x1133113311331133,0xffffff33ff00ff00,0xab03ab03ab03ab03,0xffffff00ffffff0f,0xaa0faaffaa0faaff,0xffffffff0f0f0f0f,0xcccccccc,0xcc00cccccc00cccc,0xff00ffff,0xffffffffc0c0c0c0,0xffffffffffffcccc,0xffccff00ffccff00,0xffffffffcccc0000,0xfffffffffff0fff0,0xcccccccccccc0000,0xaa22aa22aa22aa22,0xffffff33ffffff33,0xff33ff3300000000,0xffff0303ffff0303,0xfffffffffc00fc00,0x3f3f3f3f,0xffff0033ffff0033,0xa8a0a8a0a8a0a8a0,0xfcf00000fcf00000,0x3333,0x3300ff003300ff,0xcc000000cc,0xfffffff0f0f0f0f0,0xff00ff00ff0fff0f,0xccccccccccc0ccc0,0xff33ff33f030f030,0xfff3fff3f0f0f0f0,0xff33ff33ff30ff30,0xaa00bb33aa00bb33,0xffff030fffff030f,0x33ff,0xcc00cc00ff33ff33,0xaa00aa22aa00aa22,0x333f33ff333f33ff,0xffff00ff000000ff,0xff0f0f0fff,0xffffff33fff0ff30,0xff003300f0003000,0xaa00bbffaa00bbff,0xffff0000f3f30303,0xffff3333fcf03030,0xcccccc00ccc0cc00,0xaa00aaffaa0faaff,0xffc0ffc0ffc0ffc0,0xcccccccc88888888,0xff00ff00aa00aa00,0xff330000ff330000,0xff333333ff333333,0xff33ff3333333333,0xffff333333333333,0x3f003f003f003f,0x333f333f333f333f,0xffffccccff00cc00,0xfff0fff0fcf0fcf0,0xf000f,0xffffff00fffff000,0xfcfcfcfcfcf0fcf0,0xfff33333fff33333,0xff33ff33f333f333,0xabafabafabafabaf,0xff0fff0fff0fff0f,0xff000000f0,0xf000f030f030f,0xaa00aa00a800a800,0xff33ff33ff3fff3f,0xff00000fff,0x3030303030f030f,0xffffff33f0f0f030,0xaa00aa00ab03ab03,0xab0fbbffab0fbbff]
def p9u3d0 := pageBank extraWords 12 1 8 #[0xff]
def p9u3d1 := pageBank extraWords 11 16 15 #[0xdfe0bbc47f8fff07fe07eccff197e19fc32f84ff09de27dc13f827b42fa]
def p9u3d2 := pageBank extraWords 10 99 24 #[0x809fd0c04f60404e6ac04f61e04f60a04f60204f21a04f60809f50004fd0c42fa0442ea1042fa1e42fa0642fa006cfa,0x94ee1e13ee0613ee0213ea2609ed2609cd0c04fe0404ee1004f60056fe0005fe0604f60204fa000dfe0819fd080cfd,0x1e09de0039fe0609de0209da0031fe0011fa120cfd0c09de0409ce1009deb609de1239de1231de2209da0c13ee1013ee,0x1e0cbe060cfe020cfa002efe001cfe040cae100cbe2e0cbe060cbe020cba5c0cbe181cbe0c09fe0409ee1009fe005bfe,0x619fe0219fa005cfe006dee0095fe1e197e322f7e06197e02197a325c7e326d6e32957e0c0cbe040cee100cfe0017fe,0x40fef001afe0c03ff0403ef0015ef0014fe0c01fb0401eb1001fb0601db0057fa0c197e04196e10197e1e19fe002ffe,0x30fe000bee0012fe]
def p9u3d3 := pageBank extraWords 9 192 33 #[0x20404e88008813c4005009ea000c04fd000202768000017f4000c09ea000204f9000006fe820790ba8300c85f4080642ea0015217500031b3e80008d9d400106cfa,0x504fe80020e7f4081013b2002204f9040f027302028139801580bec180204f2040102710500813c8103409cc340204d2000418fa8602027d4101013ca140809f5,0x560cbe8002867f400105ffa0c0819f502040cfc8006867f40010dbda000012fd04040676800b813f4181019ea04080cf9002e027e8602027f4101013da200809f5,0x260918e6910982724001061fa000405ee000802fb0601813d8100c09cc000a03f6001502730600813e8100409d4200204f2000500fd03008134800081bdc001a01da,0x1409f6860084fa8400427d40c0213ca0c1304f68809827b4784c139a0c2609cd021304e480098c7b4004427d2182609cd101304e6804a02736d84c139a4c1239cd,0x90e7e8008833e4000035fa00120bcd04091ce700338277800b813ba081231ce0c1104ed020882728404413b400b611da00111ced00098c3b4004c35da180613ee,0x33ff060182778100c139c000639de001504e706008276810041394200209da000218f700008c768001823f4000411ea000808fd0204833b4402419fa002e09fd,0x1001065d1700832e818041934085c0cae0096065b2e01832781030395c20181cb6060c0e5b0106072e8002461fa00120bed0009097e820782738016c1fbc000439ee,0x1001067d000b807e8180419b400042eee00004b7b001700f78000839dc00101cf600030e7b0000873e8105c185c202e0c3e040306571701832f80054195c08020caa,0x150cb7010c8bde8180432b43c325c5e000c05f6800604bf400082edc0010177e040f06570601832f8100c19dc002e03fe00150677000a033f43004197408020cea,0x32bed0207865b8006833fa00042f6e000817bf0601865f8100c32dc00062ffe0c010cbd0200865a8400432f400022ffa06010ced000797378006832fa0c322f7e,0xf05f7000106bb8000c61fc00060bee000011f70003053f8000829dc000230fa000105f5000084be8300c03b6080601cb00010a6d000315fe80008afd4001057fa]
def p9u3d4 := pageBank extraWords 8 160 40 #[0x82204e100142204f100182804f500082804e500000a14f500042804d100000405ed00180604f500080604e500000a03f500180204f900080204e900000a01f9000c0204d10000040ded00001a01d9,0x10040809c940040809d100182204f900082204e900202204f100000a11f900001404e610140204e210340204c200080831e500040831d110140809e530040809d110040809c128040809d100182204f1,0x140219f90004082ff918040819d100340219d900000a6ded00000212f900082e046d100c080ce5005c0604f51004080ce9005c0204f91804080cd100b80604d500080a09ed00200a09f530040809d9,0x40442609c9016c2213c900442639c90000000aee000c0830f500080a03e600000a15e600040830f900080a01ea00200a01f2300c0204d2100c0204c200140601d200081a01ca00140619f5000c082ff5,0xce11da00005c11d9000c2630ed00182813ed00000023ed00042630e9300c0213ca00042813c9300c2609cd30042609c940042609c900042631c900182213e900202213e9019c2609cd30442609c9,0x2212f900082e096d00202e097d0008121ced0020121cf50008220ce90020220cf900002e11f90000221cf90000041aed0024720bcd00001297dd00085c09cd0024620bcd0044120bc900082239ca,0xb80c020c9a100c181ca60054181ca61004181caa4004181cb21804181c92003c120bcd0000720bed000c120bcd00004609cd0004120bc900041212d90000620bed00080231ca00002230f90000220be9,0x100c020cca005c0601da0004280cd900005c0bed00005c14dd0000380bed0008061ce600002a1ce60000281cf50008021cea0020021cf2000c021cd2105c060c2e105c020c2a405c020c3a100c020c8a,0x345cdd1804322f5a0068325c5d00002e0b6d00002e127d003c180bad000c180bed00082e036e0000460ced0008280ced00002e14fd0004180be900041812f900082e016a00202e017a300c020c9a,0x340bed00002830fd0000280bed000c0230da000c020bca00180214da00080214ca00180657da00080657ca000834196d0008062f6e0008022f6a0020022f7a300c02195a100c02194a000c022fda]
def p9u3d5 := pageBank extraWords 7 63 46 #[0xa0081388010040831c10000a0202796028040809c1004050881384000080a14e500c010a01344010042804c100005008534400000000aed000020280f94000080a01e900c0300813440100c0204c1000050180744000081a01c9,0x670884f2400000003fed000000500f98000001401ea00601020c344010140601c200a03008674401804082fd10041701811940105c0204698060102033040b80c0204d10000005027b4000080a11e90000802847c400000083fe5,0x10e02fa40100c021cc2000010a073460b80c020c0a80601060720800004620bc9000020b845a4000202e11790000208873a400020221cf1000111c82f24000002297d9000021704724000502630ec00601098c324030042813c9,0x42830d9000010a02f240100c022f4a000170182db400050180bec000020b851b40005c020b690001700849e401804180bc900417018052801004280cc90001700853640000c380be500000118739400008281ce5]
def p9u3d6 := pageBank extraWords 6 22 46 #[0x4010a07304008502630c800000018ff9400000023fe90000a018070a0b80c0204410000005047a400004083fe100004048ff90050040809c10000a0881384000001414e5004050085304000001403e50000005007a4010140601c1,0x170a02db00b80c020b49002140602f200105c021449000140e02f9001804380bc1]
def p9u3d7 := pageBank extraWords 5 8 40 #[0xb804280b480850380bc0000c023fc10810123fc00044083fe00000283fe400280214c100280601c1]
def p9u3d8 := pageBank extraWords 4 1 27 #[0x4283fc0]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 27 16 #[0x16fe0ffe18fe28fe1bfe27fe4ffe03fe68fe01fe01fa40fe5efe2cfe5dfe04fd,0xefe06fe61fe1ffe84fe02fe02ee60fe08fe83fe5ffe]
def p10u2d2 := pageBank extraWords 10 179 25 #[0x56027e8b013f43c09fa3004fd28027e82813f4000bfa4e04fd4f027e81813f40c09ea0204fd01027ca0013f43409fa000dfd,0x22ef70012bf80095bcba01fa0e027e83013f58409fa3e04fd84027e81013f40809dac004fd08027ec1813f57c09fa0843fd,0x8207f0012ff808bddc0098fe005fff2f007e81859fc0044fe02167716063b80069fc0034de4f167716007e80065fa0c5dfe,0x200fd01007a98003f41001fa1000fd07807e86003f45001fa1b00fd16807e80c03f40601da6800fd42807e81881fc0440ee,0xaff0a80fb8002bdc0086fe06347f011a3b800d3fa0c01fe0200f704007f97c03f40010fe0300ef07007e81803f4c201fa,0xe01ff0300ff87c07bc0403fe0201f70400ff8d407fc0035fe1601ef0780ff86007fc5003fe1b01fb1200ff80049fc4e03de,0x1b077f0306ff87c37fc041bee080dfb0d85bf80045fa0c27fe0213f700163f8204ffc0c4ffe0227f7001bff8010ffc006efd,0xf307f0403ff97c1ffc0050fe0f387d0786bf40035fa0418ee001e7f04063f80077fc0428ee08147f0026ff80135fc0099fe,0x44ef00223f80183fc00c0fe0e0b7f0305bf800b3fc0416ee080b7f079c7f83c1dfc0c0ffe0f30ff0f83f78081ffc040fee,0x226772200bb8081cdc0c02ee1f01770102fb400c5dc1072fe081eff000f7f8201cfc0c08fe1f047f01023b82025fa0012fd,0x639ff00277f800c7dc0033fe00457f000a7e8183ffc0007fe0003df00117f80099fc000bfd0203f70101eb8088bdd3802ee,0x233780117dc006afa]
def p10u2d3 := pageBank extraWords 9 426 33 #[0x1a01026c8007037f400181bfa001aa0fd001f06ee8001037f400081bda00100dfd00004ffe800685b7400353df2001a27dd000d01fa8006807e4003403ba001a01d9,0xa01027c8002807e4180409e20c0204d9060102688028807e4310009fa088004ed0005207e8025813d4303409fa081a04ed000d21fe8061013f400141bfa000604f5,0xc01027e8200813b4004009fa000a01fd0601026a8e00813e4300409f2080204f9040102748800813e4800409f2040843f91e01027c9800813e5400409f2b40204f9,0x6fe8e01813d4300c09ea7c0604d50403027a820181395a80c09ea0c0843f52c03026a8f01813d4c00c09ea900604f50a03027a800280fd5380c09aa540604e5,0x5327e80028abb400142dfa184e04fd04270276802c013f400144ffa00de04fd000527fe8043813d4300c09fa080604ed1003027aa801813d4001407fa002a04ed,0x521fe802b017f400a809da000a1efd00050f3e800283bf400180bfa000a61fd001f02fe8002a13f400080bfa000405ed0005307e8004017f4001507fa00be05fd,0x8d027e8e0b013f4305809fa00b204fd04160276800030ff4f83c09ba081e04ed0050027a820c013b400f009fa007604fd00003a7e8214013b400000bfa080a04ed,0xc1f027e8003813f4001c097a000026fd040702768203812b4111409da000426ed040e02368601013b4f80809da00c404ed0089026e8044013f401d409fa008c04ed,0x22577000312b780008959c18ba01fa045d00f5002500768023009ba011604ed006a027c8000317f431cc09fa00c604ed0000627e8019813f4022809ea005204f9,0x34476d00378b3b800002bdc00586eed0c2c00fd0022007e810b003d4b03001ea003400ed00030cbf4000865da003032ed000050fe80278cbb4000465f2000c4afe,0x637e822f007a8026003f4000047fd0007167700038b2b8011031dc00782cee003b167700030d3f8000145fc000434ee00061a6f00510d3780008699c002a34ce,0x300300ed280180768d80c03a4900601da5a0300ed15018072811a003d4000269f90c8500fd0242807a800051ff2008012fd000625ff000112fb8017817da0000a3fd,0x1117c8216807a840b403f400202dfa0c0300fd0201807a800d403f43c0601da001500f50e0180768300c03b4080601da040300e5080180769a80c03b4400601da,0x101000bd0207807a8014003f400021af9041800f5001e007e8406003f4007601da042800f50814007e8026c03f4013201fa360e00fd060d807e8106c03d4203601f2,0x880200f50207005a8300803d408020be9006200f50839007e840f403b4007a01da100e00bd0604007e8102003d4200212f90001097c8010007e8304002f40820016a,0x527e800084bf4000041fc000c107e000208370004041f8300c03bc080601ce001001ef0000097e8027403f400c601ea000105fc8203807a8101c0354089801ea,0x3701f70012057b8000c47da000c15ee00001bf70007857b800554ddc002a28ee001b0af3000aa97a8005447da000023ed0006437f000121bb80018d3fa000469ed,0x3e1b01eb020d80f98d85807ac000622f5007601ff021200fb800d449fc000638fd0002127700000e3f4309c07bc084e03ce005801ef000a863b8000047fa182a03ee,0xc0201f71f0100f38100c17da000612fd0035073f0e0b00f78305807bc00b203de041601e7000186bf4106007dc007803fe00001b7f021400fb8d83807ec183603f6,0x27097e802782fb400018ffa000c6efd0002377680001dff831cc07bc006603de000314ed060f80f78000c17fa080e03ee040701d7022280f38113007cc081c036e,0x547e800029ff4006cd5f40000c8fe041b0737080d839d8306c2d7c083616ee101b0b7b000708bf4001845fa003e22fd00021176800b08bf400009bfa00004ddd,0x20d7e800106bb4018035fa00101afd005f0d7e803c86bf400b835ba0000a9fd00660d7c800c02fb4006025fa00043bee00003c7f0000197f400a025fa00049aee,0x40f07371f0103f38103c17da001e62ee000f097e800f943780008a1dc00007afd040f3875003886bf4103c35da00e01af9000e0d7e800306bf4018435fa003e1add,0x20976802b049f4010425fa000041fd0052097e800014bf410382cdc201c167e0016097e805503fb8003cc7dc00007bfe000f05fe80011efb8103c0f5c081e716e,0x20ef68001076b4000957da000421ed000064f700030f7f8002067fc001029fa00021ef7003904bf400f425fa001041fd0008297e8007049f4001825fa003e12fd,0x45a03d3000132fb8000959cc0004caed000235f680011f3b80008f99c008807ee004403d7000111fb4000867dc000429ea000705f6800382eb4027017da00980bed,0x199dc000c29fa005a03db00001aff400003bfa00001dbd000010fe800114fb80008b5cc08a607ae]
def p10u2d4 := pageBank extraWords 8 467 41 #[0x40d4f74800006807640010344f9a0000b00ddd00040d01f2800206807a4001034039a0000200ddd001c0d00ec80060680764006a8003b200081a01d900040d00e48008068076400803403b200340601d1,0x181a01026c840d008132400680487b200141a01d90006010268800057037b400003453b2000000adfd00040706d68000012b7b40010348b9a00081c0d6d003e0206e680000127fb40001641bba00081a16cd,0xb4060102688a03008134400280c03a2a80c0204c1000c5100fc800228807a4000040a3f200080a40ed000c4b027a8002258139400001497ea00001a46ed00040506f6800601813d400100c09ca00000a03f5,0x3c06010268800501807c460180409b2100c0204c92006010268d003008134400280c03b2700c0204d11806010268840300813442018040983a80c0204d1400601026886010210f4580180409a3200c0204d1,0x85a010274801016813e420280409d200140243f9005401027480050f007e400287802f200141c01f9000c0500fc800202807e400101403d200200a01f900200500fc800515007a460180409e2100c0204e1,0x80e01025480020089ba420700408d230080204e9004001027c8c1000811e420800408d201d40204f9008c010274805000813c420c00409d200f00204f9007601026c80003a007e421400409d200000a01f9,0x182a0302728037018139401205409ca00142a03e5000020027e800608011f400104008da00080a01ed00001002fe8c030081354201804098a00400604d5000a0300ea800012813e40000044df2101c0204e9,0xa1e01fa80050f00dd400283807ea00180a03f5003e0501ea80020280fd400101407ca00d40a03f5000a6401ea80051500f9400285807aa00900a03b5184e03026a8427018131402c00c09aa00144e03d5,0xea03027a80460181394e0b00c09aa30580604d500b203026a8416018131420c00c09ca00f00604f5000036027a80003a00fd403b00c09ea10900604e5006a24027a8405018139400280c87ea00a80604e5,0x100501fa800002857b40000081bda0000ee04f518e603026a803301813540018a409a2307c0604d5000003137a8407018139420380c094a11140604c50004031372840e018119460100c09caf8080604c5,0x53176800002a2774000015117a00080a64ed00001e157680000f0a9b40001f40bda00141c16bd00005902fe80020285bb40010144fda0000b005fd00000066fe800002a1fd421400c09ca00080a03ed,0x8b02f6800035017e4000014c7da00000a33bd000005457a8000028a7e400000015fa00000a07bd000002057680000282bb400000015da00080a07ad00040522f6800202879b40010141cda007c0405ed,0x81c160236801f280135400114009ca00003026ed000078027a800001017b400002809da00000a46ed00000546de800048017740001200bda0000fc05f90120050f2e804802879b403f0143cf200011805dd,0x48fc80062500768001128039400185204f900000024fe80002481ef4000000a9fa00000449ed00044903d680000133bb400001c4dda00000e26ad0000022a768000012bfb40010cc09da00085204e9,0x11f680000091fe402206003d400f05801ea00762c00e500061a007680010d0039400000e32ed000007195680001e0cbb40000ec65da0000de32ed000c01197c8002008cba400c00465d200014201f9,0x85a0300e500101680f6860a80c039400dc0601ca00481500e500030088f24001004d3d20018028ff900040147f4805e0082fa400000547f200003047ed00002c32f680001a08f340030d11db40008688eca,0x601096c8020018076860800c02b4104006014a08300300e5003c01807680000d803b410a00601ca6c1c0300e90c1b018074820d80c0384000c0222d100ec0300ed0424018072801a89003b4000c0238d9,0x41016b50008080b5e800180435b200182a01ea00003700f5000f0a8072800000447d20000ee01da00002501ed00030082f6420380c0394101c06018a08980300e1040e018052860100c0394100c020bc9,0x300105f480180084be40010ec03940000f001da00000132ec80280084be40000054ff200003625fa08360e00b5101b07005c800700445f200180222f900040111748000268076400000161f200b40212f9,0x7a01096c800820807e400414803b20038021279000c01097c80020084ba402080425f200008201f900a401096c8000290076400108002d4002040017a002001093c8000009ebe400100435d20000007ff9,0x40135f480023e0072802201c03d401100e01aa00040123f4800001095a800380417d2001c020ba900980105f480020e807a4001074035200084201e900000812bd00061e807680010f4039401c80212f9,0xd011e680006788fa400000949da000004206e000008103f000008049f400008007bc001820035e00041001a700000e807e4000074037200004201f900045300e500022d0078822981c031411680e01a2,0x1811f6800001957b40000dc49dc00002a38ed000c0311f680001208fb4000000abda00002a1aed0000a611f6800058857b400029447d200000c23ed00000f11f680001408fb400006c47ca00016223ed,0x59fe840e0b00d3800c00c17da00000436ee000000277e841b0700d9820d858078c00380622f5000c03117a801f0188b5400100c45ca00580622d5000003597e8002018e3b40000d471fa00000438ed,0x1d01fe80000e80ef400008407ea0000042bee00042b03d70002019af940010cc079c00080629ca000e0305f680070182eb402600c17ca00083a03ed00041d01d680025580f3400108407ca00008203fd,0x79337c80001719b64000074315a00003021ed00003b05f68000002d7f4000008cbda000004a8ed00006a117c800207089b400105845da0000044ded00000626ee8000011373400013569b200180629da,0x1f3d6e8000011ebb40002a835da0008e21a6d0004700d748000002dbf400018c35da00080e1aad00000268f6800207069b400f808359a0000c41aed0004790d3680021706b3400000953da0008cc1ae9,0x710d680000034bb40001047bfa00006612fd000029097c800046849f4000008a5da00382c127d0000410b5e8000002dff400003c3b7a000004b7ed00007b05f6800f0382eb400000925da00081e1dad,0x24176800203a0ab4000009abda00000481ed0000026a7680023e34f2800001c8fda00000e47ad00005305f680530382eb402d01c174a0001580be500001d03d6800249076b4001075015a00000e21ed,0x35bb40002483b7a00003a80bd]
def p10u2d5 := pageBank extraWords 7 266 47 #[0x101407ca0000d23007240080a0d00e480300c0204d1002018040982000050180744000040d14e480000000d7ed000010340392000020803534000002506ec8002b81a01c90020383403120040e0680524008200d00a48010340601c1,0x20280c03a20040501807040d40a0300e88080140601d10051500c03820480501806470540601026081b80c0204c10240a804098200a150180704000002028fc80001820517900001040a2d20000005103b4000040525f2800000140ded,0x4180180409820780300813440006c0102688001d00601d10760180409a28480300813040d448010268a1680c0204c10101680c09a280a030081304014060121e881500c0204c10050f00c03a200a1e01805440141c0300e88030140601d1,0x4280180409820040501807240200a0300e88001dc0204d10001280c09a2000030089b4501c06010260a0380c020481002018044d8281c0300811070080601026081000c0204d1c100180408a28200300811041d40601026882300c0204c1,0x480287802d20003e02879e4000002502fc8000001401f90000102803d20000505007a4000000a00f48010140e01a90020287802d20040507005a40000a2000dc8010400a01690000f0a803d20001e15005a4000fa0500f48010140601e1,0x112403d20044903806a40000e01137480001c0226a90000115003d2000025780724000042502348010800204690000c0044dd2000780081344000040500f48010405a04690000500409d20000523007a4000900500f48000007c05f9,0x202858078a004051380f14000b00501ea8000dc4804e50001b81407ca000240285694000042002368000001401ed00000014417a0000208015b40004003026a8030400604550020800c088a004050180714000200501ea800000a801f9,0x280c53a2000000500fd4000040a01f28000141403e50000002807ca004050380e940080a4501e28010143c03650020283806ca03e020280f140080a6401e28000785403e50000f0a806ca0007d0280f940141c1601ca8001640a03d5,0x112407ca0042b0381294008920701d280001c0626e50000380c4d4a000022a00f940086603026280100c5204c140e0b00c088a000180189b94000043602728000280604e50000291807ca000480280f941200a1e01b2800014660395,0x1014675a00002028a7a4000001f05768000001464ed000001f855d2000900f0a934000000a0f368001f83c2a690000000015da000000505bb40080a0e0b168000001427ed0000002807da00c031481344000005401fa8000085604e5,0x1804ab920003712007280002a011c6480300c0223c9000120044792000180091fa4000580132e48000f00232e90001d80465920000003247e4000000248f480000014b9ed000002e015da000000501eb4000000a22f6800000140e6d,0x2080c03b2000005980764008400300a500c00c020bc9000010d80394000000093b64000362501e920d83806014200e0180445a200c030088b440080601116080000c02b2d900201804719200035008e36400000035d6c8010405a034a,0xa8043592000060088fa40001e0111e48000740601d90000e80c0332000210180744000042b00e50010ac0e018a00201804d782000021280d2801c060105e480380c020b8904c0180417820041d01807240083a0300c48010840601c1,0x8ffd20001d0c006a4000302100f48000ec020bc9000000056bb2000020099724000000049ec80000836256a0000406c4ae4000001288be40081c0111348000089a01c90000000961d20001016849e400000033fec8000000255e9,0x20380505120000240807a40000e0123f480001c0247a900000009b1d2000530082f2414c0e0105c482d01c020ba10000e81c03520041d40006a40000e2100f480001c4201a9000208f403b20000012849e4000045200e4800080021279,0x1581c175a0001d0380eb40000e2101f280001c4203a50000e860075a000181080f94000003605f6800000044eed0020700c44ca004160188b1400000242af68000006e38ed0000008024fa000021000d380003a8000dc8000080282c9,0xbb03d6800000f61dad000000096cda000023c999a4000042e33648000089ab4c90000000875da00002038eab4000048101f2800000560bed]
def p10u2d6 := pageBank extraWords 6 114 51 #[0x4050380c0302080a1e018050410141c0300a0800288006019104100280c0282003c2a01807040078540300a0803e8140601c10037120040982006e0501807040000042028b48000000144be500000002807ca00000a068072400080a0300e080000084a0d49,0x21280c0882084003008110400600601136080010d80204c104101680c0882001403008130400148c0300e080240140601c100001f01407a3200a1e018050400f80a1e01a880000940a03d100000500c03a200040a01807040014140300e080000280601c1,0x10940ad200001005005a400080a20009480000283c016900001f07854d200000005007a40000140300f080000280601c900002a00c03a200042b00813040008920300e0821581c02048104490380c0302000e030089b04001c0601134080011500601c1,0x507806ca00000a0b00f1410141c16018280000284e03c50000002f007ca00000008029b4000004051016800108006044500000500c038a0000051000e540008200501a280001207c056900005c028039200000a03806a40000043e02b480000281c0169,0xb12792000000052f7940000000a19d680000001429e90000050382c5a0000001589b9400005607135280000006c26e50000052e4078a00000a0380e940000144501e280000281c03650002028cc070a000405018a70400003e0a01e28000028c803c5,0x1580417920056070082e2400740e0300c480038840601c100071080c0302003a1801806240060420300e080000d8020bc90000010049d9200000000367640008362501a100000940622d1040e018044482000024009572400006e011c6480000002abac9,0xac3b5a00000015887940000560710d280000003a36ad0000000d843ca0000002702fb0000000382af6000000004bec900000101d7d120000bb03806a40000000249e480000084a2269000000054ff92000002008eb2400080e011d4480012040601c1,0x3a05f6000001c740bac]
def p10u2d7 := pageBank extraWords 5 37 46 #[0xa10004a4000007c0a690002b0089b041581c022681000360089b04240f80a0341014070180604010f80a03410140e0180504010940a03410200a0180506028800601010141e01805041f078540341000bc0180704000280601c1,0x11d02f2003804740b880002b10807041581c420181000361080704000049c0bc8004250188904000047055c80000a1980e14000280629c10140e0b00c140000014202d000100500d14010144003050000a5e80704000004a0a69,0x3a3aac00000108eb900001c423aa4000000e93ab000000424ee4]
def p10u2d8 := pageBank extraWords 4 7 39 #[0x21008eb01c42011d400084024ec0005080060a0250500d0684003008080f8140341]
namespace Cp9u3d8
def R := chunk book p9u3d8 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d8 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d8
namespace Cp9u3d7
def R := chunk book p9u3d7 p9u3d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe Cp9u3d8.safe ok
theorem c0 : R 0 8 0x2c0000b00002c0000001600005800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk book p9u3d6 p9u3d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem c0 : R 0 8 0x800c010210020100b0030160040101600202c0000b00002c0000b = true := by decide +kernel
theorem c8 : R 8 8 0x300b0000140101600a02e3a8058500061e8370000000200b = true := by decide +kernel
theorem c16 : R 16 6 0x1c0580701601c0301600e02c0300202c01403016 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk book p9u3d5 p9u3d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem c0 : R 0 8 0x100801c0480d0120040480816200c0080300200c0080200800c010dc00a000000420060000004200201c0380700a01800807002034010dd0080040480100201c048081620040080100201837 = true := by decide +kernel
theorem c8 : R 8 8 0x13640444600d06c008428010020040680100e0004d00d0180280400e0dc0340000608402c0680c084024060060840040380500e0140300700e03058 = true := by decide +kernel
theorem c16 : R 16 8 0x4010140580540002d018054288060b20100a02d06a15c010120b004c008000860180b8070060340680d0180440380700c03879 = true := by decide +kernel
theorem c24 : R 24 8 0x100601c018030060040181a16201c0180101a0340601a03201c030dc02e3a80d86b0680246009a02e2c80c86b0ae0dc4f09a00005cdb8eb0221400387a1363ac0402d2be02016 = true := by decide +kernel
theorem c32 : R 32 8 0x10020040004200201c0180301a01c0380613600c0680301a0040680300600863801002004008010020040080218c0700b01c02c0700b = true := by decide +kernel
theorem c40 : R 40 8 0x802040060210210221400f87a0002100f80901a01c06809012024068001ba56c089b92067a40808512e144289830221404280700e00c0680700e0184d801002004008010020040080218e0000b = true := by decide +kernel
theorem c48 : R 48 8 0x10000a40002004c1b8148112040501289810a0301280c03c098378080480b0108020340882c80300e00c0680900e01c060b003c08816 = true := by decide +kernel
theorem c56 : R 56 7 0x3805c0480500e0340380500201c0180500a0101311f2ba044af915132040420290040a82102a04e3d8110590040901504300600c0180d0180a042 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 8 0x80500a0340180503a0140480701a00c0280d01802c0280400a01c0080d00a00406211012020058030160040580700202c0380501602c0500300e02c2480a3720340680300001c0008500a0140380500e0240680700a00c0380d00e00804805008014068050020100080d00a00c022530020240f80001214c008010160041180101200c018010120140580a00602c051fb01001c0480400a0240280900a0240280b00a02405809016024050030120240a8090120240480901205404823096024048166320040080100200400801002004008010020140080306200400801002008001e5002004008010020000080300a00c008010020040080300a00c0080100202411815006024018010120214a = true := by decide +kernel
theorem c8 : R 8 8 0x80d0720340683901a0340680500e0341d80d01a0341f80d01a0040380d0720340680d00005c0683907201406805008bb4068090760340401701202c0683b01a02c0684b01a02c0680b00a0040580b01602c0580a47a0240680c0260003780500a0340483b0060140480701a00c0280d0180540280402201c0180301a004022110120200a803016034058070160e40580700202c0580a01e01c0080b00e028f280802602402011012014048050120140580501202c05805012028078090120240a8090120240480902a0240483a5ae00c0100d00200c008010060c4008030020040080300600c00803004028048023f60240680c00e01837 = true := by decide +kernel
theorem c16 : R 16 8 0x101a0340680116e004898011920000e80d2260100014b0020040080d0020040080d002004068010000740080d01a0340080d0020e4028004220040080100007400801006014018010020040080100602c01801002004018090060040480900212c1180902a0896b01b00200406801018064060160283740080100200401801006004008010020040680002452c0081b0020040080500e00c0080103e0040080103600c038030020040080203200c0080300a0041c81b006010082d70020240f80003202405801046004008010060040280301602c0580b016028071fb01a0341d80d01a0340680d0020340680d01a0340680d01a030c6 = true := by decide +kernel
theorem c24 : R 24 8 0x20140280700a01c0480100e0140380700201c038e90020140280203a0140380500a0140380500a0a13f8010020040280100a0140180500608c0280900e014028051d20140280439e0240680d0060003780500a0140380500e0240380d00e00c0380501a01c0102500a0340280500a0040280500a0112980d01a0240680d00a034028050020240380700a0140202300a0140280439e0040481f002020120230160040f8010160041180101200c058010160240280b01602c0580b0149a40180d0060040180100007c0180300e6cc0302100e2300d83500e3840300c3c807c068b706e2344601906c02063 = true := by decide +kernel
theorem c32 : R 32 8 0x40480d01a020178060520185880c05a0040680d0d40ac0188d01a014011090160340480005a14c0102900031c069800560201480b01a0340580d0160340580b0a202c0580901600c0080901601c0480b01202c0a80a52a024388090120340580b0160240a80b00e0ec0580b002030bb02700600c068030020d4748020483740580300a3a01106f002004038030020a042 = true := by decide +kernel
theorem c40 : R 40 8 0x80301a2cc868030060001980b0143748a92900c0c40180101200c050c701623c068050123ac0680901a0240580c0640c4028090120240a80901200c0080901201c048090120214a80300600c0680d00600c5980d0120340180300200c0480300200c03821002024008030048f40180703a00c0180300e00c0180700e01c0180700e0740180700e02c0580700c7ec0580501a0340480501a014018010120240080904600c0480101a00c041cf00e01c0380300e00c0380700e0340380101a00c0180205e030168070020340380300c89c0380c05e034068010d40ac3880101a01084 = true := by decide +kernel
theorem c48 : R 48 8 0x1c80006a0bc598110d63a41b89e1ba0240383721a044288e905e2786303711e604170130f60404d80700e01c0280606a01c0080d006014178051d40ac5c8040220143d8050207940203501200400807012020198ab016044058510164440500f0161e8dc801002004008070060bc018b30061440193d00a44c018822ee0347580606602c0380b00c2c4af8040620240280101a02858 = true := by decide +kernel
theorem c56 : R 56 8 0x40380700a0140480700a0140480500a01c038072c2014021770060840180700e01c0c80300e00c0e80300601c0380703e00c0380306201c0380700601c0180500a0140180700cb5c0380700a5840280700a01c0b80500c0fc0280b00a01c0280701602c0580700a02c1380500a0140282652a00c0080300200c008020740e4018071660181e8070d409c1a80706e01c601e406e02c028010181b81d80006a6dc758110d60d00a90e1ba00c008030020240180715601c3480709a02cda8072e601cf118c06e00c0080d00600842 = true := by decide +kernel
theorem c64 : R 64 8 0x40680d0160302c80500e0140380500e0140380700e01c0180700e018a580700e0140280900e0140282700a0240280500a01c0380500a010d180700e0140280500e0140381700a01c0280500a01c0280700a01c0480901201c0280500a09c13805008a540180302e00c0380300e00c0380300600c0180100600c0380231a00c0180900601c028090060240380500e01c0280700a0140280434601c0680d01a0140680d00e0140380700601c0b80100601c0380607c6e40280700a01c0280700e0141380700e01c0180300e018b0 = true := by decide +kernel
theorem c72 : R 72 8 0x20040080300200400801004124018af0065dc0103f0e22bc018103460040080100207c0080008e00c3f8030020040f81f0020040180b0060040082300202c1180100608c1080301600c0080b014c602180b00601c0304410a024038020820182208500e01c0280500a01c0280700a01c0e8090160140381d00a01c0280701201c048150120140481900a0140280500a0140c30301a01c0380300601c0180c08601c0180700601c0380700c5d8218ad1ae0b82092b02026c04041012014048050120140480503202c0282701202c0580501202c04809062024138210120240480902a0240480902a0218c = true := by decide +kernel
theorem c80 : R 80 8 0x40404e09a00c0080b04602c0680d00a0340580b01602c0180101608c0580300202c0f80b0160093480300600401803006004018310060340080d0060040180300e00c018030347940280300e01c06801002014028030020140d80500812c0280100a06c018043ca01c0680701a00c0680d00e0340380d00e0040680700c1240380d002030e78030060340180d00600c0180101a00c0683f01a00c0381d01a00c008030060082321100a01c0180100e034028030020140080300a0140180500a0640280300473c0382700e0140280500e0140381d00e0741c80500a0140380409601c02807032024048050120240480500a014028185da00c0180300200c0304b00e2bc039772c22bc03811004118bb = true := by decide +kernel
theorem c88 : R 88 8 0x40580500a0340680501a024028030020240480901200401809012004068030107ec018030060340180100600c068030060040180d0060044e80d00601c6a80300601c01803004149348031a8140218030060d47480100601827803004374058071d01302c80301a00c0180101a00c1f80300600c008020a600c0683f00601c0680701a00c038030020082304f00200c012c1006034018010181440680d0fc1306e8010020040080103e0040080b00200c00801002004008000a414400801002008fd = true := by decide +kernel
theorem c96 : R 96 8 0x10160040080500a034028010023dc0480500602400809006004018090020640480901089c0680d01a0340680d01a0341c80100a0340683901a0340680d0160140680d0020340480d01a0341d8090120540080903cc0c0382700e0140280500e0640280700e0741c80500a0140380500e0140381900a02402055012024048050320640280500a0118c80b00a0340680900a0340280700601c048090060340480900e02403809012050fd80700e01c0180301a01c0380300e01c008070081540180100e01c0380702e01c0321100600c018030060182a80727a01c2880403a01c418020005dc0680300600c008030060040680300601c0180100608c01801006004018023ca00c1080300600c0e80700a01c018030360fc0181700601c0280700601c0181701200c0381703201c018170120240480900e01997 = true := by decide +kernel
theorem c104 : R 104 8 0x8080b2044518f5172144ac81018e0182b80312e1443786b186044350dd00e0140380900a014048a301679c049790127940286900a130c680d00415c4b8510de234358110d43740488d12e1bcd084d022140580570120240480901a0240085114602c7a80b0a202cac80b02202c281b90020040d80100200c0680d002004008010360040080500600400801002018f280700e00c0180d002004038f700e01c0180100e0140381d00e01c0381d00e018fd = true := by decide +kernel
theorem c112 : R 112 8 0x8080c201c0580b01a0340280d01602c0505b00a00c0680b0160140580b002030fd8010001702f8110d63a44689e0103740488d0221447484713e1485805d0120340380d0120240480901a0440880b0a202c2380a0b602c3d80a004794030592b6044bd9b92066b4080c700600c0105900e56c0381100e5ec8188d00e40c018102c200c5188b3566a4d384d1142c40680d01a0302c80c0ae03400897002144068b901a14406983022040dc = true := by decide +kernel
theorem c120 : R 120 8 0x80c0d60302e06d0200a83489818e02035811022144230280ce2606380d0981a4040670160340580b01a12c0680b0160340580b012004038030160282d8090160240580b010a54018030060040680300600c018030060140e80300601c0b80300e00c448030047ec048710120240280101602c0680b0120540280101600c0080a31a014038070060140e80701a004008070020103205f00e00c0280500e01c038050080f1138020ba000328110d60d0308c0014374018070060340180900e01c0286900a134059b500818c0294100e120dc = true := by decide +kernel
theorem c128 : R 128 8 0x101a0140380500e0340580900e0341c80d01a0340280b00a0240580500818c0280500a014028044d201c0607301a0340380c0d21c0308030041d08f80901600c0007300419c010b100201c0d80700e01c018060e200c0680100e0140080100e00c0306d00e0082f80300e01c038064d20003780100200c0188d00600863801002004008000d60083880302200c818031a80b41b8030206340006f1161346a88b0a62285884d12e35cc084d1320404d = true := by decide +kernel
theorem c136 : R 136 8 0x101a0340180d01a0340680d01a0341d80100c47c068a315a2ac148990220405880d01a0340080d01a0342580d01a0007980303a0740180300a00c0380300e00c1f80300601c0380700601c0183e0ee00c0307100601c0180700a0140280700cbb40280500a0340180d00e0040206f00a0040611f00201c0d80700e01c0180d012004038010360040380300601c0380700e018f28000ee0040080100c1b44406500e01c0307423e0083507722a40c4e02e0e62a063 = true := by decide +kernel
theorem c144 : R 144 8 0x201c0380700a0140180300e014958050f6264c18050f60143d8050206e40380700601c0080700200c0080700e00c0380d00e0140380700e05c0380700e071088060f25740897f2be454d881018e00c0107900601cae80702201cbf91506e01c088030205849488b2fa22c9488b11426c4789715a23c1489902026c0280500a014008060f2004028050122cc088510123ac048290121ec028103c81e4028110221181882913204063 = true := by decide +kernel
theorem c152 : R 152 8 0x80700e01c0180703a00c0680700200c0080700e00c0380700a01c0380702e01c032100fa02c038030041104280b00a01c0380501a02402807006024008010120203d8050060240380301201c0480900a064030744fe23c2604206c1f44c8101360240280701a01c0280100a014028091641b44b80905e0203d809256014081e40fa0a4260400261ec0809b00e01c0280500e00c0680300201c0207b00a0a0348510080440287b00a040f28991322649587b0f60404d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))))) (appendSafe (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (appendSafe (cs c104) (cs c112)))) (appendSafe (appendSafe (cs c120) (cs c128)) (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 8 0x2004008010360041180100208c0080000600c048030020040d80104a00412801002004018090060040081f00208c0582502600c128170c60041180104a00405825002094018250580040080301600c0080b0154a40080100200400831002004008070020040181b002004008010063640183d00620c018c300620c038e100604160809006004038a907a2a4418d921e0f40810900a014028030060140e80900e00c0180500e00c00801002014028050020246c80907a2a4618092160248780907a0241430300e01c0280500a01c0e80500e014038090160140380500e0740280701205c0380900e0240a80900a0140281900a0140281507a2a46181332e054ca8153260543440b0020040f8010020040180100600400801002004008010064dc018110064dc018830065549a8370060a14a8010360040081b002014038030020040f8010020041880300e00c00801036004018070060040280100a0140b95502e0a49b85102e20c9a83702e0a1d98010020240080100a0240080900e01c0280300a01c028050124d40482926e1440487b012554049350120a155 = true := by decide +kernel
theorem c8 : R 8 8 0x4110270460781282303e0840a82103e0940f82304a0b01182d03e08c1182d0260841182102608c4386105a0480a2d70940842583b19612c1d01f0960ec1181509621c228450761141d82403a12c4384b09621c4381308a12c2582502604c0930301406c0580902a02c040190160240583b0120640580901604c0780f01202c0480f0760241d80b01c05c0581301602c0981202a02c0581504202c1080b08a02c0580b03e04c3180b02a02c0580b03e02c0980b0154fc0580501201406809076034028390120140180902e0040281b00a0140380d00e00c0380d00e00c0301101802c0280101a0140180501a0140180473a01c0c80701201c0281900e0740280700a0640381d00e09c0380500a0141c80703a0140380503a01c0e80900e0141c80703a0140380503a0180980801e01c0b8080120240281901000c0283900a0640281d00a0629f80703609c3180703601c038050160140301300a01c2980500e03c1180704a0142181f0ee01c0d80504e05c0281700e07c0780700a01c0282700e0640280701e01c0700d00e0380380f00a0142180500a01402842a7e0280880b0120540580801e02c1d80903202c0480b01202c0980f01e0240583b01e114058090160380680b02602c058130240140580b04e02c1280b07602c0a81309202c0580b01602c1d80b02602c1284501602a9f80a01602c0480b0100240584b01214c058090160840481501603c0780901e1140483301603c0582d01c01c0580b01604c0900501611405813016094090010161140581301602c0582d01604c0584b01604c0582101604ab5 = true := by decide +kernel
theorem c16 : R 16 8 0x40683901a0340680d01a0140380d0760340680d01a0341c80100e0340680d01a000188050180bc0080503e2dc0f83706e2e40f0250760d80481073a0340483b0180c40480d01a02c0684b01a0340680500202c0580b0160dc5580f11a03c4680e04603c5b80f06e038032ed01a0340680d01a0340680d01a0340680d01a0fc0680d0180bc068010022dc008370022e40002d0020d4068e10100097680d01a0340680d0180bc0680d0020140680d01a0340680d00202c0680d01a034008090120248988f04a3241202b04a2dc22913024001ad801002004008230020001680100200c0480303e0040c80104a004008010020040180f00607c008450020940080104a09015801016094258010021142580100200c0580303e0042580b01600c0f8010960944380b026092b580100208c068011760040080100200c00801006094068010720040080d0020040080d0020340080d0020340080004e004068010020340080d0000840001a7be0040f80100207c008390020040480500607c0083900208c008011760040d80100200c028030360041c80103e0041a8010020081480306e0041c80103e0781280103e0241d80106a00c0480303e0041d81e03e00c0c8080316040080b0460040680a05202c0280b01e0041180d0021140780104a0040080101e00c128070020ec0780d01200c0780701e0340780e04603c0780d08a03c0780f00a03c0780f01c0740280f01c05a68 = true := by decide +kernel
theorem c24 : R 24 8 0x40180b04200c0680a08810c0280b01e00c1080d0061140780305a00c0580700e00c0780705a01c0181f01e0340580901e01c0780d01e03c1a80d01e03c7480f01e03c0280f01e0140784301e03c070349fa3dc008f700e02c0488901a0340080f00e03c0780f3320040780f01e00c0782d00a0340080f00e03c0780900203c0480303e0240781500e03c0580901e0540480702e024078fe8c60282080b0100fc058230100f40580901609c048150160240780901e0940483301603c0584301e3a4078090160940581301602c0584301604c0580b01608c0581301604c1602b01604c0582701604c0581302602c2180b02604c145ad0140ec0580902a02c0403901612c04037016024058210120540581301e03c0480f08a0241980f01202c1680e06a02c0980b01604c0584501604c0980b02602c1280b08a02c0980b01602c1680b02602c0980b02602c0980b02565c0680d01a0340683f01a0340680d01a0fc0680701a0340680d0022dc008370022340088d0020d4068e100e041608030040cc068030020340183f01a00c0080d01a034068030000c40180300e2dc0383700e2340388c0520d4038e100c049818030060740180300e00c018030060040180900e434038ab00e2340388d0160d4038b700e3812980d01a0340680d01a0040680d01a0340680d0020dc008370020dc000270022dc0683601604129 = true := by decide +kernel
theorem c32 : R 32 8 0x20140680500e0140380500e0340283b00a0040380700e014038040a60340280101207c0380d0720340680701a0ec038050d41440004d00a00c028890020140280511a0140083900e0140280500a0140c80500e0729f80500a0240580900a014048ff01a0141c80900a014048150020140d80500a01c0205301a01c028530060240b80701a01c0180609e030258050020340280300a03402803009134069710141440080501413c0780d08a03c0780d0020345d80101e0940680d01a03c0784d01e03c0704900a00c0580f01c11c0080901e1240780b00203c0180101600c1180f0020ec0580b01603c0980e9fa0342604d00214c0380b01412c0680f01e0340080f04a03c0684501a03c0380d08a03c0784d01e0382480101e00c0782d01603c0080f00e03c0780b00203c0780f11a02c0084500e03c0580f01603c0980f00e0b29f8050162240688900602c0580b0160140680f00603c0780501e0247f80d00a0e40780b0260140780902a0040281b01e0382380d01e03c0780101e0940680f00603c0680f00603a3180b01a0040080700603c02835018104068030020101d8030506340480901a0240280900a0240380b01a0140080500e014028050120340080500c1147b8070120241a80101a0ec0480807e0240480d07600c048350020240480205a0140481900e024048090100e40280703202404828aaa0040080901604c0680117600404801012024018090060940380903202c0680500a0240480500a024060431ee01c0480d0120201e80901a024048050120240403700a0221b = true := by decide +kernel
theorem c40 : R 40 8 0x20341f80d07e0342280d07e0341f80d0960342584501a0e40684b01212c0980d01a0340680d01a0640680d0120140680d01a0340684b01a0040680d01a0340680902a0240680d0020240f83b0020327380300a05c0180d07e0140280d01a034038051660340380521a0340680300601401817006014038070060140381700e00c0d80500a014030620be03c0380500a0102b80500a0140290d00a014024d101a0240280922a0040280925201c0582700a0140480100a01c02061000174048030160140080900e024048090020240480303e0240481500e0240480901201c0b8090123fa2680f1d60340480d0960340480b1d6004068bb00a02c0a80d01a03c0680b0020003106101202c0580a0b60140180b01604c0580101202c0a80b01604c0580101600c0080b0120540580107602c0580b0153f40788f01a034068090162cc0080d08a0240588f01a02c0380f0860240684b0020240305e0ba0240580a0b6004058030141640580b00202c0380b01602c0980b00202c0580b02602c0084b00e02c0580b0160282a80b00e082c080300600c018170060341f80d0060341f80d00600c5980d0160340680300600c0180100600c0180b00601c0b80300601c0a80100606c0180300600c0305900601c0980100601c16801016004018029ce014028090120240f805032024028090320140c8050320540580501207c028190120140481900815c0480501604c0282501604c0580902a02c1680b00a0240f80902a0240b80902a0240c80902a024048090320240a55500a0cc02809012024028190120ec228050120140281909602c0280900a024028190120140481700a06c05805016014050550160240a80b04a024048090120240b80902a0240480903e0ec048170120527e = true := by decide +kernel
theorem c48 : R 48 8 0x80700e0140280500e0740280700a01c0480b00a01c0280700a0183980902e01c04815012014048050320140280700a0140a8ab0922e40983502a5cc0a99302a1a20580d01a00c0006b0001c44784c0820bc4f10900a0140380500e0240680700a00c0380d00e008378050081a4068050020103280d00a00c0280905e0245904d1920201f80913ccbc0680d00a0240a80d01a0140680500a0040480700a0140206d00a0241b80911e14c6480807a0241780913e024082d70020240f8000dc1b4008010160041180101200c018010120140580a0ce02c0505f11e03c0880f09a03c7480f05e03c1b80f13ccbc0406b0120103480900a0240280900a02c028090160240580901419c0480902a024048090120240481501208c258090120582d8aa0922e40982f0240540987b0260421080100200400801002004008010020040080500200c18801002004008020ca00c1780316600c3580305200c1a80906e00cab319002004008010020003280300a00c008010020040080300a00c0080100202411815006024018010120202c88f05a1441693d05a0bc0991305a209ce = true := by decide +kernel
theorem c56 : R 56 8 0x2014028090120240280900a09c0480502a0240f8050760240480900a024028090660140481f00a1140580b0160140584b04a024048090660241980903e0240a8331220240483301208c0483a976098408140fe0540c8150321d40a8180fa0cc19833032054218320f60640981302610c1981302a0540a815120b040680900a0040280700a0140480100a01c028050181dc0007101200c0480f002024038090120240080901200c0f8090020ec038090120240480702e024038167ea00c0107900200c008010060c4008030020040080300600c008030041d03780300e0bc038b300e0440386a08a0d40383700e3019780300600c0580300600c0181d0060040106d00e0dc0390d00e044038500860d40382f00e3012980901a030358060ee3acb883522006c8781023e0140280d0060140e80501201c0680300a0340607500a010348070020340280101a024178091d41445c80906a0200c80921e024143450120203a8030160040580700202c0380501602c0506700e0283980a0c62ac0781101e1340783501e4440701701e43976 = true := by decide +kernel
theorem c64 : R 64 8 0x2098468141160540c8150321d40a8190660cc0a84302a10c1981902a04c098430642240981502a0544889102a0516b80700e01c0382700a0240280700a01c1080503201c0c80708601c0280900a01c0280700a0640382d01610c0384b00a10c1908900e0140384300e0b42580b01602c0380500a0140c80504e10c2780504e0140c52904021c108170ea0984282702e09c0b86304213c1684306610c0b82705a04c1682709e2441382109e04c0981305a09c1330301a0ec0683901a0ec0683901a0ec0683900a0cc0683901a0e41c80d01a0340680d01a0fc0080701a0340680d01a0340280d01a0340680d00a0340680d00a010408010090dc0683901a0e40683b01a0ec0684b01a0e40483301a0ec0684b01a0341d83b01a0340680d0720040280d01a0e40680d01a034ba80d01a0340680d0120340680d0120203f80101118c1f83f0760fc1c83f03e0741f83f0720e41c83f0360741c8390720fc1381d0720ec1383b0320643a27f00e10c0383900a12c0283b00a0540383b00a12c0381900e01c0280500a01c0280703a0140c84b00a0140280700a01c0280703a0140480900e0140a80900a014028050320603e80500923c028050125d4048050120141380900a0240f8041060240780900a0240280508a0ec0480f01e0140483301e0240f80f0960cc65809012024048330641ec048150120ec198cb0120240481f0120ca68 = true := by decide +kernel
theorem c72 : R 72 8 0x10142640580902a02c0480b01202c0c80903202c0481501604c0780f0120cc0580901e0640481701603c0580b04a08c058130242440580b02a0840580b02602c0580b0860b40580b0160640581301602c0581302825c05818b0200c0180700601c0180700600c0180300024c0309500e2b4038d700c234178b700e0bc018104a600c018050120540180700a0240180900a01c0280700e0140482f0122b4238d701022c0482f01266c048105560204980900a0240280900a024028190160141380901602405809016024048310120240480902a02404815012024178ad08e3d40982f0242440992b026041ef80700e09c068070720140380500e0140380700a10c0180703a01c0380d00e00c0380300e0340380211e0340380411a01c0680700e0140380700c21c038067be01c0380901604c068070720140480b00e0240284300e0240c80b01a0140480500a0140280901a0147b807012034048081160240680901201404809010214028088160341c80d0720340680d01a0340680d01a0840080708e0342280d0760342283b1960341d80d0760341c80508a0cc0680d01a0340680d00a1140684501a0340680d00a0340680d00a014218050093440508f0160240583b0120ec058090160240a80b0120540780906602c1d80f08a02c0480b01e03c2380901602c0580b0160cc058210160ec0581301612c0581307233c0582109602c0580b02602c0980b01604a94 = true := by decide +kernel
theorem c80 : R 80 8 0x100600c0380300e00c0180704200c018030060040180300e49c038af00e49c0308115e2bc038830060a14a80303a00c0280700e00c0381d00600c0b80300e01c0380300e00c1880700e01c0180614200c0280500e0140c0a30322bc9386f15e2bc0c88302e0a1d980300600c0280700a01c0280900e0140380700e1c4028050122bc048af24e1bc0407f0122bc0487b0120a1558010460040081f00200c0380302e004008010020041880300e00c1d80100200401807006004018050060040280502e0a40b8af24e1bc0b07d02a2bc0b8827be00c018030042840387100e00c0380213e00c0180701601c0180701601c0180704200c0580b00e02c108af15e10cbb8420f62bc578430220b04e39d00e0e40c80700e01c0280500a01c0280703a01c0e81900e01c0280500a01c0280700e0741c09b00e0104a80700a01c0281900e0b40280901201c0281900e05c0280500a0640281900a064028189a201c0380700e09c0280500a01c028070420140c80703a01c1383900e0140280500e0140380702e0e40780700a10c0380500e01c1684300a0240480700a10c0481500a0140281900a09c2184f00a06402818a26024038021260004d8ad1ac23c880991b20408f = true := by decide +kernel
theorem c88 : R 88 8 0x2004050b816e0240580700603c1680f0020340680f00a0240680f00203c0783500203c078e901e01c0182300603c1680f01e0240380301e0840780f01203c1980f01e0385780700e01c0482d00e03c104fd0060fc0184d00600c108030042d4030b300e00c038210042c40182d07e38c0182d0060b40183f00e10c0784500e10c0183f0060b40180f00601c1684300e084018250582740380f00e00c0382d00608c0780f01c2bc0182500e0b403820bb200c018030060840180215a01c0280700601c0b80303600c1083f00600c0180700a01c0180303e0fc0180301e00c0382d00600c1282d00e0240380300e05c0181f00e0240382d0120540381700e08416860a2606c3b81b03e07c0f81b02e0640d91b19607c0f81f0342ac0c81703618c0f82214a08c1082302a0505181703e0840a2ed00e01c0680700200c0680d00e0040680707e01c030a100e0340383f0082ac0283500a1bcba83500a20c0381100c2997680301a00c0680d01a01c0680700600c018030020040180300427c030a900e0d40386f00c20c7b83500e20c018105ae00c0180307e00c1080300429c0388900e00c038030060841080300601c0780700601c0181f07e00c1680307e03c1696d06a00c1f80705a09c2780307e01c1682500e03c0380300e00c0380f00e0b40780700e0b41609cad601c0380101a01c0180101a01c0080d01a0040380700201c0381d0082940283500a1bc0483500a20c0382900e0d16b = true := by decide +kernel
theorem c96 : R 96 8 0x401803006004018030060040180300200c0680300c3140080d00600c0181b00c31c0382900e1ac038350100b4039570040098c80300600c010c500e0140380300e00c0180300e0140380300e00c0380900e00c03803012024038210424f49e8430a21084481205610c4182c000e740080103e0040080100600401801002004008010020040080300430c01829006134018af0042181d021006041608010360040081b002014038030020040f8010020041880300e00c00801036004018070060040280100606c0e80500a058608170502d42881715c0e00f817050fd400801012004008050060140480700e0140180500e0140280500a0205f8090502cc2880915e0204280806e024142d700e0340380100e00c0380301a01c1c80700201c0380300e00c030bd00e0341c80100e1bc0280d01a034038050de00c0683f13a004038051aa01c0380303200c030a700e0105c80300e01c030b500e01c0380615a01c03816b0201c0680f00201c028070060305d80d0020345a80d1aa004440b6166014041e500600c0680304200c0182100600c0780300e00c0180705a0040181f00600c068030060085e0bb0060040180d0060040180d13a034018071aa00c01801006014018030042c226 = true := by decide +kernel
theorem c104 : R 104 8 0x10020040080100200401807006004008010020040087f002004018110060440186f0060d4018471120dc018925820340680b01a2741a89c11e0d41a8830204240280501a0340283900a0240680d00e01c0680d0e201c0080d00a0040680500a0206780906a2743780906a0241a8092160241432f0e21fc0280d01602c0080b03e02c0080d01202ccf81101e6740784701e664079d701e754078104d20340680d01a0e40680d01a0340080501a0340680d0720340680b00a0340680d0760340483b01a0340680901a024048150460d44e86f0943342583509665c0986881600c0180700601c0180700600c0180300600c0180300e3540385700e3540308c08009c038830060413f80303a00c0280700e00c0380300605c0180700e01c0181d00e00c0380700e00c0380300e014030c500a01c0e81d03032c0c8571aa1b81f02503220c0b8107be00c0180300a01c0280500e0840280900e0140380500e01402805010324048571aa1bc0408b0100f40489f0120416b = true := by decide +kernel
theorem c112 : R 112 8 0x8081ba0140580b0160286a80b00602c0480a1b602c0580d01a02c048170a228c0786f01e3d40784d01e30c0781101e131810d81ae0040180b04202c050d500200c0580701a02c1f80b01a034008070a228c0786f01e3d40788d01e1340781101e1318180d00e0040380700e00c0180700e004038030060340380113a004038051aa01c0380303600c0382d00e00c0380300e0240380300e01c030c300e01c0380702e01c0382086e01c2180700e06c0381900a0240280700a0640381700e05c1c80704e01869805012014038041a201c0b80500e09c050cf00e08c0282702832c0382700a0840382700a02c020c70160540580b00a09c0282704c3040280500a09c02826b8603c00809012034068090120240680b002024cf80500e00c058010160040580a19202c0580304600c0582d0160240380b0160240180d01602c050bf00e02c0380902e02c058128c60340680d01a0341f80d01a0040680d01a0341f80d01a01c0680d0060006980106a0041a8010de0341a80d10600c082ed002004008010020240080100611c018350060d40186f00611c0596b006208f2803006004018030020340687100600c0080d00601c0183100600c0183100c3440381100e1bc038351ee0dc0389300604181 = true := by decide +kernel
theorem c120 : R 120 8 0x80d01a12c0680d01a0340680701a0340680d01838c060d70023240089701a1bc068d701a3240684d0220415580d00600c0680b01a034018030043907180300c37c0381100e28c038d500e35c6488d00e134018104fe034060e101a0340680d01a034000df01a0340680d0960340680b01a034068bb0143540680d01a12c0080b00202c288a308a3d4228b908a14422959022041ef80301a00c0680300600c0281d01a00c0683f01a4e4018030060040389700e25c0386f00e1bc5a8b900e30c018105ae00c018030060740380500e00c0380300600c0580300e0840180700601c049df00e00c0380300e0240480300e01c138a30861bc138d73ba0dc138c302e041ef80927202c0580d0160342580b01602c009a514603cce80f3b603c5c80f34603cec80f0208f40380500a0340283f00e0140080300a0706e0d900200c0280d01a0040680912e0242886f0de02446809186014088050d4c0c0580500a034038050020106b805012234048970de1bc049a101230c0281100a14108 = true := by decide +kernel
theorem c128 : R 128 8 0x20207980701602c0680d00a0340580b0143a40080b00a0287880b01602c0281b0220440784d01e0d40784701c3bc078c101c031970ec1d600c0080b0460340680501a02c050e90060040580300202c0f80b00600c0881101e134078e901e11c0788d01e27c0700665e00c0e80300600c0280700e00c0381d00600c0180500601c010e70060187280300e00c0380500a00c0380703256c0c8112065ec8188d0326b40e8107660140181700a0140380501038c02809146024459ab13a024d480934e024548051148440680d01a0340683901a0340680c1ce0340680d0183849c0dd01a0340080700225c0085101a1bc068b901a1ac068c30220a18c809016034010e700837c028111462747a8b909a2a40816101a0340680d0720340680d01a0040280d0720340680d01a12c068010160340680d0760340480d01a034040db01a004068231461143784b2f212c5c84b1861a43440b01a0340680d01a0340383f01a0340680d01a0340683f0020087280c1c20340080301a0306c80d00201c0d89703625c1c86f1922e41c86b022041ce = true := by decide +kernel
theorem c136 : R 136 8 0x1006034058030020308180c1d441c088d508e14c0814b002004008010020040580100600400801002000821021fa00c0880302200c268031aa00c2304b06e00c082ab0184007f8081fa02c0680b0160342580d0160340580b0160240080b0143a40480b01202c0480b0220440784701c124070fb01e261a28010020040080100200400801002004038310020040181b0021fc008010043e4018110061ac0181100429c4483700624981801002004008010020c4018070060040080100200401807006004008010160040182300200c028dd0060040180502e0440b84d05a0d40b8471fe0dc0b8927be0243f8090120140080b0160040580902a02c0591d02203cd180f02203c2380e08e0387b80f1809a40380300e0040383100e00c0180100e0c40680d006030790ed006004038030060107a805022014350b906a014468051820180932f01a02c0380700e00c038070060307580700a2340281100a1405b83500a11c028c100e1491e = true := by decide +kernel
theorem c144 : R 144 8 0x80301a00c0680307e00c0180300a0340180d07e0340180100600c0180622a01c288070a201c3780511a01c61803020bb40680d0044040284d12e2746b97109a2a40811f00e0308880d01a034010ff0fc3cc018022260444e05021a2a0c680901600c0011100c3f4038110221344e84609c42c5416101a0140380500e0340580901a0240380d072034068070160240580500a014028041e2014028050121a40789d01043c048490122a1a280d09a0288680700a0288580f01a1140780f01a03c0780d08a0340680701e09c0180d07e03c0080101e0387d80900602c0780e1ee01c0781901203c0580700603c070ef01601c0780b01603c0382d01601c0b52901a00c0180d00e03406803006004018030060088080709a01c4b8071aa01c6b84d06e01c088030209fc0180d0060040680307e00c018030020088280d00601c0680d0043fc018001da0040180300c4240381100e3502683700e0418c = true := by decide +kernel
theorem c152 : R 152 8 0x80d01a0340680d01a0ec0680d0120140684b01a0340680d0960340080d01a0340684b01a0240a80901a03400809002034348a308a0d4229af08a2ac2283d02a1a2058030184740080d00a00c0080d0060040680100e014518050ae0145688f1560140880702201c0826901a0340680d0760340680d0184740480d01a0340684b01a03400823016034068bb00202c0680d096004058010160445184515a114558450521143d811020f7c0680d01a0340680101846c0696f01a784068ab01a0f4068470020d0dc8070360643180703201c0380500a0140380503201c0e81823201c0e83900e06c0311500a0540281f00a07c0381b00a05c0381822601c0210900e014138061f2014038050120207a80702e024048050320140c80500a0140c8050316b4008090460240280d01a0240280822e0140680101202c0080b00a0040f80100201c0181b0060240b1070124740480301202403809012024468090060340480900e0240380902e01c0481694a004188010020c40080100201c0180300200418831002004038010060040080100600c018002220040110500200c0381c2320740881d2042f44e05306e074543f500e0040d80700201c0380700e0140110300845c0288b00a1305d89d00a22c0285300a2a11e = true := by decide +kernel
theorem c160 : R 160 8 0x80d01a0340180d0060340680300e00c0112500e00c0388f00e25c0385700e2b44783700e044018104fe00c0b80300600c0480500e00c0381703600c0180700a01c0180625200c0412300601c018070120240180700e05c138b302225c138571660dc1381102e041ef80d0060240684b01a0340480d01a0240080424e024048090120240588f02225c058570162b40588f01627c048105ae034018030044a093801004484018010060040180900600c0381100e0440385700e1182e83700e044018105560289280d00a0209180d0120340480d012010908050120240481501200404809012024048090120442880b05e0282d80b05202c3d34501a0340080d01a0340680d01a0440611f01a11c0684701a0dc0683d006118f280d0722ec0680d01a0340680d01a0341f8bb00a01c0680d01a0340683901a0341f83900046c0680d01a0340680d0720341f80103e01c0680d01a0e40684b00201c0683901a0e41c8e30020340081b00a09a8911d002024068070020345183515a2ac1483d022040a5 = true := by decide +kernel
theorem c168 : R 168 8 0x10104c40480425e0240280900a0240280b00a02c0282701202c058050120240480902a0240480902e024048150121ec3d8992b204c958130f604c3d813020f7c0180300600c0080500600c0381d00600c0381d00600c01803006034038b300c4b40385100e0d40283700e0f4018105da01c0380d00e0341c80d00e0189680d0120340680701a0e40180702e01c0080300201c0180700601c0380c23e00c0380300e0142180300e0240480300e01c0382100e01c0380702e01c0381697600c0e80300600c0280700e00c0381d00600c0180700e01c0112b0060189480300e00c0380500e014038070325740c81122a5fc8a8370326c40e8107660340180500a00c0312700a0140492901222cbe97d01222c049290124fc0288a3f60340680224a0144789706a2b47582907a0408f80901202403807012064048010120140380225600c0180901048c048070120140380b1660442880b06a02c7580b05202c1e809050d10958042420240280900600c0881106a1183082907a040b0 = true := by decide +kernel
theorem c176 : R 176 8 0x200c1080300600c0380500e00c0b8030360fc0180300e0140380300e00c0b80826e00c0380300e0240480900e01c138b221225c130cb05e2dc1382f02e041ef80b00a0340680900a034028030020240480101208c0180900203401809016238838c90143240582f0160dc0589f012041811382484004906a2684c04d80700e01c028070060340380426e010910fe1c201034804266010971b90104d4048042660240280900a0240280b00a02c0282701202c0580501202404809012054048090122ec04821046024048150520a07d851024244090150261ec098108420040080100200c00803002004008010044c40080300604401811006044018830060bc4f8370060413f8010360040080100a01c0180100207c0080100200c0380302e0040080100601c018010084bc008030360740280102e0bc0b8110221ac0b88313e0dc0b8107be004008050120540080100a0240080900e0140180900e0140280501227c0489f0221340489f01266c0489f0120416b = true := by decide +kernel
theorem c184 : R 184 8 0x803006074018030060040680500600c0381d00601c0180300600c018071660189f80622a0186980516e01c6c803020bb40180300200c0180300200c1880301a0040680300200c0180700600c0181b00c4fc0312d00e1440383500a234038830060418c1390160140180311e1344e09a0ec4f45481023e02c0280700e0140680900a01c0180900600c0480826e024048070120140480702e02c5911312e0286780b05e0289d80b1b20241434500e01c0280500a01c0280700a01c0e8090160140381d00a01c0280701201c048150120140481900a0140280500a0140c81535c43cbc81219a054b981532a0543440b01200c001350044f41484d0682600d83d02047c0280500a00c048170060240380300601403803002034068050084cc03801006004018050104ec0482821a1ac048350100640483d0120a1b880d00600c0180100600406139006004018010060040180300e23c0384d00e354030940e20dc0381100604155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 8 0x2090128253a208c3082504408c1282305a04c168610465ac1286d0be0d42f82304a08c200210820dc118d104a1b41286d04a1b43601f04a1b4158a50be0d4128250820ac1686d04a2941682b05a1b4128a50d80742086505406acb83203204c0981302805c0988702a14c0981502613c0a8470561742a8150aa3440a8a7026054098a10b80541583305404c19873054044158130ca0a8078131a204c3281302604c508130ca04c438130ca04c278130c95540082300206c0081f00206c0181700206c0181700206c0081b036004008010020c4018070060040080100200401807006004008000160040100500200c028030020140081715205c4981715220c418171b2304708170215ac1888506207c0d81903a074188311a60c40d81b03a0740e83103c0340e81d03a0c00481702c00c0f8190361d46c87507a2a46188310630470875020ecc0381b00e06c0481300e06c0281f00e0640281500e06c0382700e0140280500e0740281902e0140380900e0140380500e0740280701201c048070100040480500a0140280500a0546081507a2a46189f2160546c8151820540859700206c0081b002004008010460040000d00601c0180100207c0081b00a0cc008250060941086100206c0081f03e0040080300e00c0080100203c0080304a004018050060040280107a0f42088308230c208830823642e8e1082042d680a01602c048150160200480b01202c0b80903202c0480b02603c0780901e0241980b02e03c1280b01202c0980b0160941180b02602c0980b01602c0b80b02a0480380b01602c0580b02602c0f83d07a2a46182b2160ac6c82b21e0ac1e82b0518141100504607c3182303c00c1000104207c1186104a0940f82d066084128230c208c0982505a04c1082302604c1482926e144338830ce5549a8370ce0a1e4 = true := by decide +kernel
theorem c8 : R 8 8 0x80e08a03c2280b02603c0504301e0940504101e02c0784301604c0781301604c0782b0b61f42d80b0b617c0585501e02c078590b40fc2d03d0161740782b01e1140782b0560d40785f08a2940782b0540ec0782b01e0ac228a501e1041583501e17c0782b01e03c0785901e0ac0782b01e04c0782501e0ac0782b08009c078130561940784301e0ac0782b01e0ac1503901e04c2c86501e0ac1582936e0342580d0720341d80d0720341d80d0720040f80d0720341c83901a0340680d07e0340680100e0340680d01a0340680100e0340680c0620340280d01a034008050020140f83703e0dc0f83604a0d40f8b70763800c810ad60fc8d83f0760e41c83f0320741f8cf07e0e41c83907e06c0e83a06e0e41f81a06a0e81783b0300ac0d8190c62dc3183706e2e0118351963800b81076601c1c8070720140a8070960141d8070320141d80703201c0380500a0140381d00a01c028190960240380500e0140380500c0cc04807012054048050120140280500a0140281521a0545583719204c1a81505e054e981508d6040683901a0e40680d01a0342580d0180dc0680d00201c0683b01a0e40684507632c0683b00a0540684501a0ec1d80d01a0340680100e0340680d08a0340280d01a034008050020141b8ab0be2342f88d0be0d42f9110fa3842e810b5a01c1c82719601c1c80700e0140580500c0d40280700a0181980f09601c228050860ec668070720141d80707603c0380500e0140380504e0940780701c0b40780508603c0280500a0142180500a10c1b8ab0ba2342e88c0420d42e8b70ba3842e014c361281884b07612c1d02f0960ec118150961142283b0961141202d09612c0984405212c2582502608c098371560dc5c86c03e1b45b8a506c0440839d01a0340683901a12c0680d0960340602b01a0340080901a0e40684501a1140680d01a0340680101e0341d80d0960342283b1960342580d08a034068450880a40680b08a0940680d00202c0580b06e2ac2f8b90bc09c2f8350be2dc3e8e105403b02 = true := by decide +kernel
theorem c16 : R 16 8 0x40383900e0e40481300e0e40283b00e0640283b00e0640281903e01c1380700a0140280703a0140380503201c0c80900e0140380500e0140307701201c040690120140480500a0140280500a0541b81511e14c6404106a05417815182054085ef00e06c0381b00a0540382300a07c0381900a0640b80502e01c0c80700e0140280500e0740281900e0640280701201c0280700a01c0e80500e0240380900e0240a80900a0140280500a0140a84702817c238c90260d40a82f02a0dc0a8c0bb201c0d8270c601c0d80700e0140580500c1e4028060ee0140380f04601c1280508607c3b8070360141381700a05c0381f01e01c0280700a09c0381900a01c0780701c1c40380e0ce03c028050860140280500a1082e88f0ba0442e84c07e0d42e82f0ba0dc2e8c0ce60283a80b012054058080e602c1d80903202c0480b01202c0980f01e0240583b01e114058090160383880b02602c058130241940580b04e02c1280b07602c0a8120de02c0580b01602c1d80b02602c128450160282c8aa0962e4158350564441501b05643c15828ce60283680b01202c0406b01612c04069016024058210120540580f01e024078450120cc0580f0160b40706701602c058130241940584501604c058250241840584501604c0580b0160b40581301612c05813016084058120ae238248c90540ec1582f05627b238010020040d801046004008230020003180301200c008010360041280104a004008010060240180100207c008230160940980304a05c3180104600412801016094008250060941606100200c0580300202c0505511e104268410521041a84105e0ac1b8412ad9740485501223c0587d0161140587d012054098b301608c3e86d0120540988f0161f40484501609c158730120542205f01e0240580901608c04815016024058270101740505b0120540780901c1640483301c15c0780b0260382a80f0560241980b04602c0980b01602c1380b02602c098120a602c0980b04602c0980b02604c8680b02608c4380b04e02c0980b02602c0980b0260482880b02609c279b701212c0484d01603c0580809e02c118090a602c0480b04e0242380b0260202685b0fa0242a80b0560242580b0460ac368090ba12c6880b08a0242580b04e114528090ba1542685b012168258090be1682485b0161542d8410161542d04701608c0585501602c058270161540585501604c05823016154058550aa23405813046344058270161540581301604c058130aa1940585504e284ba = true := by decide +kernel
theorem c24 : R 24 8 0x20c41881f0360641881d0620c41881b0360740e81d06207c1181d03a0741881504605c3181f03a0643a8110ea0bc238f509c214178b70ea361c380303a00c0e80300600c0182100e01c0380300e00c1180506600c1680705a0643a80302e01c0c80303a00c0b81700e01c0380300e00c0780300e0b40180700601c0280500601c0382f15a160518591ea1604985d2221646c8410216b4050a10160240a80b01202c0c80903202c0480b0120540581301e03c048330160640782d0160240580f0160b41080b0260484c80b01602c0980b01602c0580b03202c0980b02a02c098170c602c0582f15a11c7a82a1220ac8882a13e0ac6c82b05186c1009d04205c1309b04e05c138170c60841684306609c1682705a0484c82d04e084138130260b41382705e2b4238d70e423c178b70e60bc3381073a1084b84319a09c4883212a0cc1383304e13c1989104e11c218730b024c2e85506609c198590ba11c138a10542442c8a50661cc3208f0861cc198650861cc1982b0561642e08d056194198330661cc198730e422c198730661cacb8cc1122184388719621c650850c020c688d110e32c438ee10229c438a514a3b83f8a510e21c328640fa194322c10160140480501a0241d80d00a0e4048050060240b80100a06c0280500e0340380300e0340380300c1d40606d00a00406805006014068050060140407b01223c0484c08a0d40482f0123025280703201c0480700a0640381d00a01c0281900e0740382700e0140280507201c0e80500e0140e80703a0240380507201c0e80500e0140e8060f20203980702e0203580900a0640406300a0e40281900a0740281902a0bc0a8b209e3202183502a3030d = true := by decide +kernel
theorem c32 : R 32 8 0x20fc8d83f0760e41c83f0320e41f8cf07e0e41c83907e06c0e8390720e41f0b703a0e41d0b10760640c0ad0c42e43183513a1bc1a83519620c148107660341f80d07e0341f80d0760341c80d0760242180d0760342580d01a0341c80d0760e40680d0020140680d01a0341c80d01a3dc0680d01a0340680901a0340680901a024040ab0460d41183513a1bc250870960d42590b052042cb80305a00c1f80304200c1d8070960141d80704e00c1d80300600c0181d00e0140380300e05c2580300601c0280700601c0181b00e0240380300e00c0380900e0540480700e05c0b0a904e0a41383513a1bc130830260d4138830420a2e180700e01c030b700a3dc0280700a01c0281b00c2d40380700a03c0280700e1141c80501e0140380500e0142180707e0140780508603c0281b01e12c218cf00a0142184214e0141380507210c6783506a1743785c1020d41a85d106164088581658140380700e018588050120140380500e0540281b00e0ec0380700a0240280700a10c0380503601c228050160140380508601c0281b00e12c0580b01612c12805086014218050360141384309e0d41a85d0de1703f82b06a174418590521641a5ef0402bc1081615a0985582702e09c0b0a905a05c2183308605c210a702e10c0982704209c2782102604c2181315e2bc9386f0e41f4578af0e620c3382879200c1080303a01c0c80303a01c0c80303a01c0c80303a00c0e81d00600c0380700e00c0380306200c0180700e01c018070042840180613a00c0380300e0140280300e01c0c0a50322b40c8d612c224178b70323640b810ad601c0e80703a0240980703a0140c8070320140a80703a01c1380700a014028190320140380500e0740480700a01c0e80500e0140380900e0204d80900a0240280500a0140280502a0bc0a8ad08e3584a08702a0bc0a8d902a042cb = true := by decide +kernel
theorem c40 : R 40 8 0x101a0fc0683f01a0340680c1ca0340680d01a004010e301a0fc0683f01a1140683b01a1141c8cf01a0ec038450860340680d01a0340680708a0342280d01a034068070060340680701a01c0382d06a0d42f8350be1bc3e0930fa0d43e8830820430280300600c018030043840388900e00c0381700437c0183f0061140180300e03c0380300600c070d900601c1680305a00c1284500e03c0380300e0b40181f00e03c0381701e0541686300e0840381705a18c088110b21bc2c8350b21181e8370b224c20810c8e0286e80b01036c058090160e40483b0160240580902a03c0480f0120cc0583901e1140580901c3640480b01602c1c80b0960486b80b01602c0980b01602c0584301608c0583901604c0582309602c0980b0260d41a89d0de0a84882b06a0ac1a82b2160ac1465d040354108161a60986882702e09c0b82d02e10c1982705a10c0b84302609c1082704209c0984219a04c1384f09e15c2b8d50de1c84703a03e1cc41867020f7c0180300600c1080300433c0380900e00c038170060640182d00600c0180701201c0180702e00c1280305a00c0582d00612c0382d0843340180304a12c0380b00e00c0381700608c0580b00e05c0382105a184148290b21342c8350b0234150270b255c2000ecba0886582303e18c1181e1920806382103e08c3082504a07c1683305a07c1186104604c128210c213c1681304208c098130520a05e8510ce2bc3308a0700743382881601c1c80709a01c0d80708601c030c500830c0280700a09c0384700a10c030c100e1641c8ef00e17c2c86f00e1640383900a1742d87d00a0ec0383900a1642e86f00e1041c8e700e164038590b62740385f00a1642e8d500e164028430821cc038410b02cc0285b00a01c0285900e1040285900e0b40285b00a1642d8550b42fc0384100a164028590b02f40284300a10c028590b02ec028430b219cdb80d07e0341f80d0720341f80d0720341f8070860341f80d07e0fc0680d07e0340680d01a0040180d01a0340680d01a01c0680d01a0340680701a0340680701a01c030af0362740d8350362741c08906a0d41c883052042b5 = true := by decide +kernel
theorem c48 : R 48 8 0x40680d0960340610701a0340683901a0ec0680d0004140684501a0341d83f01a114220fb01a004070f501a0340683901a12c2210301a0340780d01a034070ef01a0341c80d08a0040d80f04e004068511461f43787d1ea1f45c87d09a1f46181105186c1f83f07e0f8808381fe0e41f81a1fa0fc1f8441f61140d82d08a1141c83f0860fc1c8441da1140d84312e28c7786f1de35c648b91de1340881073a00c1f80304200c018030043e40393900e00c038030060b40183f01e0b4b60f70060fc0382d07238c0183f00600c070f500601c1680305a01c0b81b00e03c0380300e00c0380f01e00c0380712e28c2c86f0b21bc2c8d71922e42c8c3082042f780b01602c040f30160207880b01202c0480b0360240b81309e03c0480e1de024070ed01e02c0780b03603c1680b01604c0580b01602c058270160fc098cf01602c0980b09612c0580b01606c058390a228c3786f0563d41588d05630c2a8110aa1330d8030060840680307e00c0180700601c0180300e0b40080303600c0180d00600c01801006034018010060306e80d0060186a8030060040180500600c010cb00c3ac0382900e13403096088094038829ce00c0b80300605c018390120140380300e05c0181b0060840180307e00c0e80700a01c0180703a00c0d80302e0087280700a01c018061c200c0d8081b600c1d80702e0606980302e01c0480619e0240c80702e01c0b816192098748270503143704204609c4165d00600c0480b0260340183f0060240380901201c168070120640580d00a0140480700a0140480d00a2240380901a024068090103440480900a024028090120206380a1ce02c140c30de0284a80a08202c4f5130020940081b00207c0f8010460040f80302a0140c8030420040f8010020040f80103e0040081b006014018010020007180100200c028030020040080902a0040181f00207c01809006004018090420a41082908e1bc1083504211c0996b04220b02 = true := by decide +kernel
theorem c56 : R 56 8 0x200c1f80302e00c018210060089780700a01c0180700600c1080307e0240980307601c1683919e00c1f80704206c0180301e00c0382d00601c1080305a01c0480700601c018070120240180700e144b78590a2164378591ea15446859186104086050184b40512b00e0140512901e0342280f01e0340780f01a1140380d07200c0782d01a0340780300603c0711b01603c0711500e0240712701e02c0780e21e02c0380f01601c1080f00e05c0580b0220442d89d0b611c2d04b0b44942d8a8bb200c1f80224600c018030044840311f00e00c038210044740183f0060b40182d0060fc0384301e114038390060b40180301c46c0180704200c1280701e01c0180705a00c1180701e0388680304a01c1080705a044088591aa1642304906e164086050020040081b00208c008010020008c8031fa00c0080104608c008230020940080100603c018010020940081b01e0949d11700206c018250421840081b0020040711500200c1280104a00c0780300200c07811022104268410221005984108c11c1b84112591c0280501202c04804226024021110120140481700a06c1987701e014048050120ec0283b0120140281907603c0280e21e0140710d01e0241080f04a024048330120240481701207c198630120241980902e02410811022154260bf06a1542385511a1546085c0299cc1f83f0760e41c83f03246c1f83f07e0e41c83907e06c0e10a20e0e41c10107e0687c8390743cc1d81b07218c4b86312e1bc378c917232c61811020ecc0684501a0ec0684b01a0ec0683901a0ec0482701a0fc0680d01a0341c80d0760e40680d0020108480d01a0340680c1fe0340093901a0340680d0120340680d0103c40680101a08c6482312e1bc3784b1ae12c6484b186044085970060fc018210060840183f0125b40183f00e0e40183f00600c0180303a058858070084240380300e05c13803004414018061fa00c0380300e0240380300e00c0380901200c0380704e044138a30de274138d7192234138a902e042d6 = true := by decide +kernel
theorem c64 : R 64 8 0x41f83f07e0fc1c84b0720f89e82107e0fc2213b07e0941f83908a0e41f81b0ee0b41c84504a0b40d84302228c778571de2b4478ab1de0440881073a00400139002004008010020040280700606c0083f002004008250020041280104a01c1f8390020040080100a0cc038030360042280100200c0380304a0042580300200c0d80108a0445185f05217c5685f15617c1e843052094145ad03606c0f81503e06c0a81902e06c1281b03e1dc0d83303605c0d81f04a04c1381704a05c0a81703e0445189b06a23c5589b07a2440887705ce1c008010020040080102a0040080b01200c0d80107e0040080100200412801006004018250020fc008010020040581301600c0d80108a0040080b04212c0180100606c0084502228c2f8350be2b42f8ab0be0f40984704817ac080307e00c0b80304200c1f80704e00c1d80707200c1f80702e06c0180300600c0e80700a01c0180702e00c0b8030044b40180624600c0380300e0240380300e00c0380901200c0380704e1341389709a274138d709a0dc138a902e042e180303a00c1f8030060140380700601c0e80306200c1f81d23600c0e80300601c0380700601c0e8030620709980307e0089780703201c1c80707200c1f12b0060189080300e05c0111900e0140211300606c0381d00e0740c1370320406289c09e0dc0c8a8c8e0140181701a00c1d80f00600c0280700a0140381700e00c0d80d00a0ec0280700a01c028070084c4068050120340480701a0e40680c23e0147e80500a0140211100a0140280826a024080c313a024238090a60245455500206c0d8010460041180103e0040d8052760040d80302e0040d8010360040d801002004008310344cc0180626200c008010020040080300e00c008010004a40080223a004018050060040180502e0440b81102e1306089d02e1182683702e2a302 = true := by decide +kernel
theorem c72 : R 72 8 0x40715501a0240684b01a0240515301a02c0380d0720140581501a0340580900e008a880901600c0180b01451c0580b02602c038090160540580b02602c0580b00e02c0580902a02c0381701602c0885101e0d40782f01c1640782901e0f2ec80305a008a780308a00c1f80307e00c0b82029a01c2280829601c1c80304200c0180300601c04807006018a480303e00c0180a28e00c0382100608c0380b00e00c0382104e13c0182300e02c0581300608c0382100e0840889708615c2182e0ae0dc21810c8e00c0180307e00c1f80300605c0380900e00c0181f07e00c0114500600c0380900e00c0382100606c0180301604c0180704200c1080701601c0180704200c1180701602c0a80302a01c1080704210c1484709a10c1484308e0ac1b84307a0841460503a0740b8170320640c81d03a2143a82105a0640c81903a0640e81305a09c2782104e0840c8150320540c819122044088510e60d0298371220f43a82e79201402809012024028190120ec028150120140281902a02c0280900a024028190120140481700a06c05805016014058130160240a80504a024048090120240b80902a0240480902e0240a81302211c2682b06a04c2381321a04c1e81508d7640683f01a0fc0684b01a0fc0683f07233c0683f00e09c0683f01a0fc1f80d01a0340680d01a01c0180d01a0340680d07e0340013901a0340680d01a0040d80301a034008030020341c1430725bc1c8350722b4258ab0720f408810b5a01c0380700e0140480500e01c0b83900e018a08070084f40380500e0140d80707e0140580500e0140a8070420140d80707e0140580b00e0840281b01612c0280500a06c0283906628c148350662b4478ab06624c1381104e042cb80d08a0340680d01a0342580d0720341f80d0185040580d08a0340683f07e034228442760340082501a0340680d0720342284427e0340680104a03c0680d00203c0683901a1140082501e09c0080d02228c3e8350fa2b43e8ab0fa0a43e83d0520a30d = true := by decide +kernel
theorem c80 : R 80 8 0x801002014048150020040280300a02403805006014038050105b40414a23c3fc040d101026c04069010581558082d6024021690120140480501201405805016014138090160240580901202404815012024048091760240481428c4e88d0fb0242640906502459c0915e7be088b282303e08c0f1630405841081f0460941281f05a0cc1681f04608c0915f04a0843084f05a04c1082302608c08811022134338830ce0bc4f8370ce041ef80307e00c1f80307e00c0b80709600c0b80707200c1f80702e09c0180300600c0380500e00c0381700605c018022aa00c0314f00601c0180701201c0180703200c0380901200c0380704e23c138970520d4138ad11e0dc1389302e042e181d0ea0741081702a0640c81d0321d43b8202ba0640c81903a060ac81c2a609c1314d04209c0e81902a0540b8190322445981112e0a41a8b306e2441e875020fd40283f00a05c0584500a0fc0483f00a0540483900a0ec0481504a02c0280900a024028190120140415700a02c0280b00a028a580b01601404809012024048150120240480902a0240a80901204c4781112e0a41a81315a04c4781307a054085ef00600c0b80301a0fc0180301a00c0683f01a00c0115d01a0140680d00600c0480300601c0b80300601c0b80100606c01803006004018030185140080300e0b40080500200c018062b601c2880706a01c1780906e01c1e56b0060fc0181700600c0180303a058ac80700855c0380300606c0b80300600c0180700a01c018030045440180629200c038210060940380900e00c0381700607c0380900e05c0481500e05c0381704e044138110520d4138460b60dc1389302e04302 = true := by decide +kernel
theorem c88 : R 88 8 0x801002004008010620040080100e0040080306200400801002008bf8022ba008be80225e0087280606e008062c100600c0180304200c0117d00e0140380300e05c0181b0060841f80300600c0380500e00c0181f07e00c0180f00601c168030060941680701201c0180702e00c0f80701201c1680902a01c0b8070420b43015a2861642885906a1605185511a1644184102191c048030005ac0317a2a84b06e0a00e85d00511f00a014028030060140e80900e00c0180500e00c0080100201402169006014041790105489510701036c040730105cc0400863201c0380500a0140381d00a01c0280701202c0280700a01c0e80500e0240b80701201c0481501201402805032014028050284f89310302435c0a1770281bc0a006816028ba80b012054058082e602c0480b01202c0b80903202c0980f01e0240780906602c0480f02e0240f80b02602c0580b08a12c0581302459c0580b02a08c0580b01602c058170261d40581501602c0582d04a02c0b80b0260a41412509a0ac1a82a13e0a80d82b07a0ac146b50020040080100600401801002004008002d6008b880229e008918021aa0084e06c062008b225300206c00801002014038030020040f801002004018070060040d80100200c03803002010b48010060140b16f02c5309010102c3483502f02c589ce = true := by decide +kernel
theorem c96 : R 96 3 0x10060fc0b80300600c0180303a01c0280700600c0d81700600c0180300e0140380300606c1f8030045ec018062e200c038170060940380900e00c0381700607c0380900e05c0181f00e05c0381704e23c1384c1d6274130a40f60dc138a902e0430281d1ca0740b8170320640c81d03a214678202fe0640c81903a0640e8742f209c1316f04209c1081902a0540a8190322445913712c3a05c82f16e2446c875020fd40283300a0240480900a0640483b08a0140480500a0642580b00a0240280900a0640480501205c0281b016014058050145b40580902a02c128090120240480902e0240a8090120240f83b01205c048150262389a8c81ce0d40982f0260dc098c102a04318 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 8 0x102e33c0b0870420b41081610a0984182702e09c27816102104738400fe0843381719e09c3985d1a209c6681719e1042007d0821603d8410b219c2007904e1541382104e2841086104e1542a07704226c1384f04e13c088100a6274808460420dc808a8c6238c718e319c1d46607319a33c3b0711ce398378d11dc1b4738f00d6294528cd1c61cc718cd1481a45287719a25c5186f0de4946b8c917249461811020f241606705a38c1084f05a080328420c610c1084309e0803082d0ce1002f8410421642a8430421602e8211360b43382d0ce0a82d84114a10c338720b20b43385905610c168430ce0b4368430561602b82b0ca10c338430ce1982a82905014c3791806c078079191059cc710511c6338278cc09a3346787609639c678ef1a2334670491423bc528cd1c61cc338cd14811c528730e41141a83513a1bc9203506a0d492883052041e48e408613c278900822443a8910e80fc3303d14e29c488751227381d8730e40e4338730ce244328651422444882f15a11c6b03606a0bc5b9cd1b2424083c90640cc098130260501881310e0501781302a04c2781405a0ac2e85502a1546881514e04c0a8131421701582b0660a8148330e60a81382b026194150250263440986502604c098a1026194098870261940984f0261901188e0423200f83518a0bc628c0c623300e88710e21c6501b10e32c3001914805c688cb10e32c4d01514a2945201314a1900888710e26c328610ca0dc5583717003c1a99116e63c7000d020f243b00b0c2184308620121380384f0c61b00289b0c62845384f0c61b4360030e61980086d142194278610ca1841e83d15230c41883212364608e1212041e4 = true := by decide +kernel
theorem c8 : R 8 8 0x40082300206c0081f00206c0181700206c0181700206c0081b036004008010020c401807006004008010020040180700600400800176004010b300200c0280300200c0281618a0585481610c198288160840c80e8160155ac1888506207c0d81903a074188311a60c40d81b03a0740e83103c2fc0e81d03a0c05c81702c2c40f81d0321d06187414c2103a06409c0c00d874010ecc0381b00e06c0481300e06c0281f00e0640281700e0640382700e0140280500e0740281902e0140380900e0140380500e0740280701201c048070102bc0480500a0140280500a050608141482083906209a0502081405e0500359700206c0081b00200400801046004000bf00601c0180100207c0081b00a0cc008250060940b86300207c0081f03e0040080300e00c0080100203c0080304a0040180500600401804144254200bd0801fc2005f0800f42e017080012d680a17602c048150160205c80b01202c0b80903202c0480b02603c0780901e0241980b02e03c1280b01202c0980b0160941180b0260485680b01602c05817016054090b701602c0580b01605c0581213c2403e06f05416c1503b0540a4150b505400b0d82216608c0f82303c2c4100af04207c1182504a07c16833042094118230242b41282d026084118210242704707a0da1982c86607009809866154e740b8a102c2a41086704238c108e702e1d4270a704e1cc0a0a504e3bc0b84f05828c1081704e0541381704c2840b86305a0b04f8330842741684213605c3b82702609c1082709e2404c8210c209c0981212e0843082709e09c2781112e0a41a87305c08c1b8730799cc730951c633c6688719a3384984f1ce398488d11dc23c7308d1ce334528cd1c63c04586719a290448671e21cc088a30520d4928ad11e2ac9283d022041e4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x43b01f0c21843086203a1380d84f0c61b00c89b0c62845384f0c61b4360170e61980a86d1421942786109e1900901001c0300500921001802003210001e4 = true := by decide +kernel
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
theorem c0 : R 0 7 0x22d00b8b402e2d00b00000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk book p10u2d7 p10u2d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem c0 : R 0 8 0x100b00402c0080b00202c0000b00002c00000 = true := by decide +kernel
theorem c8 : R 8 8 0x101600005c0301700e0001680202c0000b80002c0000b = true := by decide +kernel
theorem c16 : R 16 8 0x301600c058030160000100b = true := by decide +kernel
theorem c24 : R 24 8 0x44000d17c10c4000b17c10c0300c05a0180502d004020168800122f82180c02e2f80b = true := by decide +kernel
theorem c32 : R 32 5 0x22000b00c02c0280b88002c0200b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 8 0x8070000b00180005a0300b0000000580001600005c0680d01a0082c = true := by decide +kernel
theorem c8 : R 8 8 0x98000580180802c01c030160090040b0050090181080080c05801c0300500e014028041340000b = true := by decide +kernel
theorem c16 : R 16 8 0x22030160060280b0020152c0108060160000480b0070900b00300e01404c8b8b500654858 = true := by decide +kernel
theorem c24 : R 24 8 0x200c018030020340300d01a030630090060302180602e200210170040b40180c05a6900b88002c0000b = true := by decide +kernel
theorem c32 : R 32 8 0x3601c000420000580c8070001080980005a0100d0000860140301802601c038061340000b = true := by decide +kernel
theorem c40 : R 40 8 0x1000c0580780502c03c0201601c00c0b00e0040580000b00116a00816 = true := by decide +kernel
theorem c48 : R 48 8 0x4e000160250040b0130240580700a02c04405c010120580700802c04003816 = true := by decide +kernel
theorem c56 : R 56 8 0x180b02a02c0a80b80002c0080b02804c0b0140240580900b = true := by decide +kernel
theorem c64 : R 64 8 0x20000b8020240b4000160540381602e02c0b00b02e0580b000 = true := by decide +kernel
theorem c72 : R 72 8 0x8b500a014020580440581701605805815017008068168050060080c05900405816 = true := by decide +kernel
theorem c80 : R 80 8 0x80d1680d0218b500a01402805008214790331320446306e06603016033006030218040600b4068b406010c5a80500a0102c = true := by decide +kernel
theorem c88 : R 88 8 0x4029220740f82c8052440e01e059006488168050040e82180500e0081c8060de4880b80606c0b40392206c0d02c = true := by decide +kernel
theorem c96 : R 96 8 0x116a004008020b20080b80116a004000590180cc0604316a014028040b20345a03e0860345a03c0840000b = true := by decide +kernel
theorem c104 : R 104 8 0x24882402d0080e82304300a0081c0440b24882102d0040d8200420840d02004206005c008b50020002c = true := by decide +kernel
theorem c112 : R 112 2 0x4807c1182104807811021 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112)))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 8 0x10020040080100c1bc008010020040080d00201c0080100c3cc0680d01a0300080701a034068061ba0040080100200400804136004038010020040180100c2c40080100e03400001002010588010020040080d00201c030b10020040380100200042 = true := by decide +kernel
theorem c8 : R 8 8 0xe00001043002004008010081b8028000041080080700e01c0280600601c0080d004374020030120040080701202058801002004008070020004d801002004008010020004d = true := by decide +kernel
theorem c16 : R 16 8 0x40200f012024048090120140280900a0740480426a010068090120240080900e074048081e6010058070181640280c05a01c0380700002c068010060340680717601c038010005800401601005c000070040102c = true := by decide +kernel
theorem c24 : R 24 8 0x138080580901102003c0300e01a02e00400803090420068020580600b80c0840540201202200400807012024248081e601c0180301201c0380700e01c0381d00c4200080700e01c0280601c0340380700e00879 = true := by decide +kernel
theorem c32 : R 32 8 0x80606e0302103500c0b4380330a60202c8bf0e2024048090920240480101a0087901c0280c42902e0de014040130020001685205601c028041e406c0480805016000 = true := by decide +kernel
theorem c40 : R 40 8 0x760181c8800b20140302d00c0e4048090120240480301a024030f310202404803002004048081620100b00f00e014038010042140300f00a0082c80606e00021 = true := by decide +kernel
theorem c48 : R 48 8 0x100c1102180700e0140304100e01c038022120140280500806c0380700c0fc03805002034011340020101e01900e01c038070182c40280c05a01c0380700e0181e03602e01c0380101a00c038ba2960140402d01201c0203300a0140280101a0086e = true := by decide +kernel
theorem c56 : R 56 8 0x40582880700410c0301700600c0380301a0240309b00e00c0303f00e0140180d0080a40380d01847c048070080e82780500a0140280500a0088404500a0100f04c0942140380700810c0280609011c0380101a00884 = true := by decide +kernel
theorem c64 : R 64 8 0x1603101c0841802f01a08416c008060301602e8000b60300b06f00201400055018050428040b20102b80501202404013012020790550000402105309200021 = true := by decide +kernel
theorem c72 : R 72 8 0x580d00b0210560d27281505901817c5a80c0501bc008010020040002722c26832917002004000241081601102c0b2000308800b81903391700c148280212a4478328010040782c = true := by decide +kernel
theorem c80 : R 80 8 0x4038700761f82c8bf01202404809002034010b00aa0000104300e034068030000dc0609b00e0081a0040b20043f0320860002a030086030319cb0180b837 = true := by decide +kernel
theorem c88 : R 88 8 0x55092004008010041284d0650920040080208c214048be0a81102c80900e014008bf00c194028040860140280700c4d02a80008010c008010020040306f00e01c0180700600c0680300200c0687900017c0380607e0340380d00c000f280c0b60181e8010180284d = true := by decide +kernel
theorem c96 : R 96 8 0x398010041b02c0750001cc0606a0de0103806d00c1640201700e01c0380700c1c4038020d601c0380101a0189a06e0d60002106d0101a82180100013821 = true := by decide +kernel
theorem c104 : R 104 8 0x3e07a0581e40002d01005c0180500600c0100e1081dc0100c08601c0180300601c0380700e01c0380703a0188f80c0e41c40080d1b42103a06f2a60082c = true := by decide +kernel
theorem c112 : R 112 8 0x448000f40682c0861082082108002e0140180000c050378040fe0140280900a024048080260240480823c01c000100841ec048060860200b = true := by decide +kernel
theorem c120 : R 120 8 0x80410a024008070120204d07804e0082108c116000120580fc204240220b01f844083000230479171001f4030520dc084a913411a0080f0421160001607f00007021 = true := by decide +kernel
theorem c128 : R 128 8 0x7b0180b40303a1221f82c80212200c010390182145f80206a0082c87e066000210070000c02107f0000b02180410e024008070120204d = true := by decide +kernel
theorem c136 : R 136 8 0x70020002505900424c06805006034010481602340080208c164048041280182206f01201c018041242340280408601c02805008478038000801084380c05a01c0380700a0184280700203063 = true := by decide +kernel
theorem c144 : R 144 8 0x80300200c00803002008030550043704b07c0582583d02d0001e40104310201c010500b00002780205a0084a80d00a0340180d00413063 = true := by decide +kernel
theorem c152 : R 152 8 0x9a10c0b04c8001081084d8021302082c08002e0340680d01a00c0008500a0140280900e0240380500831c01801006024008010041f82c8021ba00c048010120040080300a00863 = true := by decide +kernel
theorem c160 : R 160 8 0x8810120240480101a0204d00100e01c0280700601c0380616023c0002d0060084e8020cc1bc018010060040080300200c1808c0ca008848001160002180300025c01807012004000880c200879 = true := by decide +kernel
theorem c168 : R 168 8 0x10120140380500c2940280100a0140280500847c030a50d028c3400f31426c060a301a0340480d00e0340480901a02404809010280b084602e014238090120240480900e024028050020208f8070021c0218bf012024048090120204f0b100a7e816 = true := by decide +kernel
theorem c176 : R 176 8 0xa700e018548070182140601700e01c030a700e01c0300300e01c0080d00601c5d14b0100585180d29e00c4006e14603440043102204048090120205080901031c0180105e0440885006e0a058 = true := by decide +kernel
theorem c184 : R 184 8 0x20240302d00200c0080100a00c0009b0060bc5e81007a0a44c09b0082d4020b01641bc010b10222c05703913026c060af0120240480901a00c008090102b0840ab0202a44c8111e63184d0ab1e429c0881118e2604d = true := by decide +kernel
theorem c192 : R 192 8 0x100e00c0380500a018608070020086e80300600c0680015601c0382f00e1ec0885100c0fc038282ee024048061760185f0b81360240280700a0185e0bb00a0040280416e014021350120140380500e0140280100a014028042102ec028050060083780617601c0380700a01c0180d00c374030b816e01c0280700e0140380301a01884 = true := by decide +kernel
theorem c200 : R 200 8 0x45f80900e03404809012024040c61ba1180b8b5012024048080de024030b500c164048070082d40380500a034020c701201c020b300e0140280501a0106e80617e040628b009a2604d80617a040618100922604d = true := by decide +kernel
theorem c208 : R 208 8 0x8790a622c45921114210648530020305480c108324030a700200037801002004008060de0040080101a01c5d8010002c40280605a20440809006024040c70120206380900a01c028bf00e0140280500a01079 = true := by decide +kernel
theorem c216 : R 216 8 0x8010020040080100203440801000374008010020005a80300026c0387e16410c01803006004068030e21f8588bf00e0240480d006004040b10062fc0180300600c0180219431c008010020006580310200c0080100200c0480300200c0409f006004048083ca034060ab05c324088110ae1e063 = true := by decide +kernel
theorem c224 : R 224 8 0x2004008010020040380100a0005d0dc002024038801701640480100e0144080700e0140280416e0108480900c0b40387901a0140280501a030588010020040305900201016 = true := by decide +kernel
theorem c232 : R 232 8 0x22fc0180300601c0080d00600c010ce1e4154000c00860240380117c1640480500e0145f80619a0140280500a0140211f00e01c0280700601c0380616200c01803002034018710062006380300600c008030e201c008031003740380900e00c0380700e00c0380700a01884 = true := by decide +kernel
theorem c240 : R 240 8 0x200c030a70001640101700e0240380300c2906909b01a008518061a41bc0001705e2f4080710520f0420010062fc01803006034018030043406e = true := by decide +kernel
theorem c248 : R 248 8 0x80301201c018030003785e0da1c0374038001bc2e82c80900a0186e0b80de0240380300a0186d80100a0105b8041e42d06c02d00c2c86b04300c364030b10060086b0d4162034010af00c35037 = true := by decide +kernel
theorem c256 : R 256 8 0x400801002004068010060005880100200400801000214008010020040080100026c008010020040306f01a008628061c41bc0180d00430c030e01080186002d006024018070060086f0be1b83886e = true := by decide +kernel
theorem c264 : R 264 2 0x100600c0180300200c008030603306e801002004008010020004d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160))) (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (cs c192)))) (appendSafe (appendSafe (appendSafe (cs c200) (cs c208)) (appendSafe (cs c216) (cs c224))) (appendSafe (appendSafe (cs c232) (cs c240)) (appendSafe (cs c248) (appendSafe (cs c256) (cs c264)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 8 0x400801002004000050120040080100208c0080100208c0180500a09c0180d00002c0080847a0040080100200c0080300200400801002004008102960040080100200401801002004008090020040000900601401800346004008230020040080900a00c00801002004008010020040080100a00c02803000844000070020040080500e00c0080000a0040080100601c018000060040080300e00c008040020440280452a00400805012044008050060140480700a00c0280700a0140218d0020040080100200404805002004008000060140080301a004028043720040080100200400001006014018010020041180100200c0580300200400803012054018010120213f = true := by decide +kernel
theorem c8 : R 8 8 0x8010020040080100200400801002004008050020040080201c634008010020040080001e00c028030020040080100200c0280300200400809046054018090060040480852a004008010020040280100201c010dd0020040080100e00c008010020040080100a0040014b0020040080500200400801002004010002120040080100200400801002004008010020040080100201400804002000e7803006004018030060040080201a00c00803006014018010060140080639e0040080100e004018230020040080001a0140080301a00402801002010e7 = true := by decide +kernel
theorem c16 : R 16 8 0x40080102e0040080500200400801002004008070020140080306200400801002008032270020040b80100e004008010020040080100200c01803002004001a300200400801002004008050020040180221200400801002004008010020040080501a004048010060c400801002004010043f6004008010020c400801002008098010020040080100200400807002000e780100004400801002004188010020040080700200c18801002004001b90020040080100600400801002004008050020009a801002004008010020140080100600879 = true := by decide +kernel
theorem c24 : R 24 8 0x101a034018000301bc0280500e0140380901a01c0280300e034038020360140201700a014028043ca00c0180d00a00c01801006024018010040740280500600c018223460040482300006c2980900202c008230020240180900202c048050160280a80b014844040190120100b80900a0240280900a02c02809016024058090140540480902a024048090120240481501208c258090120598c801002004008010020040080100200400801002024008030620040080100200804211002004008010020000980300a00c008010020040080300a00c008010020241181500608c0082300602401801012021768010020040080100200400801002004008010020c40180700600400801002008fd = true := by decide +kernel
theorem c32 : R 32 8 0x40480d01810c0280501a00c0280900e0340180501a0301180501a0140280101a0140080d0087ec0480804600c0580101601c0080101601c0280b01602c0580701468c00801002004008010020040080100202400803036004008010020040101c3c8084008030020040001f0040686380901a0300c8060de0140280d0060140e80501201c0680300a0340601f00a0100b807002034028010188440480803e00c0580101601c0080b00e0140580b0140540380b092028dc = true := by decide +kernel
theorem c40 : R 40 8 0x20140405009e02c028090160240080b04602c0280301202c0580b002034011e500a0240a80809812c0480b014124028090160240580b0160240580b01602c0580b0160291e04608a020210410140f81e80a0760281c80a06e02c0580b04602c0582301602c0580a06a02c0580b0140b40580b01602c243190100cc048040620240280900a0240280b00a0240502f01202c0480a05a0240a8090120240480902a0240a8150120240b303006004040290060004280500a00c0380501200c0380700809c038030020140280503a0140080401e00c018030088f015809012034028010120781480500e010138050020240380d01a0145d80500a0040022604a0040080100008842 = true := by decide +kernel
theorem c48 : R 48 8 0x40580501015c04809012024048080d4198200330920040680231a0140581500a0240280900a0140407500a0240280900817c0303f00a0140280500a0140280101a0093f0720e201c02806062014038040de01c0206c0d60140380500c19402807008154020510081301e80500a124020012260140281c65e0202b80900e0101880900a0240280900e014048050081481d80500a014028023f41a40480900a0240280900819c038040ca014028090101381c80500a0140080d0060145d23d0160140480501812c0406301202404809010184048030020240485300e0240480902889c0305f0101740580701602c058090160282d8090160240580a0b202c0080d0047ec020570101502980b00a02c048150160240580b04602c0480b0160281a80b0140bc0580b01602934 = true := by decide +kernel
theorem c56 : R 56 8 0x40280917e2fc058050120040582301a02c0580b09202c0080d00468c0480b0102042980b0160041180b0120040080b0160240280b01602c058490147ec058050120240006f00a0140380500a01c0480500e014028060fe01c0207d00a0140280500803c0280442202c0280900a024028050120240380500a0103d80500a014028023441fc048710160140580b01202c0480b01202c0580a02a02c0080d0046e40280902a0203e80a0f602c0584700a02c058090160240580b0160141380b01602c0580b016029348090120140406d01202c038080860240280504e024028040f2024028040ee0240280504e0240480101a00955 = true := by decide +kernel
theorem c64 : R 64 8 0x20040080900200020084132004058490020040003f0903184b0941260004884900023c0d80011a1484480100201401803002014030800f80f42422700202c0287f00c1e84280100022c0480011214c0080c0703704380810a00041853002004048030060040480b01602c05037016028dc809012034068010902140280500e034038050920140480500e0340380500a2fc0680c102014008040020340280101a01134 = true := by decide +kernel
theorem c72 : R 72 8 0x10082a40680d006004038020a20006e80415214c0080d01a01c0004f0183705380501a01c0104c03426c018880960285285301426c3880b0e22240480d01600c0580b0160282480d0160040582301a02c0180b01a02c0180a47a0004785210e028518521401186380100202405085002024018030020104f85213a024028090101140480839e0004687100202c0580a13410863 = true := by decide +kernel
theorem c80 : R 80 8 0x202c0280d00a0240180501a014010a50120203080d0120040401d0120140480901a024018084a60243880d0e202c0680d01602c0480b02a0340080b0460340480d0160040680a3f6120578070e017c0080d00a00c3f0dd012014068050060202e8010920086e87101a1c40180901a02c0180b0160285680d0160040582301a02c0584900602c1080b01a02c0180a4fe0040487f00e1fc0080b00e02c0480101608c0580a0b200c058010460240380300602c0380b0161240380a5560340107f0042a83780101207c000ab0a60040080b00208c0080900600c0080900a02c05015016028fd = true := by decide +kernel
theorem c88 : R 88 8 0x201403805092014040b900e0240680700a00c038bf01a01c010bd00a0103880d00a0040200701a014018045560105d0b900a0240380501201c028030020085b8050081bc018010082d40280700e00c0123d0120240280900a0343c80211a0140680500a0105980300a0240406d01a0240080800a034048030109fc0680d0060003580010a020588530060304580500a03402805006010348010180a8bb80901a008338010180a04d80500a0140380500a0185880d00e00c0380d00c2a40108900a0103280d00a0040200300a0341c805006014020265ae0240680d00602c028020c600063 = true := by decide +kernel
theorem c96 : R 96 8 0x2004000cf00602c000cd0a6004060c21e6024028081920083780500a0140380500a0240280700e0106380500e0106280500a0140280503a00c0680500a01c0326819602402805012054030c900e0106380500a0240480618601402805002034021fb0103140580818602c0180b01602c0180501602c0580b01602c0580b01602c0580b04489c028070082cc0680700a14c0080903e01c0480701a01c0080701a1e40009b00a0103b80d00a0340200b01a014008045da02c0280501200c000af004304048090101d40180101208c0480901200c0080903e024028050060093f8481760240480d00e008488bf01a01c010be0e6000a5 = true := by decide +kernel
theorem c104 : R 104 8 0x40480500c0c82c80500a0140280900e01c0180500c3606b8050080c40380500e0140280439e01c038090103640580903202c058070160140c80500a02c0580500a02c0480b0143540580b0140bc0580a556024040d700e00c0580b01601c0580b01601c058041aa02c0580a05a02c0380a3f6020698530060306780500e034038070060186580101a368bb80901a0086480101a3684d80500a0140380500a0186980d00e0140180701a01c0380219a014020c701a014028050020100680501a0e40280300a0146d3181a20086680300200c000c50920086e = true := by decide +kernel
theorem c112 : R 112 8 0x8090103ac0580101602c0580b01602c051081d2020738081ca00c0580100e0040580700a02c0580a06e02c0584901473c040e21c037c0580101602c0580b0160288480500e01c0380b00a0140580500a0140280406a014020d50086340480605a0140180501201c020dd00a0140e80500e004028010185840580900e01404807012024038041b600c0280101852c040dc1b602c0580100202c0280100202c05821016028b0 = true := by decide +kernel
theorem c120 : R 120 8 0x10083c4010e90144142980a08e0086e809002024050e700e004021030a60140480700a0240480808a01c04849010790778021c602c0580b01410c010c7016018208020b202c0480a20202c0480a1fe0107680900201c048082943f40580b0043701f8021343e87c0f61e83cc000d70903c0770ed0003ac0080300037c018061003101e8483f60206b80607600837 = true := by decide +kernel
theorem c128 : R 128 8 0x8070120340310b0120340680b0160240581901a02c0580a0b600c0680b00a0640580d0720240080301a029558090fe01c0380b01601c0180b00202c0580a0b202c0380300201c0280b1ba01c052110120202b8060b03640280900a0140080301a0182a0dd00a0340680c1b201c0480700e018290f221200c0280501a0340104d00431c4404b0160188385301426c0487101a01c4480b01a0340580b016028248070020340580b09202c0680b00203108 = true := by decide +kernel
theorem c136 : R 136 8 0x40480901a0340580c0c60185880b00a01406807012034061070120240406100e0040680701205c0480d012004062110104387180b00a0140280501831c060170160240280900e02403805018384028050020309a80500a0140210f00e034010df01a0141f80500e014028010186340310d00e0102f80c2161f858809012014068060ba0184d = true := by decide +kernel
theorem c144 : R 144 8 0x80b00a0140380821848c048090120203a807002014048190120240480839e0088c8090120140680c1ea0140612023c1c88f80501a00c0281d00a0208b80900e034018050184708d8050081c40380101a0140080c44e0140180300a024038030083cc0280503a0140380100a0040618d0084608b80500a00c0281d01201c0180422a0140206f00e0040280500873c0480901a00c0481701043c0680d0120587780501a01402805012020368070020340480101894c0280d01a0083506f00c44c0380422201c0380d00e01c0280d00e03076807002030c6 = true := by decide +kernel
theorem c152 : R 152 8 0x8050041ec0105900e01c0c80700601c0180901601c0281b00e01c0280500e01c0180703a00c0580301601c0380700e0194a80100200400801002004008010020040080500200c188010020040080201c7940680700e01c0680d01201c0683901a01c0381d01a0140080701a0140580500a0103c80500894c0680c05a024021130160340180b0144040480d00a0ec0480701602c058010186e4041250120108880900a0240280900a02c02809016024058090143fc0480902a024048090120240481501208c25809010c0c0280d0104902c = true := by decide +kernel
theorem c160 : R 160 8 0x100200405807002004000e01604b40012b00037c01084252004008001ba0084280100202c018030020006d0b100201c0d80100600c0080703601c0380700200403801036004038030060040580b00e01c248064d20040381f00600c0080700201c0080700e00c0580b00e01c2480634601c0680c0fe0340301e13449c0180500a00c008070041f063 = true := by decide +kernel
theorem c168 : R 168 8 0x4008070360040180300200403805036004038030060040380701602c038063ca0040381b00200c0180100201c0081b00201c0180300201c0380b01601c031e500e0040180300201c0081b00e00c0180100601c0e80301602c0380700c7389c8010003ac0106f00e01c0280900a00c0383100a00c0381700a01c008070020240082300200c0312f00600c038030060009b8061d021c0380663201c038050104d4028062660140381700a0189880b00e0140380500e0640280701602c050e700e0284280b00a0141380500a014028266b600c0112f00200c008030060c4008030020040080300600c00803004390418023f44ac0080b01038837 = true := by decide +kernel
theorem c176 : R 176 8 0x8030045140114300601c0080322e01c018010060c40080300200c008310060040080300200c018010043e84b8025ae00c0113300600c018030004e40180300e01c0180300200c010f812a008e780226600c1880228200c0313b00e00cfb807006008a280229051c0380322e01c0112d00601c0181d00e008930f70043404902500e01ca9371006008a280100200c008030620040180100200401803006004008030603d04880242050c008010003cc00085006008998010060040080100600c01801006024008010060087808f00473c0180228200401801002004018030060009580300601c048010003b8468023ca0040013f0044f09d8010003b063 = true := by decide +kernel
theorem c184 : R 184 8 0x4018010060c40080100200c188010060040080100600c0180100600c0580b0047ec0680307e0340080101a0340180b0020340680301a0fc0680300200c0180b0047ec008030620040180100600418801002004018030060040180300202c058023ca0240013f01201c0080b00208c048030160240380b0144040580b016028e780700200c0180100e0041180700201c0380b01601c0384900c6340080903e0009e8530020040580104600404803006004048050160287f80b01602c0522700201c0d80100e01c0280300601c0081b00e0040080700206c0180106200c018070060040380300c4a4010fc13201c0380722e01c038066e20040381b00200c0180100201c0081b00201c0180300200c0180703a02c0580700e01913 = true := by decide +kernel
theorem c192 : R 192 8 0x801002004018070020040081b00200c01807002000a58090020140d80100a0140080101602c0580900208c0080500600c0080500e0240421100600c0080306200401801006008978010060040080100600c01801006008820a300489c0180d0060fc06801002034068030160040680d0060309b80d00600401803016009088010020140280500a0209a80100a00c018010160240580500e014021b9006008998010060040080100600c0180100602c008010060088109f00473c0680d0060240080d01a00c0313101a00c0080b0020040180300a008dc80100a06c0080500a0040080b01602c0480103e0040280300600402807012020fd = true := by decide +kernel
theorem c200 : R 200 8 0x40612a21e004068030060085880900a0140480b01a034048050020307980701a00c038070160340180701a0340180501a1c40080d00e004061b900e0140c80700e004038882182bc0280500a0146e80500e018c68090e20340380901a0340580b0120340580a15a004068050160640580d01200406211006008978010060040080306200401801002004018030060040180203c2ac011fb00e01c0380700601c0180700e00c0380300e00c0381d00e0140b8022120085380604201c0380700c9fc00807036004038030060040080700a3740080700600c0080500e018830a500601908 = true := by decide +kernel
theorem c208 : R 208 8 0x200c0114500600c008030920040183100600c0180100a0040180300600c018010060c08d80017a00c0129500600401803006004018070020040080500200c018030060140280237201c0382700e01c038030020240380500e0140380500601c3880500600c0312e2302ec038030049a40382700e0140280500e0740280700a01c188090e20140381d00a01c0280628a0208b8070102e4048050120140281900e0740e805008d6c0180225e004018030020040183100200c0080100200c008030020088a0b70047ec0080100200400801002004008010020040280100200c18801002004008021687ec0380c27e01c06803006008898001ba0140280700a01c0480d00e0140180701a01c0113d00a0108880d00a0140280100804c068050060113f = true := by decide +kernel
theorem c216 : R 216 8 0x2020a680900a0240214b0120140480501202c05805016014138090160240480902a0240481501205404809012024048086060440881105e0a42481013601c0380500e00c0380100a0bc028110221ac0282900a12402810346034068030004940008500201c0d80700601c0180700206c0380900201c0081b00e01c0180300e01c0180703a02c0180b00e01c0384900e0197680100e06c0380300e00c0480100e0040d80700e00c0180700601c0180703a02c0180b00e01c0384900e0195580100e06c0080700600c0080100e0040d8010060040180100e018910c100e018fd8030044bc018030060040184900200c1880300600c008030020c40180500200c0180300600c0080306047c000bf00600981 = true := by decide +kernel
theorem c224 : R 224 8 0x100e01c0280500a01c0280700a01c0e8090160140381d00a01c0280704e0240380902a02402809032014028050360e402805030cbc0380703201c0280300e01c0380300e11c018002a201c0080d00c68c038090fe01c0480b01602c0580b01453c0580101a028b080700e00c0380300e0740280b00a00c0380b00e004068062ee02c0180108e000a608500a02c0a80500a0240280300e0140480500601c0284700e00c0080500a0040281b002034018050085294a8062a211c05801016028a780b01602c0580b01602c0080d0146340080103e004008010020040080100200c0080300200400805016000dc = true := by decide +kernel
theorem c232 : R 232 8 0x100e01c0280500a01c0280700a01c0e8090160140381d00a01c0280701201c048150120140481900a0140280500a0140c30301601404805010554028030020240f8090120240080903e02404809012024048030120240a253006200aa8951f25344a84912831c0289512a3e4a61510922505888101202404809112254058f901454c0514f016124058942ee044088110520bc2496613601c0380700e0140380300e01c0380505e014088110d601414805092014b31e500e01c0380301201c0280300e0740280700a004038310160140180300e02c0380101a0191e = true := by decide +kernel
theorem c240 : R 240 8 0x100a014018070120140180700e00c0080500a0c40280100803c0280d0020340280442201c0380300e00c0680700601c048070060240380300e018bb80301a00c068030020340180101200c0080900601c0080900200c011b900e0140c80700e0140380100a06c4415500a0140280500a014028043720243880701202c0280b016028a980b01602c0580b0145840380700a0140280700a01c0280703a0240580500e0740280700a01c048070120540480902a0640280500a01402805030c0c088110220a41784902026c0380700e01c0280700601c0282f00a0440886b00a0a40284900a040dc = true := by decide +kernel
theorem c248 : R 248 8 0x8062c20340182f02204428051052040798062c200c088110221441704f050374348690d05601982931426c0380700e014038022ba034038042be014348690a2010188050520143d1cf00857404809012024048050060240280901a1a43480a2b602c3480a2ae0281780b31489c04159012014048050120140480508e02c02827012028ab809016024058090120c4048090120240a80902a05404809028c0c0180300200c0180300200c0080300a0040100f00a00c0180303868c018010020002c = true := by decide +kernel
theorem c256 : R 256 8 0x5c4018022e6040b78110223cc638981e60440816d0223cc6389813600c018030045c40180301a00c018071e601c088062d60440880718e01c4c1e42dc5b4048042d60240280900a0240280b00a02c058090160540501502a02404815012024048090120240a80904612c0480902e054c235b0085a40884d05c15c1487a1605740380500601c178102ce0402a8290f44240315d00a0a4081650220b82987a1ba030b316501211c0580b0160340580501a02c0515b0160240080b0160840480b01602c0480b0145893f = true := by decide +kernel
theorem c264 : R 264 8 0x80b00a0240680900a034028082fe0240480900202404809012020be8090107940217b00e01c038070222f40882e0d20a44c11f00a0440881105c19c1481016201c0380700e018bd8022c201c0680700e01417805022044358040ca01414805020844038062ec5e4088b102017c148981ba014038110222c42305d052260638062ee0240480901202404809012034088110162c40517501611c0505b016260fd82f0221403f8110521e84d = true := by decide +kernel
theorem c272 : R 272 8 0x100e00c0318d00e01c068022e6014038050220143d8110a2014178040ee014141fb016024068050120140617900a0140419901065c048090120240480901202400809012020ca8090120240480858201402803004648c5811162040398291304240380700e014038023220340380431201408811022010388050520143d1cf00e0040280700601c0680700861c028110221440218f00a0a40287a372014028042e20140380700e018c680d00a024178110a2024088080da024148090f48440882f0220403582913026c0218a3120140280830e014048050120140480500e0141380700861402183002014028043020140280500a01160 = true := by decide +kernel
theorem c280 : R 280 8 0x80d01a0340683f01a0340680101a008b080105e00408801022004088010ac2a41b21101201c011a50220442885708e1486e8710e20243f80b00e0140680b01467c0580900602c0382101202c0580b016028d12110d21a4348ec33a1243409b00e01c0380700a01c5a80300e010d08050d21a4358051da014248050d073c5a809012024048710d2028cf80b0d2028cd80b09202c3417701067404805012014048050120142380901466c0580504e024058090160240a8090120240a8090120240480901205176803006014018070060340281100a0a40585100a0bc0207900a1e8d1 = true := by decide +kernel
theorem c288 : R 288 8 0x8010006c0b882e356044088570f2040791af0f214c4588b24222c450b035614c0180500a010d68042de004000f301a00c008002da0040009b00a01c0280035601c028030020149680d0060105580500a010b5803002010d4805002034018030086994a801002004008010006a40180500600400801002004018050060040080101208c0a80100602401801012021558010020040080100069c018050060040080100200405805006004008010122ec0a98500200c0f80104600c04803002024043190106940180100a00042 = true := by decide +kernel
theorem c296 : R 296 8 0x40180303a00c06803006004068010046f4018030046e0bc80700e0240b807006004011ba47a01c0088900200c048031f82c400881002004008810046e401811006144011b50e20dc0181031a204038090120340488902202c2880b08e0285680a36e02c3d18d00600c0180236a01c3880700601c0180300601c0580700601c0180701454c0380300e00c0380b00e08405807042080d930301a00c0104300600c0180100600401809006004018230060040080d00600c01822372030d81af01a030b981035a0440885705e1e08f = true := by decide +kernel
theorem c304 : R 304 8 0x80b00a0340680900a0340280300202401809002034018082ee00400801002004001c30060140180100200400801006014018010020040481500200c0480300200c04295002004008010060340080100a0340083e2f60040182f0062f401811006158588370060411e8063824cc4592111614c450b03820340680301a010d280101202404809012004068030105dc04871006024058050060040580b01a0240080b0060240580300200c051cf00600c0180100600c0180300200ca780301a0040687100200c01805006008df1fb0020040080103e004001bf0061fc0180100208c5d8010020040180b00600400801046028d180100607c0082300602c01801016029a2 = true := by decide +kernel
theorem c312 : R 312 8 0x4058050120340480501a014041c70120240480901208c04809012024048083ca004001c70121fc0380613600400805012054008050060140480700a00c02807008584038790020240480d012024041c501602c0580b0160040617701a00c008010001bc0280500601c0480d00e0140380500e00c0080500a004021c3002034018043ca02c4480d00a00c0008500200400801002004008010020040082300200c00803002004008050045f8f2 = true := by decide +kernel
theorem c320 : R 320 8 0x1016014038030120140480700a0240480830e01c0180901202403803012020f2801002004001cf0020040080103e0040080103e00400801002044038030020040080300e00c001844fe0040d1cf002004028070060040d80103e0040080100601c01801036004001cd00e00c0080430600401804556010e51c900a0140480900e0140480300201c0280300e00c0281d002014021810060040223d01a01c0380235e01c021c500a22c4593300a4840288b00a148c68110220441482f0a62604d80700e01c0280700601c0380505e014088110a2014148050a60143d1b90160340180500200042 = true := by decide +kernel
theorem c328 : R 328 8 0x100a01c0280501202403805006004011dd00a010c780300201402805006008f280700e01c0380500e00c0380700e0141780502204435805052014248052cc7940280316876c4a8f912a534248941ba01c0380500e2d4018070087640289512a2540294d00a12402894346010ed1d900a0140480500e0140480500e014238070060040281b00a014008050360140280300a010eb29501a0340683f01a034068070060340680d01a2ec0080301a034001b100c6340681b05e06c088113f206c2b0b306cb5c0180304200c0180304200c0180100600c0180700a01c01807002008e7803006008ea807012014b48070060040118a394c0c0182100600c0180700a01c0181700606c0b80300474c038043a201c0180239e05c0418900601c01807012024041c900e0198c = true := by decide +kernel
theorem c336 : R 336 8 0x100e01c0380700c7940380300601c0380700a0bc028110221ac020c700a0a40283c4220040080100200411801002004008010020040080b00a00c00801002004001bd00200c028030006640029500208c008010020040081b0060140180103e0040080037a000f18050060040080101065c0080301200c0081f0060217680b00a00c008050106ec0180501200c048170020240419500602400809012024018010108f4008b500200400801102008ea803022008f08030a22fc1b80302068c0180300a00c0180300600c0396900e0440383700a2c40395100e040dc8b500200400881006008e9803022008ef8030222fc1b8030206340180300a00c0180300600c031d100e0440383700a0440395100e040dc = true := by decide +kernel
theorem c344 : R 344 8 0x40380700a0140280700a01c0280701202c0280703a0140380500e0240380902a0240280500a01402805030aac0380700a0140280700a01c0280703a0240580500e0740280700a01c04807012054048050120640280500a01160801002004008010620040080102e0040080300200c00801006004001b900200400801006034008050187940080100200c1780317a00c088030ac34c1b803078898f39331164844585327c268f380d01a0240180d00a01400809012024048090120240080d006020dc8043ca01c088bd0220b86582907837402811022044170c905224858 = true := by decide +kernel
theorem c352 : R 352 8 0x201c0280700e01c0381d00a01c0480b0160140280500a0640280500e01c008043f601c0381900e01c0180901601c0280500e0140380700e00c0381d00602c031e500e01c0280500a01c0280700a01c0e8090160140381d00a01c0280701201c048150120140481900a0140280500a0640c30301201c0280700a01c0280700e01c0180708e008ce80700c5dc03807012204058070160140c80500a02c0280501602c0519b016028dc80500e01c0380300a02c0580500a014028050084d40180300600c0380700e00c038030620140e80300e0740180700602c0580700601c0181d00a09c0280700a07403807038c0c0380703201c0380301202c0280700a01c0180703a01c0080b00e018dc = true := by decide +kernel
theorem c360 : R 360 8 0x100e0140380700e0040280b0160140280500a0640280500a0140080437202c0280500e0140480900a010f580900e00c048082be0240480501202404817010844018050060040115c3d61a0f48690683641e11f01a020f480500e0240680b00e02c0680501a02c0380b01456c0280b01602c0580501602c0280501202c0a2ab012014038462b20004280700e024048470160240c80b01602c0381d0160140c80500a02c0280500e02c0480b00602c051570160295580704e01c0280500a01c0280700e0740c8090e20140381d00a01c0280703202403808342024028090320140280500a06402805030d140487100a01c0480d0160140680b016028cf80b01602c058050160140280901605108 = true := by decide +kernel
theorem c368 : R 368 8 0x40480d0e05b40080610a02c0480501205402807012014028050020340213500a0140180503a010f7807006010f680c03e014028042d60040281d00a004068044221c4021ed01600c0580b0120240480b0160640580b0020340518c2d202c028030101b8f480d29e034061670fe00c018041ba034011e9006004068062ca010638030060040680307200c018010060c40180d00e0340080d00600c008030060040180300606929 = true := by decide +kernel
theorem c376 : R 376 8 0x100600c018010060040180300200c0080300e0c40080300c5f401801012004018030360011e80105e2f40881021e0a41e0b10087dc04179012018f91f500431c018030045dc008003e6044588343e042c1e11f01a020f880300e0240580b0060040580d016028ba80500202c058030160140180100200c0480b0289fc001711e47bc088c726231c7d0c71e6040f681102231c7d09a3de01c0280500a02c0216f0020186e = true := by decide +kernel
theorem c384 : R 384 8 0x80b016024028070047f40480500c800c51fb0044d40580500e01c02809012014031fe3fa02401803012020c4809012020fc8070120140480702c94c0580500e0140480900a02401803012020c380900a0240b809012024028083c87f40180901201403807002014038030006108f8043fa014028030060140e80900e00c0180500e01c0080100201402183006010fd80500a024028050060140e80900e00c0280700200402805022010d18043f47e40280500a0240180503a0240380300a01c0080100a010c080439e02405803002024028002fe01863 = true := by decide +kernel
theorem c392 : R 392 8 0x80b012014028010107dc02803000664031090160140280300e020fb80500a004048010020240419700601404819006020f280b00a014038083ea014048090020040480832a02402809032020d180300201400803002000c920102081c588342420f0a580300201401801000640ff81040a0441a11d0784d4028050060140280901201c018044060140218f00e0040280700068c0082f0222f4081130520f05880700e01c0280700601c0282f00a044088510084440282900a1e8d1 = true := by decide +kernel
theorem c400 : R 400 8 0x201c01803002034058030020340383900e0140680300601c0580101a01c258070020340680c4a601c0180700201c0680700601c0480300600c0381c3dc6ac0180100e05c0380101a00c0180703c9a4001ed0020340280010a0040080100200400801002004008010020040080100a004008030360040080503a004008023520013f8010020040080300200c00801002004008010004d40081d0020040080700600c0080102e0040080100600c01801002004018030060040281d0020090480100e01960801002004008010008240180500600400801002004018050060040080101208c0a8010060240180101202155811022044171250522604d = true := by decide +kernel
theorem c408 : R 408 8 0x4008010020040081f002004018070060040080100207c0080041a01c018010007ec008010020040f80100082c018070060040081f03e0040080300e00c0080100202c1180100608c0080300a00c00805008c0c0081b002004008010020c4018070060040080100a01c01801002000fb8010046f40080300a074018010060116080700a0640380100e01c7e1f43760140280500a010a580300600c018030020340180300600c4480300601c0e80300e00c0180637200c7e2110121c401807012014018010160340580a36e0140080b00602c0280300200c041fb00600c3880300200c0180300200cc68030060040180636a0040180300e00c0180303489c0180300200c0180300200c0180100600c0080d00601c01803006068dc = true := by decide +kernel
theorem c416 : R 416 8 0x40180300600c008030620340080d0060040180300e00c0180303468c0180300200c0180700e004018030060040080241e00c0080300601c018030060790880300600c0180300600c0180300600c0080d00600c018302ee00c0180300200c0680101a00c008030060040180500600c0181e34600c0180300200c018030060040180300200c0180700600c0120c34600c0180300600c0180101a00c018030060090513500600c0080306200c0180300200c1880300200c0180300200c01803006068f2803006004018030060040120d0060340080d0060040120b006018d1 = true := by decide +kernel
theorem c424 : R 424 8 0x10120140480501600c03801006004020f300e01c0180300e02c0180300e00c0180101a1c4038010060040180637200c0180300200c018010060340080d0060040180300e00c018030346e40180300200c018010060c40180300200c0180100600c0380300600c0d1cf00600c0080300600c0080306200c0680101a00c0080300601c0180303473c008010020040080041e01c008010020040080100200c0380301a0041c80100e0010880300600c008030060340080d0060040180100600c0380300600c0f1b900e00c0080300600c008030620340180101a00c0080300601c01803006068f2 = true := by decide +kernel
theorem c432 : R 432 8 0x801002004008010020240080100201c0110900600c0180101a00c0180101a00c01803002014018070020140080300473c00801036004008010020040081b0020040081b0020140080100606c008010020040022700600c0180700601c018030060040183101a00c0080d00600c0080700200c011fb00600c0e80300600c0080300600c0e80300600c0380700e00c00803006004012110060040325300600c0e80300600c0080300a00c0180703a00c0380300600c00803006018f2801002004008010620040080100e00400803062004008002ee00400211002004008010020c4008010020040083100201c008010060c40080100200113 = true := by decide +kernel
theorem c440 : R 440 8 0x40382700e0140280500e0c40280703a014038090fe0140381d00a01c0e80500e024038083f201c041c90120140280500a0618c80700e0140280500e0140380500e0740480b00a01c0e80500e0140380900e0240a80900a0240c80500a0140280500a0618180900200405809002010e380218e0140080500e00c0080013602c0280d01a0240280d00a00c008090120240480101208c01809002034018083f60340680d01a0140680d00a0340080c1e600400801002004008010020040080100a0040080306200400801004708e780100e00021 = true := by decide +kernel
theorem c448 : R 448 8 0x200c0181d00600c0180101a00c0181d0062240180300e0740180700600c01803006018ea8030fc9a40180303a00c0180300200c4480300601c0e80300e00c0180300a0040180300c74c0187e47a00c0e8030060840180700e01c018030620740281d00601c0e80300e00c1880900a01c0180303e074021d100a01c0280700cc640182100600c0180700e01c018030360fc0180300e01c0380300e00c0b80900601c0b80300e00c0b80700a0140281900e0198c801062004188010620041880100200c0180300200400807006074018010020040180303e00c001fd002008e78010060198180100084400801002004188010020040380100200c18801002004001b900e01c0380300601c018030060040380039a00c0314b00e01c1380700e01c0080301201c0280300e0740280700a01c3f805006014011fa3960191e = true := by decide +kernel
theorem c456 : R 456 8 0x100600c3880300200c0180300200cc680301a00c0080d006018f080100600c0380300600c0d2530061c40180100600c018010066340180d00a0040680300c77c0080300601c018030060691e803006004018030060040183101a0040680300600401801006008d18030044bc0180100200c188010060040080100601c01801004808ee80239e00400801006004008010020040080100e004018310020040018d00e01c0380700a01c0180700a0bc028110221ac0282900a1240281037201c0382700e01c0380300e0240380500601c0e80500e014008070621c402803006018ed80700e01c0329500e09c0380500a0140380500e01c0e8190121c40280703a0140380642606404807010764048050120640280500a0640c80500a061a2 = true := by decide +kernel
theorem c464 : R 464 3 0x201c0380500a0140380500e0140381d01202c0280703a0140380500e0240380902a024028090320140280500a0e402805030c6400801036004008010020040081b0020140080100606c00801002004001cf00a01c0180700a01c0080500078c018050060109a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))) (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160)))) (appendSafe (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (cs c192))) (appendSafe (appendSafe (cs c200) (cs c208)) (appendSafe (cs c216) (cs c224)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c232) (appendSafe (cs c240) (cs c248))) (appendSafe (appendSafe (cs c256) (cs c264)) (appendSafe (cs c272) (cs c280)))) (appendSafe (appendSafe (appendSafe (cs c288) (cs c296)) (appendSafe (cs c304) (cs c312))) (appendSafe (appendSafe (cs c320) (cs c328)) (appendSafe (cs c336) (cs c344))))) (appendSafe (appendSafe (appendSafe (cs c352) (appendSafe (cs c360) (cs c368))) (appendSafe (appendSafe (cs c376) (cs c384)) (appendSafe (cs c392) (cs c400)))) (appendSafe (appendSafe (appendSafe (cs c408) (cs c416)) (appendSafe (cs c424) (cs c432))) (appendSafe (appendSafe (cs c440) (cs c448)) (appendSafe (cs c456) (cs c464)))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 8 0x40081b04618c0081b002004008010460040002500601c018010020940f87700206c0282506600c128170c60040f80103e0040080100601c018010020040782500200c128010060140180100a012688010020040080100008c0080004200c048030020040081f0020040180f006004008010160940980304a0041180104a0040180b04e00c1680100602c0180101602a058010020040d801046004008230020000f80301200c008010360041280104a004008010060240180100207c008230160940980104a00405825002094018250580740080301600c0080b01529400801002004008000360040001900602401801002004008010020940080301200c0080100206c0582502600c1280104600c0580300200c058150060b40080b01502c008010020040080104600400017006024018010020041280104a0040080100603c0180100200401825002004128010060941600100200c058130060040580a7ea0040080104600411801026004118010000540180900600400825002094008250020940080100602401801002094008230160940980104a0041280b04a0480080104a00c0580300202c054a500600c018030060080980701201c1680302a01c0101100600c0180300e0240382d0060940382d00600c0180b05a04c0382d0060941080701601c1680304a01c1680301604c0582501602c0a4ba01c030058230480200381200a0b00182504a0941282d0660b41282504a0480081105a04c168250260494a = true := by decide +kernel
theorem c8 : R 8 8 0x40503f0160240580807a02c098090a602c0480a0760240a80f01e03c0480f08a0241980b01e02c1680e07202c0580b0260481b80b08a02c0980b01602c1680b02602c0980b02602c0980b0252ec008010020040d80100200400029016004008010020040081b0020041280100200412801002004128030120241980301a004228010020040580100606c008010020040080201d18c008010360040081b002004128010020040180100600400801002004008010020040d801002004008010220040181b00200400801002008063870020040081b0020040d80100200c00801002004008010020040580100606c00801002004128010020001a80301200c0080100200400802014e1c008250020040f8250c6004008250020241180104600c1182c0660040080100207c0d8010020001380300a00c0080100208c00801006014018010020040482302a00c1180103e00c04803002024044e7002004128010020001880100207c00801026004058090060040080100200400801002004008010020040081b0020040f8010120040181b0020040001b00200400801004024018090060025280005e0040002d00206c0002b00202402803002000148010020c40081d0020001380300a00c008010620001280004200401805006004040170520080f81d10a0040f80802e0040b80202804803801012022898010020240582901601c008230020240180901601c0380500a0240180700e0240280500e0240480900a0640480901201c0480800a021ad = true := by decide +kernel
theorem c16 : R 16 8 0x80101608c0080700e0282885300e0041180700207c078010460040780104a004058030060040380701e02c0480500e03c0704b00e03c0780f01e03c073c901413c0580902a02c0404d0160ec048190160240580901604c0780f01202c1d80908a02c0480b01c12c0581301602c0980b09602c0981301602c058250160ec0581501602c0580b0160ec0581301608c2580b01604aaa80500a02c0680d0060040204500a0301f80223e024038070120240280900a02c0380700a0340280300a01c0380901a014010470120202180900a0640480901a01c0b8090100f40480503202404809010f240180300600c0180d01200c018030060040180300602c0180702e00c0180300600c0303b006004018250060040104901202401803006091b880500a0140380d00e00c038050120340483b00e00c0380504a02c0580900a0340483b00e0140c80900a00c0481700e0141380f01a03c0780101a0140180501a0140180486e0040582500201c0380a08e14c0380b04e01c0082501e02c1280101e0041280101600c0580100e03c1280701e02c0480500e03c0704101e0142180f01e03c0380f01c0e40780e8c60282280b0120540580808602c1d80903202c0480b01202c0980f01e0240583b01e114058090160382080b02602c058130240dc0580b04e02c1280b07602c0a81309202c0580b01602c1d80b02602c1284501602a9f = true := by decide +kernel
theorem c24 : R 24 8 0x101202c0980a13603c2909901602c0780f01c25c0480f01e1140580f01e03c0483301e02c1680f01c1740780f01e0381c80f01e03c0780f01e03c073b212a078498610160884808f01e02c0708c1160384485301c21c0782301e0940708504a11c0781f01e04c1680f04203c1280f01e03c0780f02603c1980f01e03c0780e0f81c82d80f01e03c2480f01e03c07848a520284180b0260240a80b0102040584b01214c058090160240581301c1fc0780901612c0784501603c0580e0fa02c0980b02602c0980b04a0480080b09602c0981309202c0580b01602c2580b02602c1284501602c095550141ec058080f202c098080ee02c0480b01202c0880902a03c0480e0ea0241980b01e02c0780b0260383980b02602c0980b01604c0580b01604c0581301604c0581301602c0980b0260480e80b02602c095120e01bc0906c0d6048348120cc1940a063066048308120be0482e05b0260482c81302604c098130261240900122604c0984e6320282b80b01202c0405501602405821012054058080a602c0780f01203c048330160b40782501604c0780b01602c0981309e02c058130160940901d01602c0582d01604c0581301602c1082101608405812a260140280b01a0340180009e034028001e6024038070120240280900a02c0380700a0340280300a01c0380901a014010510120202680d00e0ec048050320040481f0120340480901200406809006021ef = true := by decide +kernel
theorem c32 : R 32 8 0x3005f8050120140483700a124048050102f4028110102e85c80900a0241d8050a6024020b301205c0292d0121c05183700a1e40409f0120404d08b0102003c06b0120dc048110100501e0070120ec0484901205c04054ad603c0480901604c0480b01202c048090160840580501202c25809012014048330a6014040890120203b8090120240400501202404809012024048087642dc0580b01202c0480d01604c0280902a00c0581300a0240a0b5016014040b301a0140485301202c0180b0420140680413a0084380901019c068090020200180d01200c0480901a0ec04803012020294fd01e0240080d08a0240580901a12c0080900c264050b10160283280101600c0503b01602c0581301602c0580b01602c050af00202c048090a601c0580b01602c0940b01202c0587101a1c40180b01e0240780e15a0340484501e02c0980101e0940780b01a03c0180f01e03c0707f01a03c0080f04a0340780301e0340780301cf7c030ab0142a40685300602c0780701a03c0180f01603c070a701e0383180d01e0040782501a03c0784900603c1680f01a03c2280f01604c0580f00602c1080f01c2940680f00603a3c0a301a14c0588900e02c0780308a01c0382d01e03c0707501a02c0780f00603c1680d01e03c0580701e0340780b01e03c070a100e039ad80901427c0685213a00c0580b01e03c0480d01e1140680908a00c0582d00203c1280b01a03c0483301200c0180b05a03c0780e0be0340780101e0940680f00603c0680f00603a31 = true := by decide +kernel
theorem c40 : R 40 8 0x80d01a02c0480b00a01c010d419a00c0684901a014018db006010d18090120140480501201c048050160340280900a014028081a601c0280d00a0240280900e0186880901032c06809012024018080260240683b0120242480501a0e40280903201c048170120246d80700a074048050315506b8050160240580501a0241d80500a0640480b0260140180902e014028181aa024028081a6034028090a6024058030160840280d00a014010cf0120206480d01202404801010044068090060240480d0760240180901236ac0803016084010d10a603c0580419e00c0180f0060b40180b00e03c0382101e00c0f80f00e0840380304a02c0480f01e03c0380f01c31c0780f01e03c0780f00a03c0780f0920140280f085294050cd0160206580b01202c0980902a02c040c90160240780901603c058130120cc0581301e02c070c701602c0980b02602c0980b02602c0580b01604c0581302602c0581302613c0582d08a02c0980b02602c1380b04d5ac0580b0120285d80d01202c2980301e0b40480701a1e401091016024048330160240483301a02c258090120cc058090103140180b042024048330160283880d0160040500f01a02c0180b01a02c0180a9fa02c0580f0120340783701a0243c80b01600c0581100202c1180b0142e40685216a00c2380d0f2008470820f41bc068110000f80680d09200c0880d0920082b3f501203c098090160240480b026014048490160240480a186014048150160240580d00a0240180415601406805004234048090120203680d0120040400901a0241b809012124048090060242380901204406809006022aa = true := by decide +kernel
theorem c48 : R 48 8 0x11a23202c041170160208a80b01202c0480b01203c0480b01e1141680b01203c070eb01604c0580b01612c098cb01604c0580b04e02c0980b01604c0580b01602c0580b02602c1284501602a5d80901602c3880d0e203c0480f01604c0480b00203c1280f0160340680f01e03c0707f00e0040680f01e1240680f0020318180701444c0511101a0140780f00e0340680f01e02c0781301e03c0706300e0040680901e1240780d0160ec0780e21e02c0580b01e0388680d01e004063c901042c0580a2120308380f01604c0780f01203c0581301202c0780f04a03c0582d01e02c2580b01e0387480f01e0383080701e0340780e1b60340780f01cf7c0480b02602c0510500a0188180b01e02c0980f01e0388080900a02c1d80701e1140580901e0140380f08603c0580f01e0382e80f00e0b40780500a03c2480f01e0140780f01e03c0748e1fc3f4050fa1f203c050f701c3d07980e1e214c0780b01c3bc0782501c3b40780f04e03c1280f01e0387580f01e03c0782701c3a40780f01c3840780e0f83182d80f01e03c240d909203c0780f01e1227e80a1ce02c040e50160207180b01202c0480b01203c0480b02603c0580f0160240580e1c202c0582104202c0580b01602c058130262440581301602c1380b04602c058130160942280b015294050df0160240a80b01037405815012064058090160240581301e03c0480b02a0386d80b01202c070d901604c0580b0260482c80b01609c0581301604c0580b01602c0a80b02602c0981301602a68 = true := by decide +kernel
theorem c56 : R 56 8 0x40080100206c00823002004118010004ec018090060040081b002094008250020040080301200c0080103e0041180b04a04c0182502e18c008230020940080b04a0041280304a0b00e80100602c0180101602a9480b0160240480a24a0340380b0a60388d80701a034058261f602c0480906602c048090660340583b0120209c80b0120241980b0120241980b016028388070020340280b04e034058010192909b80b02602c0780901a02c1d80c2160e40580901602c0580a26048c06806232034060f81cc2086606f00e004068041be12406849002031b880a26a0240481300a0240a8122660140482700a020988090084840483b00a0240280900a02c0280901612c048050120287b809012054048090120240480902a0241184b0120223180901e04c0480901604c0480d01612c0380903202c048090144bc0480b00a0240580d00e0208980501a0307a809010394048090101b40380101a0241c80501206404809012024068090020325d12c2560140412900a0241d8050383742480900a02093805010490918090084840483900a07404805012014041150e20241c1090f2024028082083cc040801941ac048090320200b8090720242480802e0dc04808a7e0288580b00a0240a80b00a0206e80b01202c0480b016014028090160ec04809012010830f1012024040690120240280501206402809012021c380f012024008050120340580100040c0511f01602c0506500a00c0580b01604c008090160540580b0160288e80101600c0080b01614c0580b016049d9 = true := by decide +kernel
theorem c64 : R 64 8 0x4008070460040380700600c0380104a01c0081b0020040380104a004038030060040380700e01c0380428a01c0380508601c0380301e03c03807092019e480500a0240480900a0640483b00a064048050120840280b01e024028090760142280900a0240214501609c0280b0260142280b02602c0480b04a0241d80902a054248090120240a80902a0241d80902a0141184b012022b580b01e0240480501602c0607b006014001090120240480500a01c0481901201405805012014028070120140414300a014038082820240183b0120203c80900e05c04809012014048090104ec0480879203c0480b0060241d80b01202c0480901602c0280500a01c048090120140313f0120240407700e02402805012064028090120219780a28602c4480d00a03c0680501e0cc0280f01e02c0780308a03c0707500e0040780b01a0240784901a02c1d80901e0cc0580b01e0382080d01e004063c901202c0980b0145040713f00a01c0780b02603c0780f08e0240780f00a02c0b80701e0940580901e03c078090660140380f08603c0780101e0383980f01e0140280e27a03c0780501d23c02805012024048050320240a8050320240280902a0140c80b01e024028090920140c80900a0240a80427a02c1380501604c0282701604c0580902a02c0980902a0240a80902a0240481500a09c0481501205404815012052c0 = true := by decide +kernel
theorem c72 : R 72 8 0x100202c0980100a028ac85300e03c0f80f0020940080f01e00c0080701e01c0780f01e0387780f01e03c0380f00a09c0380f00e03c0735b00c55c1315500e06c0380700a02c028062a60140385300a01c0782500e0940282702e0140b80704a03c0380500e014138070860140380f01e0387680701c2140780500a10c0280500a014214bb00202c128002a2010a714d0a60040380103e03c0082500202c0180300201c0780b01e03c070eb01e03c078070160141380701e01c0780e6e202c0280d01a00c000e70020340280300842404805012014048050160140280d00a00c0280900e03402802296024040e501a024048090020200d80d00a0e4048050320240280300a074048050320340480301102c078050160240580500a0640680902a014028190160140180902e0140281901602c0580501a0140480300a0340280229201c048081c6034048090120040401901a0240180901a0240180894a0040582300052c021490a60040080f0020940080f00208c0380108602c0180300203c0380b01201c0180f01c3840780f01e0140780508603c0280e7660140280500e0340380300e0140280d00e0140c80301205c0380b01e0240280d0120ec0380504e0240280301205c0380428e03c0680f00a0040680500a1240180503a0140680500601247 = true := by decide +kernel
theorem c80 : R 80 8 0x40080f0660040381b016038bc80701e01c058042ee01c0580e2ea01c0080903e004058062c214c0080b00208c05801046004048030060040580900a02c050f701602c0580a89a0040281f00201c028070020040280103e0040280103e01c0081b00a00c0180100a01c0280500a03c0780f00a01402805086014028046b601c0317300201c0d80700c5c40380f00e014018070920140380100e06c0080700e0140180100201c0081b0060041880700600c0080700601c0314b0043d04680700e01c2480700e01a478022dc5b0b5803062008b48022ce00c0380309201c0180306059442803062008b180300c584038030a601c0115903e0081280702e0740381d006068a680300e05c0181d00e008a00f30043404505100e01c245290060140b80500e01c028030060140493b0060140380500e05c0380503601c0180500a0140380508603c0280f01e0140280500857c02805008e1c0380703601c0380f00e0140380500e01c0381900e01c0180700a0240380700a3740380700a0140380700601c0e13f0042240380700e019b880300a05c0180700e01c0680300601401817006014038070060140381700e00c1280500a0140380f01e014078042ba0140280500a10c0280500a014213c900201c0d80100e06c038062b601c0780700a01c0280300e084008070360040180300e0340080100e0040d80100e00c018030020e40380700602c0580700e019fa = true := by decide +kernel
theorem c88 : R 88 8 0x80300a05c0280500e03403803006014048ff006014038070060140280500c4084c80501e0142180500a0140219100a01c0385300a0140284270e01c0381900e01c0d80700c63c0380500e0140380700a0140380700e06c0380300e00c0385301201c038051ba01c0380500a01c0380300e0740580301601c0380700d0840280501202c0480530e0247f80530e024028091fe0146e80f00a024028090760142180900a0240b80508603c0780e2020142280e12e03c0483301e0940483b0120cc0480901205c048330120ec0483301205c04832aaa01c0381b00e01c0280900a00c0316500a00c0385300a01c0080100e010ab80100e00c0180100e01c0280b01c6340280300c62c0280300e14c0280300c624038061fc254038068c602c09807046014138322aa01c0d80504e05c0281700e07c0380700a020c380500c614028070a60140318301601c0280700a09c0381900a01c058070143f40380a12602c0280504e0140280500a09a7380100e06c0080700e00c0316300601cf880100201c0081b00201c018030005440280700e0140280b01c6040280300c5fc0280300e0b40280300c5f07d09100e01a0580100e06c0080703603c0380500e01c0282700e0140380100e06c0080700e00c0180100201c0081b00201c0180300201c030f811e01c033710020140f80101601c038070020040280103e01c0082500a0042380100a00c0180100a01c0280501e03c0280700c5ec0280700e0b40280700a011ce = true := by decide +kernel
theorem c96 : R 96 8 0x100a0140480a33a0240219b0120ec029870120140480501e0cc0280900a0241d80508a0240280900a10c0780f01e04c0284501c2b40780901e0940483b012054048090120240483b0120540282508a0240451300a0140280700a1240280833201c038050320140480701a01c0180701a01c018070122208980c1560140080d00a0e4028050320140280300a074028051ba034028030090dc0280502a0140580501201c0281901a0241d80700a064048050060240b80700a3740280501201c0680700601c0380d00e00c031110182a40280101a014028490060140e80501a0140180494a0140280b112034448030160140280b01a03c0180f0120140780e32e0340284501e0240a80b01e0240a80101e0940780f01a03c070a701e0040680f01e1240180f05a03c0680f00603a4780500a0240580903e0146e80900a3740481900a3740480501e0140481f00a10c04805012064028430120140781301e0940780501c4340282d01c2940780906607c3b80902a0240c81701205c04815012064048330661240480901206404832bde0140280700a01c0280700a0340380500e01c038070060e40380702e018a180d00a018518050060340280500a01c0319500e0119780703609c3180703601c038050160140319500a01c2980500e03c1180704a0142181f0ee01c0d80504e05c0281700e07c0780700a01c0282700e0640280701e01c0704100e0385080f00a0142180500a01402842a7e01c0319300e01c0380300e00c0380703201c0380700601c0180900e01c0283900a01c0380300e074038050304140109b00c11c0380700e019c3 = true := by decide +kernel
theorem c104 : R 104 8 0x80500a0140380d00e0142980301a05c038050120340483b00e00c0380431e0240480900a0340483b00e0140c80900a00c0481700e0140c80f01a03c0280101a0140180501a0140180491e028cf853006030a880901203c0480d01e0240180823600406807006018e780d01a00c009c50044640080d00e00c0310901e0140580901601406809076034028390160140180902e0040282301602c0280d00a0240180500a0340280229e0240411701a024048090020201180d01200c0480d01200c044630120240380900a0240219f00a014068050060140380501a1e40114d0120208a80d01202404801010084068050720240381701201c0180503a0240381701a0240180884201c0380703601c118050120140381700a01c0b80500e01c0d80708602c0780500e0140c80700a01c058230160940281f00e08c0281902e0140b80704602c0380b02602c058130160140282700a0140280504d4a40280902a02c0280b01a02c0580100a0240780d01e00c0480b0146740680b00a02c0080b046034058030160340580301603405803014d6c0380700e01c0180700601c0381900e01c0780d00600c0180700866c0680703a01c0281900e01c028190020181280700a034018030061c40687100e0040680700601a10 = true := by decide +kernel
theorem c112 : R 112 8 0x40382700e02c0380504e01c0b80500e0141380702c67c0380507201c3c80500e0140e8062c60140481500a0e40381700a01c0b80503a01c0b80a24a01c1080a17602c028270140a40283900a09c0281d00a09a9480700e0240380d00a0e40680707e0140380300a0740080706201c0380300e00c0380701a00c0180301a00c018022460305c8070020340380300ce740280634601c028050320340383f00a020d080700a0140c80100e0740280500a01c028070120140480d00e0140180701e034038022c20140212101a014028050020101380d00a00c0248f00a014048090120140c8090760140c80900a0240b80503202c0280900a0241d8050320240280902e010af80b00a02c0980504e02c0980b01205405813012054048150120240481500a0640483b01205404817012052aa80500a0240480900a0640483b00a0640480501205c02819016014048050120ec02819012014048170085740580501604c0284501604c0580902a02c128090760240a8090120240b80902a0241d80902a0240b8090295540280500a01c0680700601c0280901a0241d80700e0140180700856c058090120140680907601c0281901201c028190060240b80700a0640780d01e0140080d00a00c0280501a0e40280300a0146d4e700a0140a80500a0140380d00e00c0380b00a0240280d0120ec038050720240280301205c038050860340380503200c0481700c47c060b100a0040280500a0140680500601226805066014048090120140c8090760140c80900a0240b80503202c0280900a0241d8050320240280902e010c880b00a0288e80504e0285780b0120540504901205402819012024048150120540483b01205404817012052b5 = true := by decide +kernel
theorem c120 : R 120 8 0x80900a0240680d006004058050186e402800262000a580500a0140280701a01c018070160140480700a0340483b00e0140c80900a00c0481700e010b880b01e024038050320340483b00e0140c80900a00c0481700e010db80f01a03c0280101a014028490060140e80501a01401804b2e01402809012024028190120ec028190120140481700a0640580f0120140c8090760140c80900a0240b80436a02c0280b0260142280b02602c048150160940483b0120540a8490120240481702a11c048150120ec0481501205c04814b860141980501202404805032024028190120140481700a06c058050106640280900a0240280902e010d980b00a09c0512f00a0286180b01205c05825012054048150120240481701207c0a8630120240a80503206404817012082cb80700e01c0180709201c021ab00601c0382700e01c0382700e034018030060240380d00a0e40180703a0140380300a074018062d20243880d00a0e40180703a0140380300a074018063604b4060c100e0040680700601ab580900e0140c80703a0642480500e0140c81435201c0e80704e01c0280500a0e40381d00a01c0281d00e0740487100a0e40381d00a01c0281d00c6bc0412b00e05c040bf0120140c80805e0141c8050320140e8050315540480700a0240280900a02c0280500a0340280300a0240380d00a008b38090104a406809012024008080560340283b01201c0b80900e00c0281d012018d680d01200c0443700e060d51a900e0240381900a0540381d00a01c0382700e0140280500e0740280700a0740383101201c0280700a01c0281d00c69c0412700e0205e80900a074041a500a0140c80703a0740281d00a05a7e = true := by decide +kernel
theorem c128 : R 128 8 0x40380700e01c0280500a01c0e80507201c0e80503601c0e80700e0240980500a01c0283900e0740281b00e0740480700a01c0283900e1e40281b00c5f4048070120cc0384500a0640484500a0e40281900a06c02818aaa01c0d8190c601c0c80700e0140280500e0740281900e0740c87500a01c0381b00e10c0281500a0940281f00e0640281902e0140b8070320240380500e014138070f20140380900e0241980702e0241980900a0640281900a0140281900a062f780501a0340180026e0040680d0060007980700e01c0381900a0240283900e05c0280700a0740381700e01c0580700a0e40381700a01c0281d00c5ec0580700a09c0382100a01c0282700e0840581300e084058130160141380b0260141c80504e0140e80504d5540380700e06c0381900a0240a80500e05c0281900e0140380703601c1280b00e0140380500e05c0280700a0540582500a07c0382700a0640b80502e01c1380b00e02c0980701604c0580500a014028050320129480b00a020d180d0a600c0580500a03c0680f08a03c0180f01c5e40580f0120540580501a0241d80f00a064058050060240b80f00a0640780e26a0340780f01e0040782501a03c0180f01a03c0180e9ce0140280b012024028190120ec028190120140480503202c0780900a0241d805086024028090085dc0580501604c0584b01604c0580b0160940483b0120540a8490120240482d0120241d80902a0141184b0120229f80a37202c0480b0106840584b01214c058090160840481501603c0780901e1140483301603c0582d01c5d40580b01604c091330161140581301604c05813016094090330161140581301602c0582d01604c0584b01604c0582101604ae1 = true := by decide +kernel
theorem c136 : R 136 8 0x80500a00c0080300a0240180700201c0280300200403805006014021bb00a0140380500606c028010120bc048290221ac048ed0120a4048490120f1d98030060240180700601c0180300600c001bd00201c0880702201c0880705e0a48580709201c492690060740180500601c0e80300e00c0181700601c0380700601c0180500601c0183100e00c028030086ec0280706200c0c82f0320440886b05242c0c8490320f1fa8010006f40881109a15c179450920407980500201c0280900201c0280100201c02804376004028010120bc048110221ac04857012514048490120415580837a024021bb012014048050120140580501202c0580504e02405809012024048090120240a8090120c4048110220442681305e04c1481309204c083c900a014048090120140c8090760140c80900a0240b80503203c0480900a0241980508a02419805012054028250160140584b00a09c048050120840518101212c04815012024048210120540484b01205404821012052aa80700e0640380700a0140283900e0740280700a0740381d00e0640380900e0141c80703a0140380503a01c0e80900e0141c80703a0140380503a018bf80906601c22809066024028190120940283900a0640281d00a062b5 = true := by decide +kernel
theorem c144 : R 144 8 0x4041d5012014048043a60240280900a0240580b00a02c0282701202c0480902a0240a809012054048150120240480902a024048110220442681305204c1781309204cb343701601402809066014048050120140180902e0040281b00a0140380300e0142380500e00c0080638e014008050360340280500a0040680300a014833b300e060e81cf00e0240381900a0640a80700a01c0281d00e0740c80704e01c0280500a01c0280700a0740381d03211c0480700a01c0e80500e0140e8070620240380838a0240281901207c0c88500a0140281b0720140e805032064835c300a06402809016024021cd012014048050120142380f00a024028430120140480503603c071cb01e014071c301e024078330120cc04833012024048330660240480903e0ec0480906523c0081b03618c0081b00206c008010020040083100601c0180100208c0082500206c0f8010360140b80703600c0b801036004008010360040d80500e06401801002004078010047040080500a00c0080300944c0380700e01c0c8050120140380500e0140381700c7240380b01e0140381700a01c0280700a12c0a80700a09c0380504e01c1380b00e02c0980b00a09c0582700a0140282508a0140282694a028e380b01202c041c5016024058090160840484701603c071c301203c0483301603c0582101c7040580b02602c0980b01604c058230261840584502602c0580b02602c0981301602c0582508a02c1080b026048df55501200c0080037a0040881109a3b4178290920f09a = true := by decide +kernel
theorem c152 : R 152 8 0x101078c04805012010f080900a0240281501202c058050160141380901602404815012054048090120240481501202408811022134098290260bc09849026041fa80700e00c0380700601c0e80b00a0140180301601c0289500a3e40289501e0d4021c900a1240292e4fe01c0380500a0140381d00a01c0280701202c0280700a01c0e80500e0240b80701201c04815012014028050320140280502a1a43484d0260d40a1df02a1240a83c8160140280901202402819012014048050120140c80b01e0240280900a064048050120540280b02609c0280b00a02c0980b01604c0a80902a0240481501205404809012054048270120240a4a5002004058003aa00408811022158e382f0920409a80500207c008050120540080500607c0280900e010ed80700a0140280501077404811022134048570120bc04849012041818050160540280101207c038050120140480101201c0280100201c028043a60040280500606c0280905e0240881109a0242b80838a02424809020e74011da3b20040580b016028eb80b01602c0580b12a254078f901e534071c301e2540784901e25134 = true := by decide +kernel
theorem c160 : R 160 8 0x8070121fc0380901602c0580b01602c051d70164744a80f1f2038f380f06a038e580f09203cc426901201c008003aa01c00811022134a382905e1241e14b002004028090320040080700e0740280700a00c0f8070120140480700a02c0380300a014028090520241481109a024a380905e02424809078e1c028050060140080300a0740280900601c0080700a00c0080100e0140180500874c0280500e0140181b00a024178090520443580928e024148090920241e3df01201c0280700a01c0280700e01c0180300478c0281100a044028110520a40282f00a124028924d202c0380900e01c0e80500e0140481500e0240280900e0140580700a014028050120a404829022134048290120bc048490120f19780303a00c0280303a01c0e80300e00c0181700601c0380700601c0180500601c0183100e00c028030087840280700e064178190220443582905206424819078fd40180300600c0e80700a01c0180700600c0180901601c0181b00e00c0380300e05c018090060240a80900e01c138690d2134131e50260a41384904e0f1e4 = true := by decide +kernel
theorem c168 : R 168 8 0x80300600c018030060640380500e00c038170060640180300600c0380500e00c038170060940182d00602c1080300e0b4018030360fc0380902a01c0180702e00c1180701201c1080902a01c0b8070420b4305290060140180300200c0180100a00c00803002018f680702201c358070ae0241b80725a01c4f253002004008010020040081b0120140180100200400803002014028023d600c088030a200c2b80308e0241b80313cb5c0283300a0240480900a064048050120140281902a02c028083d2014048050320240280902e0140d8150c602c02827016014051dd0160240a80b0460543180902a024048090120540a8090120240a81501205c0481502a242c080700e01c0180900e0140080700a00c0381d00a01c058050060140180301601c0289500a3e40289501e0d4021d100a1240292e65e01c0380500a0140381d00a01c0280701202c0280703a0140381d00a01c0481700e0240380902a0240281900a0140281512a2544a81306a050e7815092054c43f500e0040380700601c0e8030061f8ed80700e010f480512a0147c94906a0144a8050920149725300e01c0c80700a00c0280700e01401801006008ec80700a2540289500a3e4a48350087340284900a4b94a = true := by decide +kernel
theorem c176 : R 176 8 0x40080037a0340881109a15c171f10920408480500201c0280900201c0280100201c02804376004028051760140180905e024088110d60242b8083de02424809020bb4051f1016024058083de02c0480b01202c1080902a02c0780f01203c0483301603c0582101e0940580b01604c098d301602c0980b04a0480e80b01602c0580b05a02c0980b02612c0580b04612c0581302544c0780500a0240480d01a0240680500a02c048030020240280b00a02c0481500202c1180b01602c0580100602c0080d0060298c8090060040881109a0d41704f0525107980500a0140180301201c0180300a01c018010020140080500a034018050120bc048290221ac04835010134048290126f98180703201c038070120140281900e0740280700e0741c80700e0140280503201c0e80500e0140381901601c0281900e09c021ed00e014038050120240481500a0640381700a0640c8050092940181700600c0180307e00c0e8090720140380300606c1f80300600c0180700a01c0180702e00c0d80300602c018063d600c038210060940380902a01c0180702e0640181f00e0240481501207c0381700e05a94 = true := by decide +kernel
theorem c184 : R 184 8 0x4032170108540580701602c0580b0160240a809016029098090160340581102203c5880f08e03c0880e0c603c1480f130c09088090fe02c0180b0160240580d01202c0480b0160440880f0a203c2380e0ea03c0880f05203c3d27f00e0190720d00a0190580500e0140380500e0141380717602c0380b0160140582700a0141380500a0140282702204419209022044198f306631c198987920110380840880c0580501602c028270160240a80b01602c0580901602c051f701a02c0881101c8040781101e0bc0706101e0a40787a6b6014041fe3fa02c0280b0020145d80901602c028270160140080b00202c0881101e0440785101e11c0705f01e0a407810606020fd8090087e404805012014048050160140580504e024051f701202c04809012054048090122ec0480902a1a4348690a2048fa8120b204c148130f4f2400801002004008010020040080100a00c1780302200c358023e600c2b80906e00c0822700600c01803006008f980701201c0180704200c0a80300600c0180701201c0180704200c1280300602c1681300600c1282c03a01c0580700601c1680304602c0580b0260b40382d05a24252 = true := by decide +kernel
theorem c192 : R 192 8 0x10108e4048050120111b80900a024028090148d405805016014138090160240a809012054048090120240a809012024348690d2134098ed0248cc098490261a1fa809012014042250120240320f0120240280504e0240280504e024028044620240280445e02406809016044088510160440582f0141c4058290161e9d980b00a02c0280840e024048090108890d20c3f6030de8110220440881102211c1707a0de0a414811130a540280b02a0140280902a01404805012014048050120110b80700e0140280500a0140280d00a021168090220442880908e020368090520243d3864548a40380444e01c028063f20140380444888c0280700a01c028064308440320b008814021ff00a0145d8050086e91082f022044088500f01ac148290221e9fa80b00a0240280900a0240380500e0140380501a0140421f012044088510120bc040770120a40487a4fe0210380900e010fc80900a0240280900e0240280900a0190180501a014048290120a4088510120bc040690120a40487a6048740480900a0240280900886c0380443201402805012018fe80500a03402805012044048110221440482f01019c0482901204197 = true := by decide +kernel
theorem c200 : R 200 8 0x494924058090160212380b01214c058090160840484701e03c0780901e1141680901603c0980e14204c0580b01604c0920901602c1080b04a0492280b01604c0580b0160b40582301602c0980b04a114058210160b409242b02004008010020040d8010020340023f0020040180100201c008003fe00c1780302200c0880302200c2b09f06e00c082ed0020040580447a019208110221442b8470a60409a80d01a0e40680d01a0340680d01a0340623e47a0340080d00c7f40081100204400811002044008570020b84e8365ae024048030008e40881109a3b4170830520408f80500a01c0280300e0111b80900a01c0180700a014408070060040080500a00c0280905e024148110d60247680810202414809050d140080100a0240a80100201c0223701201401805012014048070060144080700a02414809052044288091da024178090a60241432f00a024408810160140580100a02c0180b0148d40080b1120440723b01e1440782f01c1fc0782901e1e94a = true := by decide +kernel
theorem c208 : R 208 8 0x40180300200c0180100601c002110060040180100e0bc0381100e1ac038561460dc0381100e0413480b004954088510ae11c2981113c3740080100200400801006014018010020040180100e1fc018110060440185100615c0182f1120dc0181052a0040081f0020040080100607c00801002004028024a600c0880309a00c2b80305e0243c8030209a40024e49a0040080700e0192820f02092c088110ae0bc3c81031a004008050020040020d022041248110ae0bc3c81029601c008070060040381b00093c0180700e0040d80100e00c0d80100e0040380700c82c0380505e0140880448e044088050ae0143c805020dc40380703201c0280700a09c0380700e0192680300e01c0380700a1e40281100a14c0881100a15c0282f00a04160 = true := by decide +kernel
theorem c216 : R 216 8 0x40280103e0040280902a014028024d20140180647a014028084ce0240881109a0242b80905e02429809020aac0080100200400801036004008010021fc008010022040182f00604401263006144018290e20dc0181052a0243f8030fe02c0280300202c0580101202c0a801006024058030164740880f09a03c7680f05e0385680e4ca03c4f2ed00600c0180304200c0126300e2240380300e084018470060b41f80300600c0380f00e00c0181f07e00c0182d01c8ec0180304a0b40380f00e00c0382d00608c0380f00e0b40781300e0b4162609a2004001db00200418801002004008010020012d21700600c0281b0060040125f006044018b100615c018101560dc018106060040081f002004008010020040d80300a00c0080100200400801000850ec80302200c0880316200c2b80308c2a41b803020c640080a3b6004028030fe0112e81116215c238110a6040b08010020040080100096c0187f006004008010020040180b006004008010149640080301475c0180100602c0881105a1441625705a1185383705a041d9 = true := by decide +kernel
theorem c224 : R 224 8 0x10020240480249a0140280300a014022870120293c88b26602c4580b24202c4580b0a602c452530020040480050a0413b81102215c1785302047c0080700e01c0080100e0114180100601c0280700601c0180700a0bc0227500a0440885100a15c0285300a279602810120240527f01202c0480b01202c0280900e024028090660140427d012024048084f6024048090120cc048085ae0293c277016024058084ea02c2584501202c042670120542580b110974042550121e4052410160813927101602c0521f01602c0980b0489b93680b01602c0580b05a02c0880b01602c1184b01608405812a26004008010020040f8010009a93480100200c068010020040081b0020040081b006024028270060340083843a004018110062f40181100615c0182e16e0dc018108160040081f002004008010060040080c436004018110060440181100615c0182e16a0dc018104a60040d80100206c00801002014038030360040026b0020040080300e0040080300e00c0023f008864008030360140b82f02e0440886b02e1585983702e041ef = true := by decide +kernel
theorem c232 : R 232 8 0x80700206c00807008a740080700606c03806534a640380700a01c0280700601c0229700a0bc028110221ac0285700a1240281065e0040f801002004048050060040080100493c018010020040d80300a064018010720694a80844a004018090420bc08851042044108561760dc108107660040080100200c008030020040080100088c018110060bc01811006044018561720dc018104a600c0b29252200c0b80304200c0b80851e0141780704e00c0b80304200c0180300e0140380302e00c0d8170ee00c0180700a01c0180702e009468165160211080300e05c0181f00e02404811010a240381700e05a9f8010020040080100206c018050060040080100200401805006004008010120540080901200c008030120840881109a0842b82105e04c1b821020e740080b01201c032810221440885708e14c4f11f016014048050120140480700a00c0280700a014028084fe024088110a20241480905e024298090f49fc04285012014048045060240280900a0540480b0160140580504e0240580901205404815012024048150120240480901202408811022144098290260bc098530261ea10 = true := by decide +kernel
theorem c240 : R 240 8 0x5660240080500a0240a2b100e0115780500a0140480700e0140280500a024088090220442880905e020648090520241e30301a0340680d0720340680d01a0fc1c2950020194380d01a0341d80d07e0340680100e0340680d01a0012880d01a0111780d0020140f81103e0440885103e15c0f82e18a0da2680301200c008050060040580300200c0080300201c0880709a01c2b80705e03c1b80702201c08269002004008010360040080300a00c0081f0020040080100601401801002004018090060040481500200c048210220442682105e0842b81306e084083b30060b40180300600c1083f00605c0380900e00c1080303e0fc0180300497c0181700e0240380300e084012ad040aac018210060840522d00601c10803046018f680b05e01c1380304200c1182100e02c05813014aa40382100e082d6801000a6c0080103e0040080103e0040080100200c038030020040080054e00c0280654a00c0022b004a4c018110062c40181100615860837006041d9801002014032990060040081f0020040080300e00c0081b0020015180300ca84018010088a40080300a05948817022044088170ac2fc1b817020e740280700a024038030020140180700a0111380300201401801010a3c048110221ac048570120dc0429f01227960 = true := by decide +kernel
theorem c248 : R 248 8 0x20040d801036004138010020040080057600c038030020041180104a0040f80103600c0b80703600c0b80103e004008250020040180703200c0080100203c128010060940080300a00c008050093440780901a03405809012024052b50120340480b01202c0280700602c0580b01600c0582d01602c0580900e02c0580b0120240180d00e02c1080b01604c0380902e02c0481489a004008010020040f801000ae15b80100200c068010020040d8010020041880301201c0e80301a0041f2b30020040080302200c5e80302200c2b80305c35c1b8030790840080103e0040080100200c0080100203158801002004018110060440181100615c0182e1aa0dc0189252a0040d80100206c0080100201403803036004002b90020040080300e00c0d801002004018070060041f80455e0040181b00206c0181b00a05c17817022044358170ac34c1b8170791e4038010360040280900a014012b700a00c0280700e0140280500a0215a809022044268090ae024178090a60241e2d7012014042b10060440881105c3341489302047c0280500a0140380501201403807008abc0380500e014028050020340280500a0140281d0120bc048110221ac040cb0120a40483d012041b8 = true := by decide +kernel
theorem c256 : R 256 8 0x100600c0180300e01c0380306201c0180503a00c0380300e0740180b01601c0d80300e00c0281b0060141380500e074038190d2064248690d20cc988185860647d40b00e01c0280500a01c0e80500e014038090160140380500e0740280701205c0380900e0240a80900a0140280502a1a43484d0260d40a2cb02a1240a868792014028090120240a8050320240280900a0240a80503202c0780859e0140c80900a06404805012054022cd01604c131e500a09c0580501604c0580902a02c0981508e0240a80902a0240a8145960240a8090120240a80902a0240a80902a0548360504cb240a81502a0640a81902a0642381258cb140c2c302a0640a2c102609c09233026054092bf02a0540a81502a0515e30301200400803022044268ed05e0a424810212014028010060140480700200c0280100201c0280503a0040280500a01c0080905e024148110d60247680905202424809050c640180300600c0380300e00c0180702e0040181b00600c0180300200c0080300600c008030060040280300600c018da5da00c0c80300600c0280700e00c038190060c40182700600c0180700e01c0180703a00c1880300601c0380700601c0e8025760240c817006018f98030044ec0c80500a0140c81900e0740381703236a73 = true := by decide +kernel
theorem c264 : R 264 8 0x80500a0140280900e01c0180500e0196d803002014021f900e014042dd0120a43486b0120d4040dd0120a40483c5ae01c03809010b6c0580903202c0580701602c0381d0160140c80500a0140580301602405803016028fb80b0d21a4072d901e1a40783501cb54070db01e0f1ef80a5ae02c0481501602405815012064058090160242380b02603c0780906602c0a80e5aa02c0480b01e02c1382101604c091f501602c0581301602c0580b0160540581301604c0986301602c094d101201c0280700a01c0280700e01c028030060091c80700a1a40286900a1a414835008b240284900a5014a80303a00c0281d00601c0e80300e0740180302e00c0380700e00c0380300a2040380306201c018050060111b80500e01c0c2d30321a43486b0520d40c8490320f20580700e0244080b00e02c0380b00a0640280500a02c0580b0148d4058890d20396880f0d203c1a80e58e03c2480f078bb40180700a01c0380300e00c0d80301202c0580500a01402805032014028090d2024e380f06a021678090d202424809280c0c0380500e01c0080700a02c0580500a014028050121a40484d01e0d4042c50121240486901250134 = true := by decide +kernel
theorem c272 : R 272 8 0x200400801002004188010020040b8010020041880100e00c00803062004008010060040080305e00c088025c200c0880306a01c3c803078dc40183b00600c018210060097080700a01c0180702e00c0d80305a0fc018030060240980500e00c1f80303e0fc0180301e0140382d00601c0b80304a0b40380900e00c0381700607c038090120b40481f00e05c0382105a182c080900e0440884d05e0a073829078374028050020240380500e0040080500a074028050120bc048290221ac04829010394048290120f13480b01201c008050120240480700a01c008050120a4048290221440482f01038c048290120f12980300e0140380100e01c0280b0160140280500a0140c80500a0243480938e03c1a8085be02434809092024a02c100a01404809012054028190120140480501205c0281901603c042df00a064048050320240280902e0140d80b02a09c02827016014058130160240a80b04605404815012054048150120540481502a024048090420240f80902e0240a81520d7bc0480500c7ec3486909a0d16b0df0520f084 = true := by decide +kernel
theorem c280 : R 280 8 0x40380b00a01c0282700601c0380700a594028c7008bb40581100a3cc028c700a3e90880700e01c008070620197a80300201c008065e600c0380641601c028f300a31c022eb0220440293100a31c028fa5ae204032f301602c0080500a0140580b022044072e901e0440781101e11c078c701e3e9132f05de02c042ed0160217580b01206405809016024072e901e03c0480f07603c0580f01c1040980b02602c058130248240580b0160940989101602c0a81309202c0580b01602c058130160942280b01604a8980901081c032e70521341a82e2160a41e1085b60140480500e0140080240a0bc142e50220d0848290785dc028010020016d80701201c018064060a4142e30220d41710707868c0680a5ca0197180b08e03c0684501e03c0780d07200c0680901a03c0280301e0390080b01e03c0880701e0396c80f01603c0782d01601c0780f01e05c0580b01e04a10 = true := by decide +kernel
theorem c288 : R 288 8 0x201402805008bf4032f3002004028010020141880500a02417809022044358090220208a8090520241e295016224038890163f40780d01e01c0180901a03c0180301e0391d80f01e0440380f01cb440780b01e01c1680b00e03c0780f27602c0580f024e1c0380700885c028025f0bec088b106a0408982907852c0480900a00c0321500e0440884d06a1188882907852c038090020197c8090020040580b01202c0c80101600c0580a4260040580503202c0580503a02c0181b01202c0881101e2c40783501cbdc0784701c43c0783c7ea01c0180042200c0382f0221ac1a1430220a41e1345ea00c0380700e0290780318cbc4088c72623cc638fa2c20140388041a00c088105de044988f318e3e88f = true := by decide +kernel
theorem c296 : R 296 8 0x805006004012230220bc0886b06848c1483c23e0198980100e0118880700e00c0380500601c0180100e0141a80505e014148110a2010908050520141e295010c398680901202c178090120298580900e02c13807012064058090160140380700a0241980900a01c018086120218380300602404221012024043050120240430300e02404805032024038170120227e80f0120240580d0120140480d01602404805014c040580b00602c0521f01601c1080b0120240581501602c0580b01202c0580a5fe02c0537100e0040180702e01c0180300a0140180300600c03827012014148053e6014e480b06a014e48050a60141e2ab010bf405805016014028010222f40881108c46c1483c2c220400811022044088462320a4490dd016024008050120240380500e00402805012044048110222f40482f01045c048290120f11e = true := by decide +kernel
theorem c304 : R 304 8 0x1010c84048046220240280900a0240280b00a02c0282701202c0480b0120240480902a0240480901202404815022044088510260bc091330260a40987a79201401808642044b28110220b898829078424078090160340480700a0240680a5f6024048070060298f80a63a02c0582f01600c0180b0148b40580b01604c0580b00e02c0c8090160540580b01602c0580b014c6c0380b0160240a80b00e0840580a9fa00c0480900a01c0180100a01c01318454c3c088b10220d0968290786e40280500a00c0180503a024038030060140380262e004008050088a401805010c3404829022044048350104ac048290120f18c80500a00c0080900e00c028070020040280503a0140280905e024148110d60241480825202414809078a540280500601404807006014038010020140222700e0140d805010c2c048290221ac04835010c54048290120f160809012024018030120597e2f50060040481700a0140180500a00400809010894018090160bc088510160a405835014494058290160f1ad = true := by decide +kernel
theorem c312 : R 312 8 0x101e0240480901a0340480d016014048030020140380b01602c058010160940180b012024058090060240b80b0120540080d006029a280305a00c0181d05a00c0b80300601c0380700600c0f83f0060740181d00600c0380700e00c038030420140a80303a01c108190ea00c1080704209c0181d01600c0382100601c1080304201c0280500a09c03806a7e014028090120240281901212c0280900a0240b80503202c0780900a024028190120140481700a0940582700a02c0284501604c0580902a02c0d8090120540a8090120240b815012054048090120841180902e0240a55500600c0180300e00c0380300601c0b80100606c0180300600c0080308e00c0080300600c0080300a0040180300a00c0180320ccbc0181700600c0b8170060140381900e00c0381d00606c0b80304200c0180300e01c0380300e0740181b02e11c0180300e01c0380300e0740183101200c0381700600c0f81700e0140381700a0640381d00e05c0b906aaa0040380700e0040080900e0040d80100e01c0e80900e01c0e80300a01403805006004028044620241480905203c2880906a024178082720241e39d00200408811022044171370522486e809008c4c0580b016004008090160040080503e0240580b022044078bd01e0440784701c4d40782901e0f155 = true := by decide +kernel
theorem c320 : R 320 8 0x80901601c3c8110a60442b81108e0f07980500a01c0232d00e0142980301205c008050120340380700a0240580902a02403805032024038050320240380465e01c028185e092c0180100a09c028030020140080d00600c0282291e02c0280900a0340483b00a0240280301205c008050360140280700e00c008050361340680900a01c022ee49200c0080464e0140180100a004068030060146d3f501e014058050120240a80501202c098050060240b80101208c0480500a014018010160340180b012024042ed0120240180101208c048030020240080d00600c0481e84201c0c80701201c0280703a0140380503201c1880665a01c0280500a01c0e80500e0140e8070620649632b00e0141c81700e0140380632a064042eb00e0212380900a07404329030c94028050320140d83900a0740281703236acb84d012021958530060040280901e0340780f01e03c072e901e03c0180101e0940580501a0241d8050160140780f02603c0180101e0040680300603c113c90020040081b00208c0081500208c0080065200c048030020041180104a0041280104a0040080301200c0080104a0041180b04a04c0081b0060941086100208c008250020940582502624400825006094162450020940180b0060040580abb2099938150460940c32502a0641681904a0941282505a0641682504a0940989104a0b19182505a0541682502a0516b = true := by decide +kernel
theorem c328 : R 328 8 0x80300600c018210060099880700a01c0180702e00c0d80304200c0180300e0140380300e05c0181f00600c0782d00601c1680300606c1f80701201c0180702e00c0f80701201c1680902a01c0b8070420b43052900605c0180300600c0181d0120140380300606c0b80300600c0180900a01c0180303605c0180301600c0325300601c0b80304a05c3b80701201c0180702e00c0f8070120240f83b00e05c0381702e18a7e80d01a00c008010060341f80d0060341f80d01a0340580100601c0180101600c0381100ccbc0383d00e0440783500e0bc0387865e0040080100201c008010020040d8010020040280700200c0f8010020040280100200c1480305200c5e8031da00c178090f200c1e345006004018010060041880100600c1880100600c018090020017a24f00601c1780665a01c088070220a41a8070f201c1e30300600c0180300600c03809002001268070f201c2980711601c459c306a01c4580727c89c00881022044268570227d4e283c1ba004008005e600c178106560442b8110f20f08f = true := by decide +kernel
theorem c336 : R 336 8 0x40180300600c10803004d040380500e00c03821004cfc0182107e00c0180300e0140380300607c1f80300603c0180705a00c01825058cf40380900e00c0382d00608c0480900e0b40481494a00c0e8170ea00c0180300605c1f80303a01c0280700600c0d83f00600c0380500e00c038030360599d8030420099b2fb0060192f80300e00c038190120640a87500e0640181700607c0b8070120240433900e01a9f80701209c0280900a0340680501a014038050060040481f0164712e8090020240180902e02404809012054048090060240b8090124ec0080d006021d98010020040087f00200400801002004008010fe00400803062004008024b60099b80302200c2880266600c1a88906e00c1e3190121fc0180701201401801016004048010160292c80b006014058190060248e81101e1340783501e11c0719701ccd40783c63200c018030060840180266601c4480700601c0b8031ba00c1080300600c0380f00e00c0381700607c0182d00603c0180705a1092b8030060941680701c79c0380300e05c0182300e03c0382d01e0540381700e08416860ad60240280d01a0240684500a0140680500601c028090089540480301202403809006034048090120240b807010b0400801002004008010020040080100e00400803062004008010060bc018110061ac013310060a4038370060f160 = true := by decide +kernel
theorem c344 : R 344 8 0x100600c1680300600c0480500e00c0180705a0040181b00600c018030060040181b00603401803002034018030060040180700a01c0180300e0740080303600c0280300600c0f463004d440180300601403807006019a7803062009a6803006009a580700e01c0180703a00c1834729e00c0b83f00601c0380700600c0d83f11200c0326300600c0834500e0140334300a0640381d00e059a094aa5201c0380500e01c0180701a01c0180301a01c0180705a01c0180700e00c0334900e00c0380900e00c0380702e00c0181f00e01c038206b600c0180f00600c0280700a0140382d00e0140c80501e01c0280700a01c028dd00a0340380701a2247e80500a0140280500a014028186b600c0182d00600c0180300601c0280300e05c0080303600c0180300200c0080301a0040080d0060040180300200c0180500600c0181e6b600c0180300600c1080300601c0280700600c0180304200c0134700a00c0381700600c008030060040180300200c028030060099f34500600c0180304200c0134500e0140380300e00c0182104200c0180700a01c0180303e0fc0180301e0b40180705a00c0380900e00c0380300e0240382d01201c0382d058cf22680300600c01821006009a180700a01c0180702e00c0d82d0ee00c1080300600c0380500e00c0182505a00c0180f05a00c0382d00600c1282d00e0240380300e05c0181f05a18c0480900e05c0382105a18289 = true := by decide +kernel
theorem c352 : R 352 8 0x801002004008010620040080100e0040080100200c17803022009ab8030a200c1a80706e00c0826900600c0183f006009ac80500601c0b80100600c018030060b401803004d6c0380500e00c0080303600c0180100600c008030060040180500600c0181e79200c01803006004018026b200c018030060040194f00a00c018066ae00c0180300200c0f80300200c0880300e00c01803294c640180300600c10803004d5c0380500e00c0381700606c0182107e00c0180300e0140380300607c1f80300603c0180705a00c0182505a01c0480700601c0b80303e01c0480705a0240a80705a0b4304e700600c01803004d340280300200c0180300a01c0080300600c0182d00600c0182d00e01c0284300e00401825002009aa80300200c0180100601401803006089fa8030060840180300601c0180700600c0381700200c0d80300600c0180300200c0d8030060040180300200c0180100601401803006529ad80300600c01801006034018030020340180100600c018026a601c028070060040181b0060040180900600c018225ae00c1082d00600c0180b00601c1080300e05c0182100600c0180269601c0780700601c0b80304200c0180701601c018030360fc0380b00e00c0380300e02c0382101601c0381704218a47 = true := by decide +kernel
theorem c360 : R 360 8 0x8010020040380100200c1880100200401803002004068010060bc0134d006144018110060d4038370060f1558010020c400801002004008010020040080b002004018350060bc01811004d2c0185101e0dc0183c4fe00c0136700600c0e803004d94018030060140380700600c0181d00600c018010060940280300601c0e80300601c0e801004d8c018030060040136100600c0080700e00c0144d002004008010020040280100200c0d80100200400803022009a48030a200c1a80305e0141b8030789fc0280502a0140280f00e0340680701a0240280900a0140481500a014048150020141280501201c018011120140080300a00406803008d6c0480500a0240580300e0040280b2ca03c0880b0a202c1780a33a029af80b0787ec0380700600c0380b00600c03803006004008050021fc0180700a0bc0281100a1ac4483500866c0235d00a0f16080500a0240535f012011ae80900a0240280902e0146e80f066014048050120142180900a0240b80503e03c0780f00a0e40726501e0240a80f036024048090120240b80902a0240480905a0940481701205289 = true := by decide +kernel
theorem c368 : R 368 8 0x6e20240480901a0340480d00a0243c803002029b780b01602c058010160940580501202c028270160140180902e0040481500602c0080d006029ce801002004008010020040380100200c188010020040080302200c178026b600c2880306a01c1b803078a54008010020040080100e004008030620040080100200401811004d4c018510060bc0183500e0dc0183c52a004008010020040081b002004008010020041880300e00c00801002004008070060440136d0061440183500611c028370060f19780300605c0180300600c068030020340180302e00c0181d01200c0180702e00c0180702e0040182500600c018030060040136b00600c0180300201c028070060040180500a00c014790020040080300200418801002004008010620040080100600c0180100200401367006044013690061440183500e0dc0183c63200400803002004188010020040380100200c18801002004008026ca00c088026a200c0880306a01c1b803078b040080100201c008010060c400801002004008010060bc01359006044018510060d4038370060f134 = true := by decide +kernel
theorem c376 : R 376 8 0x100e0640380900e0140c80700a01c0281d00e0740382700e0140280507209c0380500e01c0e81901201c0280703a0140380503a01c1880900e0213a80900a0640437300a0140281b0720140e80503139c0637501a0340680d01a0342584501a0340680d01a0340680d0320340680900a0340680d01a0342580d0020340680d01a0340480901a0340481f076004063df00a0141980500a0140380500e01c0280b00a014048ff00a024038050720240280b01201c02819012014048164e60140080300a01402803008e1c0081b0360040d8010360040d8010020040083100a01c0180100208c0082500206c0f87700206c0281700e06c0181700206c0036f0020040f80100a01c0c80302e004008006020040127100200c0280300200c0253f01e024028090120340680901a0240280b01200c0080900a02c0280b0120540580b00a02c0526f0160240b80301600406803014cbc0080100207c0082300200411801000dcc018090060040081f002094008250020040080301200c0080103e0041180b0260040d80304a05c31801046004128010160041280304a0b13680100602c0180100602a9480100200400801006004008010120317e80100200c0180300200c1780317a00c088030ae00c0819f06e00c1e2c1002009b89331164844588b0a64f86e = true := by decide +kernel
theorem c384 : R 384 8 0x80500a0040180503a0140480700200c0280100201c00805008a0c028030060140482f0120a40886b0120d40482901214c0483c65e0140280500a0cc0280701a01c03805016024038050720240180902e01c048050120140480700a0640480500e0140d28100a004018050020340180476603c0480900a0240580d0120340580900a0240537b0160140580a4fe02c048150160240580504e02c0280901602c0582501602c0580b016029c380700e06c03807002069bd80100201c0180700e01c1380700e01c018070060240380700a3740380500601c0e80500e0240280300e0740227c70e0040080901604c0580700206c008090060240580500e014028090060140380900a0140380900e02402819012024038090109e99737100a024138050120143c80900a0240281b01202c0980900a09c0484500a09c0480504e0142183301e0140780501c9e40780901e02404809012024048330120240481f076024044790160140480501a0241d8050120140180902e0040281b00a0140380d01201c028070060040281a4ee0140080300a00406803008cb9bc8050160140480902a0140480a6ee0140480902a004028230160240580501a0340480501a03c0280300202404809012004048230060240080d006021e4 = true := by decide +kernel
theorem c392 : R 392 8 0x10020c4188010620c1c38010620040080700600c008010620c469801062004188311a60041880100200c018030020040f8006c601c0880303a00c0e8010620040f8006c200c0e80303a00c0e801060c240080251a00401806b020c44238703e06c0c81d03a0c4188d306206c0d81d03a0741881e708e0c0e81d060c1c0b81651607c0e8185560040f80100207c118010460040d80900a0bc0180100208c008010360040d80100206c018050060040081f000d8c00801006014018010120a40081700607c0b81100207c0430500200c0f80103e00c044fd00e061c037f00e0240381900a0640a80502a01c0e80500e01c1380700a0140281d00e0c40280703a0140380900e0140e80703a0140380500e0240b80702e02181807010a240480503a0140f80500a0627e80300600c0181d00e0140380300e00c0180301202c0380303601c0180902e00c0380300e05c018090060240a80900e01c138690d21341337d0260d41384904e0f20580900200142803022044268350520bc2983c23e0040080101601c038026f20445e8110ae11c2983c296004008050120540080100a00c0280900e0140180500e01402805010ddc04811022144048570120bc048530122796b = true := by decide +kernel
theorem c400 : R 400 8 0x40281d00601c0e80300605c0180700e01c01807006014408070060c40380300a00c0229900a01c038187220644a89512a5241a819092064c438700e061c939100e0240381900a0640a80700a01c0381d03201c1380700a0140280700a01c0381d03211c0480700a01c0e80500e0140e8070620644280900e0214b80900a0640481f0322140280500a0640c80503a0140c81920d65c00801002004008010020c400801002004008030020040083100600c018006260040080305e00c0880317a00c088030ac68c1b803078d6c0081b0020040080500e00c0080103e0040080100601c018010360040080300e00c008046220040181b00206c0180502e0bc0b8110221ac0b8563420dc0b8107ea00c0e81d1ca00c0e80303a0747280303a00c0180700e01c0180306207401821004d940381900e06403819006074038190060c40e3870060840138f00e064038210325a40381900607401831038c3c0180652600c0380300e0140280470201c0360503a3940e81702e0640c81903a07442875040e340c8187160640e81c70e1d18682704ca44108270420640a815028dfc0c81863200c0b81d0ea00c0e80502e051c480303a01c0b8190ea00c0b80702e09c0182100600c0180700e01c018030360fc0180300e01c0380300e00c0b80900601c0b80300e05c0181700e0140280503201c034fd00a0cc02809012024028190120640281d0120140281902a02c0280900a0240c8050320240280900a0540530b00a0241380504e0294780b01202c0480902a0240a80902a0240c8090420240a8150120227e = true := by decide +kernel
theorem c408 : R 408 8 0x20040083100e004018010020c40080103e004018030060040383100200c1880100a01c0180100ca840381c7160740881d06e05c088c72a20747d39d002004008010020c4008010020040080300200c0080100200c17803022009cd8030a200c1a80706e00c1e2ab00206c008010360040380303a00c0080103e0040080100600c01801002004018030060040280100606c0080300e059c48170220443581706a0645b817078f7c0181700600c0b8170060140381900e00c0181b02e00c1080300600c0380700e00c0181b02e11c0180300e01c0380300e0740183102e2140480300e05c0180303e05c0380500e05c0281902e2140381d00e05c0b906aaa01c0c80701201c0280703a0640280700a0640a80704e01c0280500a01c0e80500e0140e8070620240380500e0140380503a019cc80862a01c0429f0120140b80672e0140281900a0640c80503a0140b4fd00a0140180500200c0281d00a0240380700201c02803002004038050060140229d00a0140180500606c0280905e024148110d6024a380905202424809078f7c0181d0060140181d00e0740180700600c0b80300e01c0380300e00c0280300e00c188070060140180472a014038070320bc0c8110221ac148290321240c83c7ea00c0180100600c0180302e00c0180300a00c038010060c40380310201c0029b00ce4c0389500e3e4038952920d40384900e4b997 = true := by decide +kernel
theorem c416 : R 416 8 0x40180300600c0380700e00c188070060140e80300e00c1880703a00c0480500e00c188070060140180504e014038070320440c83704e0441995103211c0c8fa7ea01402809012024028190120140c80900a0240b80503602c0280900a0240280900a0240b80508602c0280b026014058130160241080504a0240481502a0240480902e0540481f0120240a80902a054048170120829f80103606c0081b00206c0d87700206c008010020041880300e00c008010460041280103607c0081b00a0cc0381900605c0081b00208c0036b00206c0f33b00206c0181700e0640181700206c0080063e004012ad00200c0280300200c025d90361dc0d81f03e07c0d88502e0640b81b044e8c0f33b034e840c81703608c1131d04e0815582302e0540b81f02e05176805066014048090120140c80902e0140d80900a064048050160140433900a0240b8050320240280900a02c0282701608402825014c6c0280a55202c0481702a0240f80902a0240a8090120240b80904602404814a7e004008010022040080106200400801002004188010fe00400803062004008010020095380271e00c0880273e00c2880306a1c41b803078dc4008010020c40080700200c008010620040081f00200c018030020041880100e0c40080306200402801006004032a500e074b481d0220741b81716231ca881d1f502c0080100220400801062004008010fe004008030620040080100e004012a3004e3401811004e74018110060d4388370060f18c = true := by decide +kernel
theorem c424 : R 424 2 0x100e01c0280500a01c0e80500e014038090160140380500e0740280701205c0380900e0240a80900a064028050320140280502a1a43484d0260d40a3a502a1240a83c8420040080100200c0080300200400801000c840080100604401811006044018570060b8dc8370060413f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))))) (appendSafe (appendSafe (appendSafe (cs c104) (appendSafe (cs c112) (cs c120))) (appendSafe (appendSafe (cs c128) (cs c136)) (appendSafe (cs c144) (cs c152)))) (appendSafe (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))) (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (cs c208)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c216) (appendSafe (cs c224) (cs c232))) (appendSafe (cs c240) (appendSafe (cs c248) (cs c256)))) (appendSafe (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))) (appendSafe (appendSafe (cs c288) (cs c296)) (appendSafe (cs c304) (cs c312))))) (appendSafe (appendSafe (appendSafe (cs c320) (appendSafe (cs c328) (cs c336))) (appendSafe (appendSafe (cs c344) (cs c352)) (appendSafe (cs c360) (cs c368)))) (appendSafe (appendSafe (cs c376) (appendSafe (cs c384) (cs c392))) (appendSafe (appendSafe (cs c400) (cs c408)) (appendSafe (cs c416) (cs c424)))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 8 0x80500a0141980502a0240580900a09c0484500a09c048050120b4028270082440281501e16c048050121f4028270120140484100823c048330242340284506633404833026194028330120cc0986500a0941986d01e0cc2180f0560143e80f05603c0483301e17c0487d0120cc198490120240484106611c04833012114048330120b4048330ae0384580f01604c0780a11203c1580a10e03c0980b02a03c0580f05202c0980f05616c2d80b0b42140585501e04c2d85d01e02c0782b0b420c0782b01e03c1582d14a03c1582a07203c0782b08619c0782b01e0ac0782b01e04c078130542040780f01e0ac0782b01e0ac0782b01e04c0782b01e0ac1507f01e0ac0782afa41f03d82b0241e4150760ea0ac430730a60ac090710260a83706c0d6154158860d21e4158550541983282a0c60ac1503a0ac0dc1582b0e60a80382b10e0ac240610920ac1582b0560ac4382b0920a8038370560aa9f80e0be03c0580f0141740784501614c0782b01604c0781301416c0784301604c0785b0b602c2d87d0161540782b0161540782b0b6174078590b41640780f01e0ac1505701e1f40782b05603c1580f0820a80180f0fa03c1580f05603c1580f05603c0980f0b203c1580f0561145280f0560ac2480f0261144380f0260ac3280f0860ac3380f0560ac6d80f08604c2780f05604c329480a814c158130541402782b06c1342982a0941240881308e0a8230450a810c1b8550f20a82082b0200f81e82b0560a81d03806e0ac1b82b0220a80201e0020ac1b82b0920ac1582b08e0ac0882b14a0ac2482b0ce0a81a56b01c0cc078330160540780b02603c0503101e1140585301e02c0782d01604c0782b0160540782b0b616c0585b0fa02c2a80f01603c2085a05e03c0980f06603c1582a05a03c2283314a03c158130ca03c1282b0da03c1580f01e0ac0787d01e0ac1580f05603c2f80f0fa03c1580f01e03c2080f05603c2280f05603c1680f055ffc0702b01e0cc0581501e02c0980f0140a40782b01614c0780b01c09c058130b40942d85d01e0ac2d85b01616c3e80b0aa03c0580f0821681180f02603c1980f0560a81080f05604c3280f05603c1580f01e0ac0787d0661cc0782b05407c0780f05604c3280f0fa03c1580f01e03c2080f05603c1580f05603c1580f055f480e01a0321dc128470560900b85e02804c1501108204c2f8110bc03c2f00d0be17c2f8410aa1042f85f13617c3682a00e0a42000b09e4142f86d0bc0242f82a00e17c398400080080085f0820ac2085f0560aa94 = true := by decide +kernel
theorem c8 : R 8 8 0x100837c0283301204c0281501204c028150120540988701204c0281500a014048090120140c80902a0140c8150a60240280902a1142780b00a0240280906e0140c80900a0240a80417a02c0280b0260141380b02602c0481501604c0481501205404809012054048150120540481501205404814e703706d80f01603c0980a1b203c050d701e0ac0585301e02c0781101604c2d85d0aa16c0585b0fa16c3c80f01616c2085a13603c0780f0560a83780f0fa03c1580f05603c1580f0be0a80680f05603c1980f08a04c4380f0560cc3980f05603c1980f05a04c2780f0560c86a80f0fa03c1580f01e03c2080f05603c2280f05603c1680f0561040281500a0cc02805012038698090083440483700a14c0480501204402847012154028150121742a0cf00a1f40a8a70121740986500a0540485d0261940285f0b803c2d85d0aa024028090fa0142c80900a024208050b216c2d85a0da0143e85a08e16c0485d0b617c0487d012174048090121040485d0121f40485d0121040485d02a0241380901603c0580819a02c0980819602c258090a602c0480b0420242385b0120242e82701612c0485d016024058210121742d8090b60ac2d0c90b41ac0487d0b41142d80b0aa16c2f80b09602c2a85509202c0580b0421545080b0aa02c258551a202c2a8130ca02c0980b02602c1081309e02c2a85418e02c2580b0aa02c1080b0aa1040480901603c0580818a02c258090a602c098091fe02c0480b04e0242385b01202c048090ba0846880b01202c138430ce0242e85b012168428090fa02c098090ba1682185b0161542d84101612c058550161540581301602c058270161540584b0161540581301604c0485d0b830c058270161539c80502a0cc328050660140280901e024020c10120dc02853012014040bf0082f42d82b00a1740485d0a82ec028150121742a8d101204c028150b6014048050121740285902a29c04805012174098650b60142d06700a1642d03f0b60242e85a0460242e8090ba024048090ba0242e8090ba0242e8090ba0242e7901721885b9050861d85a0b21602b8560aa150298528521442804f86d0b003c2e09d13611c2c8630ba1cc5085d09e1644d09b0b21742c85d0e61645385d0b0248470820ca1602c03c05e1742e8490ba1742e85d0914fc0709901e02c0780a12e03c0980a12a03c2280b0a603c0580f05a02c0980f0b616c0580f05616c2e85b0fa02c2a80f01603c2085a12603c1984301e0ac1506301e1f40782b01e0ac0782b01e17c1500901e1f40782b01e03c0784101e0ac0784502621c0782b0261940782b01e04c0782d02613c0782b0261940784501e0ac0782d01e0ac20 = true := by decide +kernel
theorem c16 : R 16 8 0x10120240580b0120540980b0960240a80b01202c1080902a03c0480b01202c098090ba02c2580902a02c0480b0420205680f01202c0980f05603c158090fa03c1580f01604c0785f01612c0581301602c0582101604c0584b02621c058130261940581301604c0582102613c058130261940584b01604c0582101604bde8050283f07d80502a02c1580502a0240a81306e0140c8150920240980502a0240a8121f20140c81502201419805012024048150260241d8050320240280902e0140c80b00a020668050320241d8050320240280902e0105580a12e0141380a0ee0141380a0a202c048150140540483b02a0dc0481502a124048150120540481702a11c0481502a0440483b01205404817012054990f61ea0607981902a0dc0c84902a0640a0f1032044130ee1da05075815196064298150320543a819258358680c506e0643c815032054080c01502203a82706c1702703102a0401401302a32c0a84902a1d40a8daa7e0240480b01602c0481501205409887016024058270fa1cc0481501e0240580901612c0481501604c0485d0160240582701029c0780901e0ac0483301604c0782b01e0ac0780b02603c1580b02602c0980b02602c098121d202c0580b02602c0980b09602c0980b02602c0980902a0542380b04e02c0976500a174028150160ac0281501204c0281501204c028150120540984f00a0cc0280901202402819012054098870120140481500a0640a8470160140480501214c02819012014048150082940580501421c028270141340580902a0280880902a0240a8090120240a80902a0240a80902a0240a809029d3c0480901602c0580902a02c2580902a0240a82501609c0481501e0240580901612c04815016024058130121740582701028c0780901e0ac0487d01e0ac0780b02603c158121ce02c0980f08202c2580b02602c0580b02602c098130ca02c1380b02602c2580b02602c0984b10e02c098130ca02c1380b02602c1381309e02c098130ca0ac020e500a0540582b00a0540481300a0540483b0260dc0281902a244048170261940281902a11c02805012024048050320241d8050320240a82501205c02819016014048050120ec028190120140c80902e0105080b00a02c0980504e02c0980b012054058130120ec04815012024048170120540481507632c0481501205c0481502a36c208090aa0240580b0160240a80b0461f43680902a02c0480902a1142780f01202c0480b0460240a80b01202c1380817e02c098081c603c0480e0e20241980e09203c0581301c09c0581301e0ac0986501604c0581301602c0581301604c0581301604c090e101608c058130120540a85301609c0581301604c05813026193e9 = true := by decide +kernel
theorem c24 : R 24 8 0x80703201c0480700a07c0381d00a0640380500e01c1380700a0140281b00e0740280700a01c0480700a06c0381b00a01c0e80500e0208f81623601c0f80900e0208b80900a06c0d81505e054088110d60a41a81507a054248150796b405121016084048150160208f80b03e0240a80b01202c0480b02603c1680f01202c1180f04a03c048330160240581301608405813016084058130244540581301608c0581501602c0580b01604c0581501604c1086101604c058230160a41481109a0ac7682b05e0ac1482b0920ac1e6f70404741081623609c0a82702e09c0b82d02e04c1684302e1dc138170260841382104e08409821024454098271a6084088110221343982f05242c398490e60f1fa80a23202c0480b01045c05823012054058090160240580f01e0240782501207c0780906602c0780b01602c0981222a02c1180b02602c0582301604c0580b01602c0581f0160440881109a0ac2b82b05e0aca282b0920ac0858100a0cc19809016024028270643bc0483b00a09c19853012014048170aa284028261ba0140482700a0241d8050f20240280902e0105a80902602c098542260240980504e0508880907604c4380504e054538090260141381421e0240b81309e0141381421a03c0280e0fa0142180e0aa03c0483301c0740483b0120cc0480901205c048330120ec0483301205c048331e042c158050660242a80502a0241d85506e0141c8150f20240980502a0240b8130220140d8330ee014198330103fc048041da0241d8050a60240280902e014230db00a024028090760143c80900a0240b8041642640208a0f60141b05e0a40cc0481005406c0483b0121240480901205c048110120ec0484901205c048dafa60240480b0260cc0580902a02c2580902a02c0480b0420240a80f01202c098090ba02c0480b0960240a80b01202c1080816203c0480f0560241980f05603c0581301e0ac058130120cc1910901612c098870120cc1987301604c048330160840984f0120cc1910701604c0581301602c0581301604c0584b01604c0582101604bff80e20a02c1980b0560240a80b026048818090960546680b0260a88080902a02c098130ca0241181508e0287f80b0260cc058081d602c258090a602c0480b0420240a80b01c34c0780901e114048790160240582d01c2bc0580b01604c090790161140581301604c05813016094090170161140581301602c0582d01604c0584b01604c0582101604c41 = true := by decide +kernel
theorem c32 : R 32 8 0x4038182ac5540380900e0640281b02a18c0381d00a0640a80700a01c0382700e014028050360540381d00a01c0280701201c0281b00e0c40280703a01403808292058a1807062024038082660240281903a2140281900a0140a82f02a0440884d0520d40a12b02a1240a83cd6a0140b80501202c048042a6024021510120140480501e01404805036024028430120140784300a03c0714f01e0140713101e024198090120cc048330120240480912a2542a8f92920d42a1290aa2542a8490aa4ba9f80a29a02c1380902a02c0f80829602c041490160240580901604c0784301608c0782501e0240780906602c0480b02602c0982701604c0582701604c0912f01604c0582301604c0a13b01604c0581501604c1086101604c0580b01602c0580b0520a40884d05651c158290560bc158490560f39182628e050a281503050c0a81902a06409843066064198191ca0540c81304c504098270244fc0981504e0540a81502a0440881109a0a41486505e19424865078fd40380700e01c0c8050120140381700a01c0280700c4f40380b01e0140380500e05c0280700a09c0a13b00e0141081500e0141380701604c1080701601c058130160141380500a014198690d2134191390560d4191250661241983cb5a0289b80b01202c1180826a02c041330160240580901603c0782501207c0713101203c0483301603c058130244bc0582301602c0980b02602c058130421840581301610c0980b01604c0580b0220440884d05615c151230560bc15849056042f783225a04c098130284ac098150260540984f02a11c1585d0a84a40a85502a29c0981502613c2e1270560c89282b0660a89182b0261941586d0ca414098d10ca04c098130261943281302604c4d8d102613c098650ca41ab580b00a0240280101207c008050360240280900a0140280700201c0080100c4840111d00046400805002004048110120440484d0520d40482f0120f40484901224a05 = true := by decide +kernel
theorem c40 : R 40 8 0x10020040480b02601c0081b016004008090060240580700e0140280900601c0380900a0140380900e024048090145a405829022134058290160d40582f01614c05828842028b380b012054058082ca02c0480b02e0240c80b01202c0980f01e0240780906602c0b80904a02c0480b02602c0580b04a02c0980b04602c0981301602c0580b02e02c0a80b01602c0584b01605c058130520a40884d0560d41582f0540b4158290566fb2380303a00c0180300a01c0c80700600c0e80300600c0280700e0740183100e00c0180300e01c0381d0060c40380301200c0381d00605c0315d00601c0280703a00c0d8182c6064088190d60a41a81506e064968190795540081b00206c0082300208c0081f0020c40d88500a0540381900605c0081b00206c008010020040f8010620140b8070060040080100200401807006004008010120040115b00200c028190060040180502c5840b81102e1441483502e11c0a83702e0f3188010020040d8010460040080100205c018070060040081b00209400801002004018070060040081f00208c028150020940182502e18c008230020940080b0460040182500200c02827006004018050660442084d08057c2082908211c198370820f30d80300600c018030045740580900e0840115b00e00c0180300600c0380900e0b40182500e00c0180301604c0180704200c1280b08604c0380300e02c038210060940888f0b21342c8570b211c158370b211c2c89ea7e02c0280101207c008050360140483300a0240280900a0140280101207c038070020040280629a018a380100c4dc028030360140380501204404811012044148350104b40482f0121240489297601c0c81b0c601c0d80903204c488070360140c8170c601c0c80704e01c0280500a01c0e80500e0140380900e010a980700a01c0e80500e0240381701201c041350120140c80500a014028050285640a8110221341483502a0bc0a84902a0f2f7 = true := by decide +kernel
theorem c48 : R 48 8 0x80503e010d41a634a0240280900868c048043420240280906608c3080504a0241280503e024198210c20141280f01e03c0280f0660940480f066024048090660c8bd80901202419809012024048330220442a19f0220442a8570aa0bc2a8790aa0430d80103e00411801002004008010006740119b006000cc8010460041280104a0040f80305a004128010460040080100603c1980303e0c40080101c5dc0080301e00c0080301e04408841022104088410ae1042304106e1040858101465c058130120540580832a02c0480b042020c980b01202c0980e32203c0480f0120cc0582101e0940580f01604c058130160940980b01602c1080b026048c780b01602c05813016084058130520a40884d0563b41582f0540ec158290560a30218c316048c418702461409183024600bf8322fa0c8bd8122f2048bb81302604c0917502604c0981338204c091150220440885108e0b81c0370520a40887a7be00400801046004118010020040017300602401801002094008250020040080100602401801002094008230020040582502600c0580300202c05811022104268402e21042b84105e0ac1b8410213440516f016024058082da02c1180902a02c0480b01202c0780f01203c1280904a03c0483301603c0580b01604c09115016094058130267040580b04a02c0980b01602c0580b02608408811022134158570560bc1516b05612415810b5a0040081b0020040d80100208c0080100200c008030020040080100200400801002004008002ce0040080100600c0880302200c2680305200c1480305c0cc1b8030210840081f0020040f8010360040f8010120140180100208c008010620040d80100206c018050060040083100206c0081f00200c02803002020b280103e0240080303e05c018090420bc108290221ac108290420a0188370420a2c0 = true := by decide +kernel
theorem c56 : R 56 8 0x20040f8250c20040f8010460040f8090260109a8030420040f8010460040080100207c1180300a00c0081f002004001b700206c018050060040081f00207c04189002008ae80826600c0b80103e00c048203ce0840881109a0842b82108c1441b8210218c0f21e303607c0d1e03be05c0d81e3b876c0f81b02c72c0b81a382078de1ae346058ce19430c5cc0b16c3b20bc088110221ac1485609e0dc0881073a00c0180300600c018170120541080700600c0180300601c0480704200c1280700600c0180b02600c0382100608c0580b00e0840182304075c0380300e02c0382100608c21811022134218570860bc1583708604421810ad475412804352020e98123a20141180904a0109a8090420140a80839c73404805012010e580902a0840480437e0243f1b30086b4021a101066c048090106140480901202404809010720e3811022044288290ae11c1704d0a60444f5ad0007140082300208c0081f00208c0081f00604c02815002000e180104600400801036078e08030086fc0181f0420040080100200c02803000664008010106040080301200c0080303e02410811042044088bd04215c1082e0960dc10810bb20040f8010460040080100208c0080037a00c3f8030020041280103e038dd80104a004128230020040180f0060040080104a038c880100603c0180100603c088110806e4208510820a42082e08e0dc20810a26004188010020040080036e0041180036a008d98030020040080104a0c40180f0060040080100208c008250486c40717f00200c071310060040182d01e10c0984f0060840082500603c088110822c42085708211c2081008a0dc20810b8600c0180300600c011af00c6b4038210046ac0380300600c0180301e0cc1280700600c0180e2fa00c038210060940380f00e0b40182300e00c0380f00e084018250220442c84d0b215c2c8460860dc2c8110b20429f = true := by decide +kernel
theorem c64 : R 64 8 0x40181700600c0180900a01c0b80303601c0b80306200c1080300600c0380500e05c0181b00e0740181b02c7dc0180300e0140381700606c038170060c4041f100600c0f81700e05c0411700e0740481904e0bc138110221ac138560ba0dc1383d04e043188030060240581300600c0480900e0840280902a0140381700e0240c80b00a0240380900a014028083ea0140480501201c048090120240480900a0240480500a028fe80b0220442680b0ae02c1780b0a602c1e80b0215540082500207c0082300207c0082300207c0181300a054008010020040080103600c0280303600400801002004018050060041f8010020240a8010060240180100606c0482107a0840881117a0842b82105e04c1b8210215ac001fb00206c0082300207c0082300206c0181700a0640181f0421840081b002000fc80103e00400801036078fb8030087d40181f04200400801002004018050060041c801002020f780100607c0081f0060240180100607c048210220840881117a0842b82105c16c1b821079b2c051f3016020f880b01202c0480b0260240a80b0107bc0780901e0241980b01e02c0980906602c0980f01602c0580b02602c0980b02602c0980b01604c0581301602c1184b01604c0581302602c0581302613c088110221341582f05415c158290560f415810cba004118230020040080103e088ee80301073c0180100200400831002008d38030020041180103e07c3b8010460040f81f0ee00c1080902a0cc488030420041d81e3da0040080a31a0040180b0060040180b05a0440885105a0441685705a0b82a83705a043238010460041180104a0040f8023d6000d48030420041180104608c00801002000ed80239a00c001c30020040080100469401801002000cb18b0020089b803002008b7811022044088110220a42b84705c14c1b8110215540080100207c0d80100207c01809006004118010020041180104a0040080301200c0080100202c0980100208c008230447a40182101604c0182100208c0180b0060040180b05a0440884d05a15c1681105a0bc1583705a042c0 = true := by decide +kernel
theorem c72 : R 72 8 0x2014028090120240f8050320240a8050320240280900a02c0780903e0140d80844a0140c80900a0640480501604c1389100a08c058150420141380b00a02c0980b012054048150120540b8630120540481501205404815012054048090260440884d0560d40922302611c098490260f37b80a44202c048150160210f80b01202c0a80903202c0480b02603c0780901e0241980b02a0390e80b01202c0980b01609c1180b026048ba80b01602c0581301602c0580b02a02c098290521a42682b06a0a90d82a0c20ac1482b0796b41321902a0540a81842e0540c8150320490a2130308440c20f02a0640914104e04c1381231e04c0a8150288340a81502a1a43486909a0a41a20a4102042486907902c052070160240a80b0108140581f012064058090160240581301e03c0480b03e0240f80f0120cc0580901604c0580b02604c2780b04602c0580b02604c0580b03e02c0a80b01602c0580b02602c0a80b04602c14829022134158ed0560bc1582905612415828cba0040081b0020040d8010020040080300200c00801002004008010020040080100200c0d8010020040080302200c0880309a009018030ae00c1780506e00c493f500205c0080102e0041880100201c01803002004108010020c40083100200401803006004008310020740080100600c0180100605c0e88500207c0481703e008b980100e01c1382f04e0440886b04c8041485704e0dc1383cb020c90181305a1040a2010260542c8150b213c0a847082104208410b20542c8410b213c201ff082104158650ce1042c1710821003f8650b204c2c8410b22842086102604c098650ca164278590ce1946d4fd00600c0180300e00c018070420040181f00601c1080100606c0180300600c00803002008fc80300200c001f300200c01801006004011190060140381100e0440381100e15c0382e0be0dc0389300e0427e = true := by decide +kernel
theorem c80 : R 80 8 0x12a2530160212880b01093c058090160240580901e0240780e47602c0782504a02c0480b02602c0580b02608c0580b04604c3180b02602c0580b01602c0980b01602c0580b01604c088110221341581105611c1506f0560a41583cb5a0240580b0fe00c3f80f01203c0080904a03c0581301203c0580f0060040780100203c0719100603c0721500603c8e8290b49342d8510b60d42d82f0b41b42d8290b60f21b80701492c052490060140780f00e03c0180101e02c0781301e0040080f01c5fc078030120391280f01e02c0980301605c0780e48e02c0580301e0440885b16216c1a85b08e16c0885a0d616c1485b0793f4052450163f40380501e03c0180700a03c1980f0020040580f0020940780e2fa03c058070120390880701605c0480f06602c0580701e0440885b09a16c1a85b08e1684285b02216c1485b0792ec028044849040480447e0240223d0120140e80900a0241980504a024028090660140723b01e03c0280f03203c0480f0120cc048090660c8bd8090120240c83241e024048090120cc638c70a88e4088110aa4c42a8f30aa31c2a8fab5a0211b80b0148d40123301e02c0980f01e0240780f0120cc0780b0260240780b04a03c0780f0160840580f00e0040780e2f200c0780e43a00c078290521691885b02216c1a85b05e1683485b05216c1e4fd00206c0081b00209c0080100208c0080045e00c03803002004128230c60041280103e0040d80506601c0c80304a05c3180103e004128230020040080506601c018010460040080f00e00c1280100601401801006014088110808b4208110820d42082f0ba1e42083cd120291580b0108a40580844e02c0480b01202c0480f01202c0980f01e0241980b01e02c0480b01602c0582104602c0580b01608c1180b01604c0989101604c0580b01602c058130520a42384d0560bc1582905418c158290560f2cb = true := by decide +kernel
theorem c88 : R 88 8 0x40580b0120240526101600c0380a4ac954032430060040582701602404833016024048330160240483300602c0b8090109d4058090120cc0580100202c0518d0060140582700602c078290221440782901e0d40782f01c1f40782901e0f2ec27301604c0580f01203c0480301605c0023703602c0480b0149b12f80300c949208030008ac0080032c7c8c58030088810c80240e044088110220442682906a11c1708a0f60a41481107929405271012024098050120140f80902a049378050109b4048044ba0240280902e014048050160140580447e02405823012014048090120240a80901202404809012054099650520a4088510260bc090790260a40983caaa02407813012024058130120240581301200c0582100e0240c80b01202c0280901600c03808496014028030020240422901200400809010624048090060240e805012064048090060240526b0160a40884d0160d4058470141dc058290160f2f72684ce0140426500a0213180501205c0281c43c85c048050109812f809008974048050120740281d0120140424f0fc9140223d0120711a22f0120140481703e020ca1f030e02404809012074042044b60bc148290221ac148341101d4148290520f30d80f01202c0080903e02c0480b01202c0280501201c028070120140280701202400809010614028050120640280901496405829022144058350160bc050870160a40583c86e0291b80b00a0240a80b00a0210f80b01202c0480b0160140280b01202c0b8090120140223301201c0180901060c02805012064028090160a405829022144058350160bc050730160a40583c97601c0d8070360240980503e0140f80703a0610b80502a01c0c80502e01c0c8064ae01c0483300a0140381d00a0840380500e0640487f00a01c0280703a0140380900e024048083260240280500a0140280502a0a40a8290221441483502a0bc0a85302a0f323 = true := by decide +kernel
theorem c96 : R 96 8 0x100207c0080100206c0480500600400823002004008010360040d80300a00c008010020040f80106200c028030020211480100607c0081f0060740481900605c0081b0060241082f0420a40886b04215c1082812e0dc1083cb02004128010360041180103e0041180103606c4280302a0140c8030420040d801046004008230020041180103600c0280300207c0080100200401805006004008010620211380100607c0081f00602401801006024108290420a40884d04215c1082e12a0dc1083cce60040080901604c008010120140081f00e0240c80301202c0280500a0240180900e014038030120240480500a0240280a4fe02c1484709a02c2b80b05e02c1480b0a602c1e44d0020040d80100206c0080100200401801006004008010020040d801002004008050020040181b0020040080100e00c0880302200c088024f200c1a80308e0141b8031250dc0081f002004188231a60040d80103e06c0080700605c0180100208c0080106208c0081b00200401803006004008310020c40080100600c0180100e0640083100607c0e88500207c0480100607c0080300e0813e821022044268204ee0841a82706e0841e64700206c008010360040d8010020040083100601c018010020040d80100206c0180703200c008010460041280103e0040d80302e01c1380302e0040d80100203c0080304a0040180427a00c0080300a05c0881716205c0884106a05c2309106e05c4961b00a014048090120140c8090460140481700a0640480501603c048050120140c80902e0141280900a02c138050160141280b0260141280b02602c0480902a054048170120540a13b0120240480901205c048150260440884d0560d4098470242340927b0260f32e82c4f20b41082d0409dc218150860842184f04211c168410820842c8150860842184f0823c41684f09e0b41584108619c1682d0da19c2c81227210c1682d0da19c2181308619c0986508613c218670ce41a89 = true := by decide +kernel
theorem c104 : R 104 8 0x20040080703601c0380300ca5c0180652a01c0081b0020040080700606c0080700a01c018050160141380500601c0e80500601c0e8050060194d24234e01c03805022011468050220140882906a014178050f20141e55500201c0d80100e06c0480700a01c0380503201c0280700201c0d80100e01c0180300e0040d801002004038030360014980700a019201a500e01c0281100a0440228b00a0441483500a0bc0287900a24a7e801008a640080703603c0380900e0140281900e0140483300e0040080500e01c0380500207c008010020140181f00202c0280100a0111f80500a014028090520241480851203c08809052024178090f20241e529006074018310060740180500601c0183100e00c0183103a21401831004a5c0180700e01c0183100e00c0281d03e2140181d00e0740e8850060694880300e0740d8070060111e80300868c0280700e0740c82f0320440c287022044148350321e40c83cc6200c0e81d0ea00c0181d02e00c0283300601c0181d00e00c0e80303a0740180252a00c0380700e00c188070060140e80300e00c0381d004a3c0180700601c01805006010d080500e01c0c8790320440c853022044148350320bc0c83cb860040029300a0114828f01e00411801002004078030460040380501e02c0780f01c8ec0780f01201c0580503201c0480701e03c088110b4a142d8110b615c2d8110b611c2d8790b60f24728c51604944813028a1c098150a604c0a81309e054232850ba1540a8551a219c0a8130ba170618650560cc152390660a8cf82b02613c152830c8a04098130ca04c0981314204c308130261940989b1a204c278130ce1946d581002004008010020041180100206c0180100600400801002004008010020040022b00200401805006004018110060440184d00615c0182f0060a04c8370060f1fa = true := by decide +kernel
theorem c112 : R 112 8 0x20040d81b0c60040d8010460041180103e0041881b10a00c0b80703200c0b8010360040d81b0020040080103e0041880300e00c008010020040083100601c01801002001248010046d400803008544018010060140b81102e0440b8b10520d40b8461960dc0b892ce60140081f00203c0080100e010a980500207c0380503200c0280300a05c0380500e0140180700601c048fc3660140280500a06402805010aac048110122c41483501211c0481101214c04892976004008010360041180100208c0080055200c7e8030020040d80104a004118010020040180f0060040081f00208c072a70020940182502e18c008230020940080f00200c1282c3620040180e29e00c0080301e044088410a21015284106a104230c906e1041e65d006074018030060140380703a00c1880700600c0e80300600c0380700e0740183100e00c0180300e0740d8070049140180703a0095080635e00c0380500e0740181b0320bc0c8110321ac1483418a0dc0c81103224aaa80300a03c0180300a01c0280500e0140480501205c03807002014031ad00a01402805010a8c048110121441483501211c04853012044048c070e0040d8010360040f8010360040f80103600c0b80703200c0b8010360040d8010020040080106200c0b807006004008010020040180703a00c008010023f400802356004018050060040180502e0440b81102e1441483502e0bc7f83702e24af78010020040d801036004008230020015080300e00c00801036004128010460040080100601c0180100207c0081b00a0cc008250060940b86300208c0080101e0940080304a00401805006004018050220442084d080a7c208290820bc2e8370820f30d80103608c318010360040f80103600c0d8170c60040d801036004008010020041880500e00c008010020040080500e00c0080100202400802352004018050060040180502ca740b81102e1341483502e0bc0a87902e0f2b5 = true := by decide +kernel
theorem c120 : R 120 8 0x80300600c0180700600c0180900600c0381700200c1280300e05c0180300600c0080300200c12803006004012d90060040381100caec0385100e0d40382f0120dc0381100e0f23180700e10c038010360040080f0020040380300e01c0381900e01c0780300e00c0280700a01c0380503201c038050061fc022d700a044022b900a1444483500a0bc0285300a0f23180100206c00801036004008250020040080100200c038010020040080101a004008050020040181b0020040080d00200401811006044012b7006044018290060bc028370060423180500a024052d50120116980900a0240b8051ba0240280f066014048050120142180902e0141280900a03c0780f00a06c0781300a094071bb01e0240480902e0240a8090120240480902e0240a8110221542682906a1541785419e151688550798140081b00206c0080100200411801000b3c018070060040081f00206c028330020940081f03e0040080300e00c0080100203c0080304a0040180500600401805022044202c9082144208350820bc2e8370820429480259a00c1680300600c0182d0060096580700a01c0180708200c2380308200c208090aa00c208070821616480308200c1082100600c0380500e00c0185f0821b4018030b600c0384100600c2f84102201c0480700601c208030be01c048070820242e80708201c20841295ad1632c45860b16084057caf15d2b90b0adc2c84e56a11c208671ce104208410b21742c84108226c7384108093420858372104208105661642a859082164508410c21642a8585621543285909e164332af29544c0081b00206c0080100a018a98030020041881b10a0040080100206c0f80106200c038030020040080300e00c0080103e0015424b002008db8010060740281d0322140181d00206c0180502cab40b81102e2c41483502e0406683702e24aec = true := by decide +kernel
theorem c128 : R 128 8 0x80900208c0080901604c0080500207c0380103600404803010bc40280500a02401807008a3c048090120240380501201c0b80900e0297780b0220442680b0ae02c0880b08e02c2980b079294008010360040080103e004002e100e004008050020040181b00200400801002004128010020017680300e00c0080100200401811004b3401811006144018350060bc028370060f23c801002004008010020016f8070020040280100200c0d801002004008070060040080104a0040080104a00c0180705a00c0680108a00401811004b1c01851006044018350060bc028370060f25d80100206c008010360040081f0020040080300200c0080100206c00801002004008010020140080100606c0080100200401811006044012c5006044018350060bc0283700624a31801002004008010020040480100200c0f80100200400801002004008005d600c0380300200c0880258600c2880306a00c0880305e0241b803078e740081b04a18c008010460940080100202c008030460040081b03e004008010020016e80301e00c008010020296a80100608c0081b0020040180b0060040180b0060040180b05a0d408811058b041685105a0b86983705a0f2c0801000ba400801036004008250020040080500e00c0080100206c008010020040080100206c008010620140080100606c008010020040080100200401807006004012e7006044012bf0061440183500611c028370060f2b58005ca004188005c60040080100e00c018010020c1708850020c4002df002004002dd00600c0180100cb4c0081d004b3c0e88500206c0081b03600c018030021fc0080237a004018065b60bc08810594af4088510520d0688370220f2e1 = true := by decide +kernel
theorem c136 : R 136 8 0x40d81b03e07c0f81b10a05c0c81703608c1281f03605c0c81703608c1181304a0843082302e0540b81f02e054278110221343383509e0b87383709e0f1e480100206c0081b00206c008010020041880300e00c008010020940081f00200c0b8070060041f81b00208c0081f00207c0081b00605c03821032394018170020fc0d91b002004078010060940080300a00c008030360140b81102e2f40b81108215c0b82e1ca0dc0b892d3e0040080100207c0081f00207c0080103e00c048030460040080100208c0081b002004018090060041d80100202c0980100608c0082300208c0081b00605c0582700608c1086100206c0180b006004018230160b40881109a0b42b82d0220b41782b06e0b41e65d00600c0180300600c0e80700a0640381700606c0380300600c0180300e0140381700606c0380300600c0580500e05c0182300e04c0180901201c0b80303e01c018070120ec0381700607c1381104e1341583504e0bc0983704e04413944bb20040080100200411801000bc978801002004018010020040f80100207c0080104a0040080103e00c0580f02600c068010749540080100200401807006004018110062f40181100615c018110061186e8370060f29f8010020040080300200c0080100200400801002001492530020040080100601c018010060440181100604401857006044018461b60dc0189270e004128010360041180103e0041180103600c0b80103600c108010360041180100208c0080100206c018050060040f80100206c00801006014018010020040425100200c0f80103e00c0480300200c048210220840881117a0842b82105c3641b8210798c40081f0020040080103e0041880900a00c008005e60040080100206c0081b0060140180100206c0d80252200c0080849e0040181f00207c0181d01205c018170020c4018090420bc108110221ac108570420406b8370420f2c0 = true := by decide +kernel
theorem c144 : R 144 8 0x203c0480701207c058090160240580500a01c028090060240280700a0240380901074c0280900e05c0480700a0240530b0160a4088510160d4058290160bc058530160f21b80a62a02c0481501607c048190160218780b01202c0480b02603c0581f01e0940780901e0241980b01202c0980b01602c1180b026048e880b01607c0581304cc5c0581301609c0581701604c0580b01602c0580b0520a40884d0560d4158290560bc158530560f33980700e06c0580700a01c1380500cbc40380502e01c0280652a014038050120540280702e0140b80702e0140381701601c0580701473c0580500a0140280500a0c98288b2660cc459c306a0cc458330a60cc9f52900201c0d80100e06c0480700a01c0380504e01c0280700e0040d80062a0040080700601c0380700601c0280239a01408804606014088050220a41a80505e014298051250dc028070320040381a62601c0480700a0140c80700a021888070020040280902a004008050060140480501201c0280300a03c0380500a01404829010c0404829022144048290120bc048530120f26880306200c0e80303a00c0280300e0740180700600c188030620118780306201c0e80303a00c0b80300e01c0381d02e01c0180500601c0183100e00c0280300872c0280700e064178185fe064088110a20a41a8190a60641e581008c3402815014c2c0281501204c0281501204c0281500a0cc02809012024028190120541380900a0140c81508e02c0280900a0240281901201404815008c2405805016014051c90160240a80a60e024048090120240a80902a0240480902a0545380902a0240a673064c118181260204c0a2ff02621c398150260540a8465f8bb96b2ab028a8c0a8790260540984e5f4be13f8324b20c8fe1c62d204c322f65ea04c0981302604c5081302204c098130c221c0984f0261927e = true := by decide +kernel
theorem c152 : R 152 8 0x100e0640380900e01c0e81900a01c0382700e0140280500e0740281d00e0c40280701201c0280700a0740381d00a01c0426300e0140b80702e020f080900a0140c80503a0140f814642054088110d60a41a81506e0519b81507965c0181d0622140183100a0719a3330060c40381d03a2140181d0060719832f0060140181d00e0740c80700600c0b80300e01c0380300e00c0280300e00c18807006014018043be01403807030cb40c82f0320440886b0520d40c8490320f2ec8311a60c41181f04e05c0e8305e4b7c0e29703a0c40d81f0c60740b86303a0c4c2261042080ee82303a09c7282f022144728110520d0778371ca0f1d98010620041880103e0041880303a0041880303a004188010620040080100e00c018010020c41880100200c018030020040080300600c0025f002008ed80100601c0e81103a0bc0e81103a044148341da0dc0e892a7e0040d801036001958010620140c80106200c0d8166520040d8010360040081b002014038030020040f80100206c0f80300e00c0081b0020016e80300e00c008044ba0040181b00206c0180502e0a40b82f02e0a40886b02e0a07583702e0f2f781d0e8c999281d0ea084178166460519081905e0644881d0ea0747281d02e05c0c8190320740e8850ea11c102db0320640c81d0321d40e31f0e8c712d82704c764108270220818d81902a054088146320643a8190e95540d81b03e07c0f81b10a05c0c8170360896c81f03605c0c81703608c1181304e080eb82302a0540b81f02e054278110221341483509e0b87483709e0f1e480700e06c0780100201c0180700e01c0380704e01c018070060240280300e0740280500e0140380500601c0e80500c7540230d00a0440285100a0441483500a11c0285300a30231 = true := by decide +kernel
theorem c160 : R 160 8 0x103606c0f81f03e06c4281703205c0d82304a07c0d88502e061a781703608c1181304a0843082302e050aa81703e05c0a84f0220440886706a13c230fb06e13c1e40b0020040080103e0040f80103e0040081f006024018010020040082300209400801006024018010020040d83101604c00803046004118010460041181b1a600c1080b04e00c1080104600c0580300200c0582d0520442682d0ae0b41482d05e0ac1b82d07991c02805012024048050320240281901205c0281b012014058050120140480501205c028190120140580501604c028090420141280b02602c0480902a0540481701207c0a8630120240480902a0240b80904604c0881109a0ac1a81308e04c1b81269a04c1e64702e2840b821042084278e702e1d41381504e05c0b8631c60b17382055a05c3a82702a09c0b82709e059a584e6920b41782c4f89ac198423ce0b42181105a1b4131630260bc1389104213c1086109e09c09813022049a382709e09c275c30020c41880100201c013310060040083106234c008310020c4188d30020c40080100600c0180100207c002e30060740181d0060740083100207c003450060740181f038d0c0181d0020c1348010047940080300e0719381d0220745881d0220a41a0f706e0744967303e06c0c81c65e074188311a60c40d81b03a0740e83103cd040e81c67e0741826702e058f181f03a0643a3250ea044088110520d07a8370ea0f1ce80103e0040081b03602402803002004118010020040d8010360040d80300a00c008010020040f80067a00c028030020213280100607c0081f00605c0481700605c0081f0060241082f0420a40886b04215c108281e60dc1083cb2e0040d83110a004188070360619d80106200c0d81d10a0040d8010360040081b03601c0181d0060040081f0020040080300600c0080100200c01803002014008030360040180702cce40b32302e0440886b02e0d40c83702e0f2cb = true := by decide +kernel
theorem c168 : R 168 8 0x80100206c008010060040180100200400801002004008010009cc0080100200401801006004018110060440181100615c018110060b885837006249d980300600c018030060740380504e01c0b80303601c0180300600c0180700a0640381700606c0380300600c0780300e05c0182500c7ac0180901201c0b80303e01c0180701201c0b80303e09c0882709a0a41a82705e1541b82702209c495d90620c41883110a06c0f81d02e074188310620897581d02e0741882304609c1081d06204c108203d208c0e8271ca0440884d1ca0bc148342120dc7283c7920040082300206c0081f00200400800656009898030020040082504a004128010060b4078030020041180104a07c318010460040d80302e03c0c8030420040d801002039388010060940082500603c0180100603c088110822f42081108215c2084620a0dc2083cce60140280b012024028190120140c80902e0140c80900a02c0780900a0240281901205c028430120140580501602c1280b02602c1180b02602c0482d0120240b80902a051a98090120240480902e0240a8130520442682b06a04c1781220604c148130798c41135104607c1181e6520818882103e08c1282503e0b41982104a08c118124de094108610461841681304208c108130220440884d0ce15c3382e2020dc338107ea0040081f0020040d80100207c0080100200c0080300200400823002004008050020040135100200400801002004008004da0040080302200c1480302200c0880305200c170ff06e00c1e4a500206c0081b00206c0081b0020040080106200c038030020041180104a0040f80106206c0181700e0640181700206c008230020940081f0020c40d88500605c038210323940181700206c0080101e0040182500200c021570060040180502e0440b8b102e0442083502e1187e83702e24b86 = true := by decide +kernel
theorem c176 : R 176 3 0x81b03607c0f81f0362140b81902e06c1282503e06c1982502e1dc0d823036084138210360840a81703e0840a84f0222841a8110a213c1711306e13c1e3c90620c44283106206c0d81d03a0741883110a0c40f81b03a0740e83103e0940e81d03a0c41982502e1dc0f81d0321d40887505e044f78a10684441b875078f7c1f83f07e0fc1c8390720fcf681b03a0fc1f83b10e0e41c83f0360741d8450720fc0d29b0760ec19845036064318110c60f4088511360d43182e21e0d9e4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 8 0x84212e10c3b8250ee0cc1285f04c2541982708209c2f8f10be29c2f85f0be17c2082708217c2f89b0be1dc2087309e4142f86d0be17c158730da1003385f0820cc2085f0660cc08811022134a109305215ca182f2860dca183cb2e0b04882d0420b41008f0842342186704022c2184f040224168410820842c85508619c1089b08619c208f105a0b4150870820b4368670b20ac2186705a1b42186705a184218670540e42184f056194088110221348c8572320b8048372320f48c810c34210410810c21b03f07c0f41e4330770d81d03989a0e01bc3306d0da1b0350680cc150228670da19832811022044268290ae11c1700706e0440839d04818c12877046184128230c20941106105817c1682304a1b41189b04a1b42f85f0461042a82d046094308250da0a82e8250da0943682505617c1686d0ce1041582d04a0b415829052044268df05237c148df05c0141b8df05165c0b8170260b4108160b604c0a82709e0582c82702e1042082102e09c0a82714205c7882702e1042082b08209c278400ae1602a84102629c3282704209c0982709e0843081111e4042682906a404238c506e404239010795ac1905302604c098610281440981409e04c0a81302a0ac2e8551360543185409a0542a81514e04c0a82a0961c8248330ee0ac190470560cc1504505604c3284f20a04c3281314e1940981302604c088110221341483518810c6282f18a1246283cc0a0c82081302604c0a03f0261840a891026054098150561742a8150aa26c0a89b0aa0545381302a0ac1982a07a1981d8330da0ac1982a0720ac098610261940981302604c098610c20440881109a0a41a8c505e3141e8c50923141e5ac06c0d01903005c0b01502906c09c290240440840801f08c0700d01923c05c1b91f0f23148f8c50200500901001c0300594306c0200300518a0400100118a0dc6284918a3146284718a0446298f18a1246290918a36aaa = true := by decide +kernel
theorem c8 : R 8 8 0x4588a825046094308222260941111105443c168230be26c4d85f0461006a82d0460941282a15e17c1686d04a1b41286d04a1dc1684f0561cc1686704a1dc2082b05a0941682b0220440884d1be15c6f8111be1180e8371be0f2cb10d0c60943b10a21041c121050bc408800fe1fa1007d85f13617c3185c1f217c538401ee13c8285f13617c4d89b0be17c2085908217c2f85e15a17c200750be1042e8410be1042e8110203d0798110a20a41a84705c06c1b8110796b40f8d303e08c1282303c3c41186103c3bc100ed04207c2f85f03e3c4698210ba0840f85f0be17c3685e1d42ac2f8400e617c1085409a084118211421545386537a084278230c20842a81102258c5882906a58c239630200641b96312570c0b8170420b4108161d20987382709e0587282702e1042082102e1745389b04e05c208401521041384f08038c2c07108209c2a8271420843082704209c2a82709e084308110224042682906a4042301706e404089011255ac0c8630303806f0dd02836c0a8181b20540c0d702a0642a8a70da4140c8a702a26c0c86302a29c279050322686a8590ba0642e8a71360542c85504e150538270a81bc2a81502a29c0a81502a05453811022478698110220a41a91f05e47c3c91f07986c120d104a08c1282219e0943082219a0b06582d0460942f85f0460943685f1e21042a82d0460943b8770542842f82d0da094368410560b41282d09e0ac3282d0ce0943082d0560a41484709a37c2b8df05e37c140113d637c1e597048324128770461841282304a0886382d04e0b41185e18a08c318250be17c1184104e0b4118321860943b82d0da13c828250da0943b87705617c1686d04a1041904705a094168330220440884d1bc3046f8351be118078371be0f2d60be17a0ac090bb0542e05b82a16a0ac270b21620ac0982a15c2b0558541521505382b09c2905182b0aa0a85082b0561cc3682a0d42183482b0560ac1584f0542784e09b0560ac1582b05613c150990520a40884d0520d42382e01802c148290520f30d = true := by decide +kernel
theorem c16 : R 16 8 0x8242b208c3b8230da07c308122ae08c3b8210c2198aa81f0c2088a98230c21dc1181e26e0809382103e08c1210504a07c160db04207c118230242ec128210c208c3082d0260841182102619c148290520442686705219c1703106e19c1e5d903e07c1182303e18c3082102a0840f8250be08c0f8230c207c7882102a0840f82504a08c308250da0ac2f82d0da0941081304208c1084f0261941084f046184108130ce044088511be0d43382f0ce040178370ce0f2aa81b0c4540a781b0c6088a681f0c2050a58180a205c2781b0c606c3b81b03e07c0f8630c205c0c8170360888181e1e206c4281703205c0d82219e088630b904e0803f82302c16c0a04f02e1d40f86302e0542714909e0440884d0520d42784605a0dc2783cc8c518a28842845009f13d0ea2146913a2721889b87424a1d4421102003a06c8751082d84a08e0f81843a03e26a0bc088110221ac148340560dc0883c76605c0b8210420840b87502a2442782702e0a87f82102e09c0a82709e05c7882702e0b41682b06609c2782d0da1083d82d02604c1384f0421842713304e0841381304e13c108610e60440884d0520d43982e0520dc398110e60f2cb1311e20607012e25a0643b8151360602881509e064488262544a40a12702a0609281512213c0a81821c3f0768181ce0606b81503032c130b504c2303c05f02a0540a81502a05091121022044088510520d42382e04e14c0883cb2e05c0b8210420840b87504e0540b8631a60b42082102e09c0a82702e09c278171e20b41682b08210c3382d04e13c1686d09c47c1381304e0841384f0421842790504e04c1384f026194398110221348c8350e60b8128370e60f439810b860688e81b0c60888d81f0c207c3081b0c60588c81912206c0d81f03e07c0d88502e0640b8631a60887d81f03605c0c81703646c1182302609c1008b04605c0a81703e05c3181509e044278110222f41485709e0b81183709e042cb = true := by decide +kernel
theorem c24 : R 24 3 0x206c3b87703e08c0f81b1a61d89d81704c4ac0b81a22c42c0f8d30360586f81703607c308230c2268b281f0c206c698622c605c2782709e29cde81709e06c678622c2094120bf0860b04282502e0cc0b81f02e0cc50811022144508110520d45082e06e0dc5083cce457c3681b0ee07c4d81b0c6058ae81a1c205c2781b0c606c3b87703c54c0f81a272058948170344508481f0360586e817034340640bc12c2404106302c14c0b81f02c10408811022044088110520d42382e06a0dc08892ad607c0f8230c21dc1181f0c60840a82103e090838230c207c7882303e0840a82103e0941282b0660b0408250461840f8770ec56c1084f0661cc1084f03e1dc0981304208c108130ce0440884d0520d4338110ce0b8198370ce0f2cb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0x1a0320600b81602a050098120220400780e01b3740600b9093740500901001c0300500800c0148499121000c088110221341483508e0b8008370220f1e4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [9, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613011357469647 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127425__k13

open PEqualNP.Outside.V_meta_127425__k13 in
theorem PEqualNP.Outside.V_meta_127425__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613011357469647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613011357469647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  · apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
