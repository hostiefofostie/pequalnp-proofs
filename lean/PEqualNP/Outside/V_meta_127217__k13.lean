import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127217__k13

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
def target : Nat := 18086221013971315327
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
def rootClique : List Nat := [12297829382473034410,17361641481138401520,18446462603027742720,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [32, 40, 44, 45, 47, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [32, 40, 44, 45, 47, 63] = 2 := by decide +kernel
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
    let code := s % 1024
    let tail := s >>> 10
    if code < 512 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-512]?.getD 0) && edges book next width ts tail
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
def book : Codebook := ⟨[], #[0x23,0x13,0x43,0x7,0x103,0xb,0x203,0x83,0xa3,0x53,0x93,0x17,0x143,0x123,0xf34c10,0x27,0x2b,0xc3,0x2796400,0x63,0x3acd304,0x107,0xc12480,0xf24800,0x2796480,0x1b65840,0x4b,0x10b,0xc71840,0x714c10,0x113,0x87,0x704800,0x47,0xf2ca08,0x33,0x183,0x278d304,0x403,0x8b,0x1b,0x1a3,0xf,0x1345840,0x20b,0x57,0x70ca08,0xd3,0xe18704,0xab,0x243,0x207,0xa7,0x1870c10,0x25,0x97,0xe3,0x223,0x213,0x70d344,0x278d30c,0x1b24800,0x193,0x130c714,0x49,0x12b,0x303,0x2796410,0x18b,0x1c3,0x2fadb24,0x187,0x117,0x1b2ca08,0x4f,0x1a49304,0x5b,0x141,0x2786880,0x2f,0x716400,0x14b,0x716410,0x153,0x2cf38c0,0x2882410,0x1304800,0x27cd304,0x45,0xe18714,0xb3,0x127,0xc12484,0x75d344,0x130ca08,0x2400824,0x283,0x3acd344,0xf2db64,0xc1470c,0x6b,0x1b2cf34,0x135c714,0x2faea88,0x27cc704,0x147,0xe79a48,0xf34c50,0x8f,0xcb,0x73,0x29,0x716480,0x38c2400,0x1a78e18,0xf2c800,0x734c10,0xd7,0x343,0x70d348,0x9b,0xe1870c,0x1a49344,0x38cd304,0x786880,0xe1a688,0x37,0x2fac800,0x724800,0xa0c714,0x15,0x714c00,0x130c718,0x71a688,0x323,0x1b64800,0x275d344,0x67,0x1365840,0x27a6880,0x1ab,0x241470c,0x2400804,0xc7,0x1b65870,0xf34c70,0x2fadb2c,0xeb,0x1b65850,0xf34800,0x2fedb24,0x38c1300,0x121,0x10f,0x313,0x253,0x2faca08,0x2482824,0x1be78c0,0xc124c0,0x275d304,0x51,0x1a7,0x30b,0x31,0x38c2404,0x27cd30c,0xdb,0x133,0x197,0x157,0x714c50,0xd,0x2c71840,0x70da48,0x22b,0x70c800,0x2fecf24,0x11b,0xe7,0x2a8a618,0x19,0x2f7db64,0x2cf2880,0x24b,0x70d340,0xc10704,0x2784800,0x70ca00,0x2786800,0x278d300,0x281,0x27a4800,0x181,0xf3,0x163,0x75d348,0x1345870,0x1345850,0x714c70,0x2a8d304,0x1344800,0x1345800,0xc51840,0x149,0x145,0x3acd300,0x38c2480,0x2796404,0x27cc70c,0x278d324,0x85,0xf24850,0x135c718,0xf7db64,0x1f,0x91,0x2aadb24,0x13c78c0,0xa0d344,0x716450,0x2410c70,0x2f7db24,0x130ce18,0x275d30c,0x72ca08,0x27d2400,0x75d340,0x38c5304,0x2acd304,0x241,0x3f,0x1386880,0x27cd344,0x27cd348,0xf26880,0x3acc704,0x27cda48,0x27cc714,0x27cc718,0x2c24800,0x1b678c0,0x27cce18,0x1b3,0x19b,0x1d3,0x1aedb24,0x1acd344,0x2cf0800,0x2a3,0xb7,0xcf,0x2618704,0xaf,0x714800,0xf70c10,0x7d,0x3ac9300,0x26cd304,0x1acd304,0x796410,0x796400,0x796480,0x2fa4800,0x8d,0x2d,0x1d,0x39,0x61,0x2fb6c24,0x704850]⟩
def extraWords : Array Nat := #[0x8888888888888888,0x5555555555555555,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xffaaffaaffaaffaa,0xffffffffffff0000,0x55005500550055,0x7777777777777777,0xffffffffaaaaaaaa,0xffffffff,0xfffff0f000000000,0xfafaaaaafafaaaaa,0xf0f0f0f0f0f0f0f,0xccccc0c0ccccc0c0,0xfffffffff0f00000,0xf0f0f0f000000000,0xfffffffff0f0f0f0,0xffff0000ffff,0x3333333333333333,0xaaaaaaaa00000000,0xcccccccc00000000,0xff00ff00ff00ff,0xffff000000000000,0x5500550055005500,0xfffff0f0aaaaa0a0,0xaaaa0000aaaa0000,0xffff0000,0xf0f0f0f0fffff0f0,0xfafafafaf0f0f0f0,0xfff0fff0ff00ff00,0xffff0f0fffff0f0f,0xffffffffff00ff00,0xf0f0f0f0f0f00000,0xffffffff0000ffff,0xf0f55555f5f,0xcccc0000cccc0000,0x33333f3f33333f3f,0xf0f00000f0f0,0xf0f0f0f0a0a0a0a0,0xaaaaa0a0aaaaa0a0,0xff88ff88ff88ff88,0x8888808088888080,0xffffffff55555555,0xffff0000f0f00000,0xcc88cc88cc88cc88,0xf0f00000f0f,0xa0a0a0a0a0a0a0a0,0xffff5555ffff5555,0x5555555500000000,0x8888888800000000,0xfafaf0f0fafaf0f0,0xfff0ff00fff0ff00,0xf0f0f0f0f0a0f0a0,0x505555505055555,0xffff,0xc0c0c0c0c0c0c0c0,0xffffaaaaffffaaaa,0xffffffff88888888,0xf0f00000f0f0000,0xf0f0fffff0f0ffff,0xf0fffff0f0fffff,0xfafafafafafafafa,0xffffffffaaaa0000,0xffffffffcccc0000,0xcccccccc88888888,0xfffff0f0ffff0000,0xc8c88888c8c88888,0xf000f00ff00ff,0x77777f7f77777f7f,0xaaafaaafaaffaaff,0xdddddddddddddddd,0xffffffffa0a0a0a0,0xf0f0a0a0f0f0a0a0,0xfafafafaaaaaaaaa,0xf8f8f8f8f0f0f0f0,0xfffff0f0ffffa0a0,0x5550555055005500,0xaaaaaaaa,0x8888000088880000,0xfafafafa00000000,0xffffffffffaaffaa,0xffaaffaa00000000,0xfcfcf0f0fcfcf0f0,0xfffff0f0f0f0f0f0,0x77007700770077,0xf8f88888f8f88888,0x3377337733773377,0xfafa0000f0f00000,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xf0f0f000f0f0f000,0xffff5555ffff0000,0xfffaffaafffaffaa,0xfffffafaaaaaaaaa,0xf0a0f0a0f0a0f0a0,0xfcfcccccfcfccccc,0xf5f55555f5f55555,0x5555555555005500,0xf0f0f0f080808080,0x55555f5f55555f5f,0xf0f50055f0f50055,0x55555555,0xf5f5f5f5f5f5f5f5,0x8080808080808080,0xffffffff77777777,0xfffafffaffaaffaa,0x5005500050055,0x5000500550055,0x5050505050505050,0xffaa0000ffaa0000,0xffff5050ffff5050,0x7700770077007700,0xffff7777ffff7777,0xffffffff88880000,0xccddccddccddccdd,0xf0f5f0f5f0f5f0f5,0xffffffff00550055,0x505050555555555,0xfffff0f088888080,0xfffff0f0fffff0a0,0x50555555555,0x3737777737377777,0xf8f8f8f8f8f8f8f8,0xffff8888ffff8888,0xd5d5d5d5d5d5d5d5,0xffff555555555555,0x7777777700000000,0xf8f8f8f800000000,0xffffffff80808080,0xf0f08080f0f08080,0xf8f8f0f0f8f8f0f0,0xffff0055ffff0055,0x55005500000000,0xffffffffffaa0000,0xa8a88888a8a88888,0xf7f77777f7f77777,0xffff777777777777,0x707777707077777,0xfffff0f0ffff8080,0xf8f80000f0f00000,0xfffff0f0ffaaf0a0,0x5555000055550000,0xfffafffafffafffa,0xffffffaaffffffaa,0xffff0000aaaa0000,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaaaa0000,0xf5f50000f5f50000,0x5550555055505550,0xf7f7f7f7f7f7f7f7,0xfffafffa00000000,0xfffffffff0a0f0a0,0xf0f0f0a0f0f0f0a0,0xfffaf0f0fffaf0f0,0xffffffffaaaaa0a0,0xddddd0d0ddddd0d0,0xffff7777ffff0000,0xffff0055ffff0000,0xf0f00000f0a00000,0xfafaf0f0aaaaa0a0,0xccccc0c088888080,0xf0f77777f7f,0xf0f00550f5f,0xffffaaaaaaaaaaaa,0x7070707070707070,0x7777000077770000,0xffff888888888888,0x50005000500050,0x55000000550000,0xffaaffa0ffaaffa0,0xfffff0f0fafaf0f0,0x555555555555,0xf7f70000f7f70000,0xffff7070ffff7070,0x777777777777,0xf0f50000f0f50000,0xffff0050ffff0050,0xaaffaaaaaaffaaaa,0xaaff0055aaff0055,0xfcfcf0f0a8a8a0a0,0x55005f0055005f,0x5757777757577777,0xccddc0d0ccddc0d0,0x5050f0f55555f5f,0x3030f0f57575f5f,0xcccccfcfdddddfdf,0xffffffff55555f5f,0x33333f3f77777f7f,0xf0f50005f0f50055]
def p9u3d0 := pageBank extraWords 12 1 8 #[0xff]
def p9u3d1 := pageBank extraWords 11 16 13 #[0x37fa7fc7fe4ff2ef87dd5fca7e97f4afadbcdfe6f74fd85fc2fa]
def p9u3d2 := pageBank extraWords 10 85 23 #[0x2405f400aff83017f0802fe1405b4080bc82057e8412fd082dba1037f4209fa8c02faac05f4180be84017d0002fd,0x3ffc283778106fb0c0dee241bdc68efb9f06f70a0dce041bcc304fd8909fb0613f61027ec284f5930b6a8c02fe,0x24257d104af85094f2426bef0257c084ad860b6f1216de0c2dbc205b7810b6b0c0dfe241bfc1837b8406f7003bfe,0x9dfc1829f84053f141b7e1414bc0829d8a273f0c12be2425fc008bf83095f0812be1425bc009bf801e7f0212f6,0x5dfc30177c501ef8805df000fbc3007dc300fb8801f70011ec3029f89053f060afe1015fc006ff85056f020af6,0x37fe00cdfc300efc01eff1204ff]
def p9u3d3 := pageBank extraWords 9 160 32 #[0x18040dfd00043bfd003e02fd04040df1180413f50c0413f5100413f5000008f51856027a00044ef9180602baac0802fa000c02fd000602fd000802fd000202f1,0x100202f218040a7d24040a790c040afd10040afd00041bfd14040ad904040af1004402fd000426fd007802fd040412f1180416dd0c0416dd100416dd000007dd,0x182616d5242616d50c2616d5102616d5000437fd000c2b7e180602be00043dfd240802fa005604fe00042efd180a02da140602da100a02da180202f20c0202f2,0x100df5183e0dae243e0dee180a0dce141a3bce7c0a0dce18020de6041a3be67c020de6180613b6240813f600262ef5180a13d6140613d6100a13d6002607d5,0x1a66fd18060dae24080dee000c1fbe00121ffe180a0dde14060dce100a0dce000a3bde003e05de001a07dd18020df60c020de610020de600023bf6003e01f6,0x1012f52444123e880a129e242426be004426be1424269e1478129e880212b6042426b6f00212b61806169e240816de180216d60c0216d6100216d6001016d5,0x240812be180a129e004405de1406129e100a129e000e12dd000c26be001226fe000a26de000a3cde180212b6004401f60c0212b6100212b6000226f6007801f6,0x21bf600100af5000c4e7e00084efe0c141b3e00380a7e14060a5e100a0a5e14141b5e000e0a5d0c020a7610020a7604141b7610144e7e0012227e004403be,0xc08f6000608f6000808f618060a3e24080a7e00121b7e00061bbe00001cfe180a0a5e14060ade100a0ade000a1bde000e0add18020a760c020af610020af6,0x637be000c3dbe000019ff000866fe00122efe000a37de180a039f000a3dde000a2ede000c07de000607de000807de000237f6180601b700023df600022ef6]
def p9u3d4 := pageBank extraWords 8 118 39 #[0x1e00405e20000301f740000303ee80000807dd00307c057ac0101037c4002021df8807c0202f100001811ea00001823d400004047a8018044e790020089df20060080bc400601017880100202f1,0x8085de2c0301028f640802053c8024041b79001808377a0000e00bf580a02052ca80c040ad940280815b20050106f658020205389804040af140080815e20010106fc404401017880040426f1,0x7c11eac1f028363983e0106d300003213f600484c5deac050184e5800a13176a80182607d500184c0faa0040981f56408130b6a80003202fa60280c0534001010dfc58060101590004043df1,0x642dbcc030085a5800c080b6a800c1016d50020202daa0000c837b80001f337eb014060d8e00307c0b3c0060681f740003b03ee80003e07dd6018041b4c0060f806d800c0806fa8000103bf5,0xe00414ec0000c84af80440501cf00004407dd0030144d3c0000389b740003c03ee80880601b60030044d6c00011023d400608095a80001026f50000f011ea00911098f804405134f00880226b6,0x201c15ba0000386f7580601051b000c021bb600007003ec00604029d400608057a8010100af500002037ea01c01828b94060a0d8f0014380a5e00181c14ba004038297400e0a0dae9804141b36,0xf40fba000038bb74006011bdb0018023db60000206fea00601822d8000081efa8000102ef500006414fc00004871f80001c01d73014060a1e00280c373c000028737800c07052e800c0e0add,0x11ff00005c66fd00280c6f3c006028f678000071bee801806079e]
def p9u3d5 := pageBank extraWords 7 30 47 #[0x1100c116a000000b08f740000c1f03ce8000183e08b50000004c47ea000190985b540003202053c8000243802790000e00c055b80a03010286401406020dcc8000143802d9c03008081462006010106ec40003801017880307c0202b1,0x11fe80000c1037b500002870071c00c03038287400006070dce8000003807dd0000e00c034c00c0304028d400006080dda8000003808f50050e00c141c006070506c740003807052e80e00c020a26]
def p9u3d6 := pageBank extraWords 6 6 40 #[0x7006078d00700608a5e00c0e0a0d004c2c23d42870060289e00c0202a1]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 23 15 #[0x13fd6bf81ff04fe49fc6bf9cff59fe0bfc1779c7f2ffe7dfc07f80fb02fd,0x5ff837f20fe21fc47f8aff14fe]
def p10u2d2 := pageBank extraWords 10 175 25 #[0x1a017e9c80bf4091dfa6002fd59017e8280b740831ba7002fd2f017e9f00bf408dbface02fd01017c8080bd40405e28e02f5,0x1047a80023d45c05fa0c02fd20017e8800bf44405fa2a02fd14017e8480bf40863fa5602fd5a017e8180bf41005fa4802fd,0x1197b1d007d96803ec0601f60400fb0d007d8e403ec024ff67c00fb2c807d81403ac5201d62f00fb1f007d804d1ecf601f6,0x600ff0a807d80075fc0601fe0400ff12007d80053bc7001f600047e8b807d81803ec4001f61000fb08807d85003ec1201f6,0x3902ef0297f7a3c0bbc0a2dd60503ee8001f749071ec0a38de0617ff00121f8685ffc0a2fde061f7f00141f8e47df40a3ede,0x3fe8b81778180bbc0a52de5102ef0284378440bbc0a15de050a6f048177814ddbd2005de0501ef02017781449bc0a1ade,0x29ff0486bf8007ffc061abe0019ff088e7f80093fc721abe0602ff00147f8800bbcb405de0501ff02017f8005becb205de,0x6027f10013f81021fc2204fe040aff02053f82409fc080ef600077b020a3f80051fc0803ee0401df00103f82449fc0624be,0xf01bf0003df80c2bfc0614fe0901ff1a00f780069bcc003f60c01ff0600fe80019fc000cfa0405ff0202df80016fc0817fe,0x913ff0009ff82483ec0041f6090bbf03027f84412fc12157e002dff0b80ff81807fc0c03be2001ff0800ff84407fc1e03fe,0x153f80149fc0c21fe0010ff0024ff80085fc001ede00257f000b3f80125fc0c117e060abf03051f8003bfc1291fe]
def p10u2d3 := pageBank extraWords 9 452 33 #[0xf8010178810123bc5800405e3640202f15201016881010634409a005e3ec0202f1020236f8e70080bc4311c05ea0c8e02f50847017a802386354019c8fea000202f1,0xa010168af0080bc5f00405e25c0202f10c010178a00080bc4800405e2440202f102320178ba0080bc4080863e2ac0202f1b4010178830080bc4200405e2049e02f1,0x1836ee804a00bf400c0cffa180202f92a010178830080be4200405f2900202f170010178860080bd4a00405e2240202f10601017a840080bd4d00405e2e40202f1,0xa14016c850180b74201405ba143402d90c020c6e801886374180831ba100418dd00300c6ea41c00bd40000fbfa0090027d342f017c8028009f428f805b200de02fd,0xe017a841400be400a005f2008002fd0624015e802980bf4486805f2007e02fd061a015e801980bf4012405fae43402b9002b187eb00180af400012bfa180a02dd,0x6101fe8000187f4202c05fa1016027d000b013e840b80bf4301005fa800802fd0810017e910200bf4205405fa102802fd1204017e84010c7f5581005fa101c02f5,0x4003017e900180bf4880c05fa3c0602fd1e03013e8007809f4185405fa0c2802fd1203017e83010c7f5580c05fad00602dd0034016ee00180bd4600c05f2001802f9,0x21017e800018bf4010805fa003c02dd004a017c801600bf4304404fa182a027d0c14013e800e80bf4009c05fa00b802fd0c2b013e802d80bf4b80c05fa180602fd,0x3047a8002023d4006811ea007208f50008537a8038823d4016411ea000a08d50008386a8017823d400f811ea0010a5f50096047a802a00bf40000fdfa184202fd,0x801047a8027823d401f011ea005208d50068047a803d823d4005c11ea000c08f50020047a8008023d4004411ea002808f50009047a80041ffd401a411ea00b408f5,0xa0300eb04028075800040faa185201d6520300eb0414807580004abaa00900176005000bb0040805d8013cd1ec010001760c01047a8019023d400e811ea0c0208f5,0x120400fb04008cbd9d01003ec00082af60000157b040180798200c036c007e01f6061a00db0019807d8012403ec00e401f6060127db0041807d8020803ec180a01d6,0x740300fb34018075800d003ac300601f2000c00f9002b00fd80000adec101601f6080b00bb0005805d8205c03ec180801f6400400fb0408007d8881003ec102801f6,0xc01193b0025807d8018c03ec00b601f62e0300fb0601807d8300c036c800601f6200300fb1101807d8780c03ec3c060176000f00bb030a007d8480c03ec0c0232f6,0x15047a8001823f4001011fa004808f50038047a802a007d800014fec184201f6002100fb0021007d8007803ac005801f60c1100bb060a005d8007403ec004e01f6,0x2f03ee80029417800f80fba182a01760c0300df030a807d8205403ec007404fe004000fb0312006d8014c03ec000c29de002901ef00020a7780000abba000c08fd,0x7503ee800181f7400100fba004807dd001a03ee801c81f74001d53ba010807dd0007546e803a01f7401cc0faa144838d6003803ee8024069f800cc5fdc0090055e,0x5103ee803701f7402400fba140607dd080503ee802f81f74023c0fba005a07d5001703ee800301f7400400fba002207dd001503ee800a01f7400240fba000e85dd,0xa03124f000294f7800fc0bbc14061a9e000519ef0002927783014bfbc0130055e08052fe7004b8157830145bac14062dd6080516eb000295f5430140fba00a407dd,0x80b02af000581578205c0bbc180805de0805296f510201778201421bc440805de08050aef04028537848100bbc100a0ed60005076b040280f382014073c008005de,0xa20501ef050800f78881407bc3c0a03de1e0501af000781578280c2bbc140614de120501ef053700e78017407bc00005dde0a6001eb050600f68001419b4101605de,0x51ae70021017780000d5bc005805de0c1102af060285578301428bc000a1dde000513ef00430177802680bbc000a99de2e0501ef060280f783014073c14a403de,0x400402ef00030b7d8000c5bec00082df600002bfa800301ff400800fba00b407dd000303fe800201ff401640fba00a805de0c0510ef0002887783014a4bc000a35de,0x4dff0000193f4205c075c102003ae0003075b00018a2f80100077c001253fe00270d7f001f80ef8002467fc00921abe00052def060280ef9001407bc00a204fe,0x12040bbf1104811f848102afc00160ef6000b073b090203bd800104bea00200ef60009077b0000097d4002c51fc0016287e009b027f00022ab780010c9fa002028fe,0x5d066d000610fc800306df200bc04febc0405bf0002087b800103dbc00084afe0004165f0002077b8002433fc000819fe00000cff0902107d8001083ec24080b7e,0xc0f019f001380fb8000c83ec1868039e0c6001db0001a1fd83030077c001e0c7e000321fb00018dbf430300774001e0c7aba0c01ed0c0190fc8600c6df2000036fd,0x60ebf0000163f8002557fc012227fe0009267f0000133f8009c83ec0012547e000620fb00048b1f8000d277c008403be001e01ef002500ff83044067c000c03be,0x567e8000113740000edfa000c927e]
def p10u2d4 := pageBank extraWords 8 469 41 #[0x60010c68808100809c40279a005e20000fa01f10100010138806f0080bc4000860dba202500202f100606700f880004e00bd400311c31aa000c8e18d50008470c6a80060080bc400180405e200100202f1,0xac0801017880041500bc40000a805e201c80202f10c024f015880830080bc404100405e3800c0202b10000014af88c290080b4690180405a220a40202d11802020c688001188634430080831a220040418d1,0x6801016880560180bc400015805e201840601f100006100f8880b0080bc440580404e2002c020271102e0101788c040080bc600200405e220400202f1440801017888011900bc7a0200405e220040431f1,0xb80101788c2b00809c402d80405e2b80c0202f11806010178c0030080bc500180405e2880c0202f13c060101789e0300809c400780404e218046402f1e8060101788601010c7c6b0180405e3a00c0202d1,0x180a0101688a030080b4440280405a2012002027100a001013880540080bc461080405e200840202f1000001317880420080bc400f00405a200b00202f118220101388c0119009c402580405e2018c0202f1,0xc2a01017888150080bc402000405e218900202b100a60101788c1400809c400e80405e2009c0202f10c2801017892030080bc440a00405e248100202f1007e010178861a0080ac401980405e201240202f1,0x180a14012c80050e80b6450185005b220142802d914061a014c80051980b6400017031ba000c6218dd0008310c6e803001862740001f449ea012034027900662f0174800528009640001bc31ba3054020271,0x4317e80040f00b7400212805f200105802bd00081d017680000c80bf400583805ea002c1c027500200e017a800b1400be40058a004f200405002f9004e1a017c80091980be4024868057200ac6003bd,0x26ee80060e809f400016005fa00009802fd00007e01fe80000198bf400f00c05ba01280602f9004e030176805c0180af4001a1c05e2003c1802790006430178800006187e4000010fdfa00104202ed,0x61a045a800019823d400012411ea0000d271f500e203045a8006028235400280c11aa00100a08d5000c08386a8003041c354002020e1aa0000900875000050043a800057023d40002b411ea0000e296f5,0xc047880004400fd400000111ea00101608f500080b043a800005821d400205c11ea00180808f5004004047a800408023d400881011ea00102808f5001204047a8004041ffd403481011ea00007e08f5,0x5b047a801701823d400300c11ea00800608f5002003047a801101823d400780c11ea003c06087500000f043a80030a023d400480c11ea000c107ff500d203047a803401823540000d011aa00300608f1,0x829046a800040821d400020010ea0000a808f500000044fa800610823d400008411ea00008408f500001e046a800016023d400304410ea001828087500001d047a800013823d400027411ea0018d20875,0xc012aea80030095754002004abaa001864087500004b047a800031823d40018c811ea00e80608f5000832047a803a02023d40001c811ea000c9e08b5000083047a800041023d40030a411aa00a40608d5,0x7700fb0000058abd800002c54ec00000845f5000010157b000000117d440b80c034c20400601a6000003155b003f01806d803900c036c3014060196000c0103ea80030081f540020040faa30a4060196,0xc60300f30c34018065860600c0364003c1801720006011b788000008dbc4003158076c00001e5676000003457a80000022bd400208403cc00103c01d600082c00db00040e8079800006403ec00109601e6,0x624045a800029823d40000015fea00000244d5000c1d00bb00002c007d800013003ec001896017600008c00fb000045807d802100c036c00780601d6182203009b000601806d860780c026c009c0601e6,0x843a6e80063981f540019cc0faa0010e607d500483803ea80002401d740001400eba00000077fe00800300db0000031577400000cabba00000855dd000c15043a80030a823d400205411ea00008008f5,0xe03ea80040181f340001000fba000c48079d00005303ee80001f81f740018680f3a00006607dd00000059ee80002481f740002c80fb2021006079d0000b103ee80063a01f740002c00fba0010e807cd,0xc03ec80003280f74000000cbba00101607dd00080b03ae80000581d7400205c0fba00180807dd00081003ee80110201f740020540fba00102807dd00120403ee800403a177403a8100fba00101c07d5,0x9e03ee80063a81d7400b80c0fba00180607dd00200303ee80110181f7400780c0fba003c06075d00000f03ae80030a81f740018500fba00240607dd00060742ee80750181f7403000c0faa00300607d9,0x9803ae80042f81f3400025c0eba00185a07d500062d03ea80041681f540001500fba00184207dd00002103ee80002101f740000b00fba001822075d000c1503ae80060a01d740000740fba00004e07dd,0x180a0316cb00060295f5400280cafaa00100a57d5000c5203ae80001a81f740000d40f9a00010c07dd00009a03ee80004c81f7402900c0fba01440607dd00dc0303ce80042901f740288100fba0018be07dd,0x8d02ef0004028d738000010d5bc001058059e0008050ee700000c817780058141dac002c0a0e5600080512ea80050803b580000144baa205c0a038e100a1001c700050183a58020014073c00fc0a039e,0x4c02ef00051a80f38021014073c0000d403de182205018f00060280e78607814063c00144e03ce010c0501cf00062e80e7800000cd7ba0000006bdd180a6001cb0c050600e6800781418b400100a21ce,0x200314570000002d3f800000141fc0000008dfe0000062bfa80000195fd4000010afea0000b607dd00400303ee80200201f740001e00bbc00146a9fce00f0051ae70000001b3740030143abc00000a58de,0xb12fa800005895d40048104bea00003c0ed600004a077b000008097d40000244bea017816287a00001905bf000000067f80000116bba00001664fd00000b323e80000f0a378000040c9fa0040060ea6,0x80b3cbe80000211374000010edfa00001223fd00000411fe80000ca87d800006447fa00000023fd00001920fb00000c85df800004432fc000032157e00005e077b005e05839d80000641dec0024160e76,0x35b7a80060190ed800000cf5ea00001e367d18ba0c01cd000f2e8316800600cd7b230300643b2001e0c21b9000c019ebc40078306cf2000c8636f100000c35ec8000061ebc400010c6de200000879fd,0x46dd00004c20fb0000019137400000cedfa00180687b6]
def p10u2d5 := pageBank extraWords 7 140 42 #[0x2b187c420840202e100040098bc420780202d1082c0080ac4212c0202e100770080bc4002c5402f1000b15009c400405402f1005c008634418046218d108011886345800c021891006f008634400013818d5,0x5c0186274307402027100580080bc401300202f14e030080b8420740202e100190080bc40000024dd10c4b00809c402300202f1008b0080bc4000c0262f13c030080b47180c0202e1b8030080ac4003cac0271,0x6223c400000889f50004108239400103c08d5000416022d400103a08e500000c823d40000064ddd0000021377400781c02d5004a0700bc400785002d900005000be430143a025900052c00b6420143a02c9,0x10018aa9800000645b5000625821d400011808f5000045823d4018c0608e5000425823940000ee08f500060e821d40000b008f5000026023d400011203f5001e0182354009c0608e5009d01822d4003c180871,0x100701f54205c06078d0000021973400016e07d500000028bf400008c01d100030091354003c023671000007a29d400100244d500000088fd4000002a2f5000005917d4000016457500000f0ab5800002045f5,0x41a81f3400183a075d00002c01f7400009807dd00270181f34027806079d000f0601d6400001865d900000b9977400000c65dd00041081f34001058079d00040e81f3400003207dd000b0701f54002c1c0755,0x2e3f4000000a3fd0000019b37400000aa3dd0000021b37400000a23dd000b0289754002c0a255500003503b5800142025d50a100183a180000f007dd00354f81f3401e06a07cd00350181f3400011a07dd,0x71e7d4002c1c797500000708fd40000bc25f5005e05895d400003225f5000905895d400001c44d50000071dbd400003c25d5000025097d4000016237d00000008ff400005044dd00000f19374000000b9fd,0x191b74003c186b59000f061e9c4003c86367100000211b74000032bcf500005088fd4000176237d00005d08fd400008223f500000b88df4000022237d]
def p10u2d6 := pageBank extraWords 6 15 31 #[0x711b54046146c8000bddd0038d9aa0350975464600e8908c01d100a889aa00f1175600322d2801c4dd500a09bb23009374480126e8f85402d1]
def p10u2d7 := pageBank extraWords 5 4 24 #[0x4a6cd48c2ad18a44d4544dd1]
def p10u2d8 := pageBank extraWords 4 1 24 #[0x8c45d0]
namespace Cp9u3d6
def R := chunk book p9u3d6 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe noNext ok
theorem c0 : R 0 4 0x0 = true := by decide +kernel
theorem c4 : R 4 2 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c4))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk book p9u3d5 p9u3d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem c0 : R 0 4 0x20101400402052010020103d0080a = true := by decide +kernel
theorem c4 : R 4 4 0x8da0500605002030790080a00601029008030081e = true := by decide +kernel
theorem c8 : R 8 4 0x8040202900c020101e80c0550500c6d00828 = true := by decide +kernel
theorem c12 : R 12 4 0x102804052000150080a = true := by decide +kernel
theorem c16 : R 16 4 0xe1d85a7d85a2007801c040520200e0280c144310742d2e42d0b83c = true := by decide +kernel
theorem c20 : R 20 4 0x85a1283a17000040790080a01201029008090081e = true := by decide +kernel
theorem c24 : R 24 4 0x85805876208b8010790000a016000290000b0001e = true := by decide +kernel
theorem c28 : R 28 2 0x80c05000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (cs c28))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 4 0x80200802038101940300c0f00c0100c0100c0300c030040312c0300407018b489600806048260481204812008060482604812008120186a008120186a0380c7d40303c1300c0300c090041500c0100c090240902407018b4 = true := by decide +kernel
theorem c4 : R 4 4 0x2018060780600806008060180601802018f201802058145a479004030241302409024090040302413024090040900c350040900c3502c0a3ea0181e09806018060080604802098060481204812058145a4010240700c0b0048102c010140101c0100407018a0 = true := by decide +kernel
theorem c8 : R 8 4 0x8020380e0390ec88140080c2d40f01c0900c070047e00050802018120481204802018120481605802008020014100c020040300c090240100c0100c09024090240902407018be = true := by decide +kernel
theorem c12 : R 12 4 0x8060181204812048020181204802018020180e0314103c0101401014010140100401004050140112c0100407018be896028020484e04812048120480a048020980a048020980a0481e118120480e032090040f09c0102405044010140101401024090240902407018be = true := by decide +kernel
theorem c16 : R 16 4 0x8020380200804194070040101401014030000500405004030000302c0b004010040034a01806018060780600806008060180601802018023b8060080e031a55040100c090240902409024090240100c0b02c0100401000be = true := by decide +kernel
theorem c20 : R 20 4 0x802038020080419407004010140500c0002c010040300403000090040100401000c880e008120380e0080a038020200e008020080a01816058020019001c07000050040300c010005a = true := by decide +kernel
theorem c24 : R 24 4 0x240804058040780002816058143201102c000380902c01004070040600c0620a038020480e0380e0280e008080680200802008060080600802001a4034070000b0040300c010005a = true := by decide +kernel
theorem c28 : R 28 4 0x802018120a8120481204812048020181204816058020081209802001b901c06034030000702c810285a0260380e008001940702c0102c01004030040b204040440100407018a0 = true := by decide +kernel
theorem c32 : R 32 4 0x23b01a25a062598e2008d01c0100405004030047700c0700405004030040902c0b00401004003723b00e468fe258f21708d12c0101c1f00c09024090240902409024010242700c090240b02c0102413004010241300122 = true := by decide +kernel
theorem c36 : R 36 4 0x23c80a0081213812048120481202812008260281200826028120784604816038108240103c270040500409014270040500409024090240b01c082f80a806018020006501c0204cb32ecbf3351b0b85a = true := by decide +kernel
theorem c40 : R 40 4 0x80601806018041955d174796fc5d31c4011a008060482a04812048120481200806048120480200802008120a1a503c010140101401014010040100405004011e40102c07000be = true := by decide +kernel
theorem c44 : R 44 4 0x8060103201806048120080600806048120481204812058145f4070ec3b0ec7f395030e85080e0e83a0e9963f8d60e0a102c0b33817350153951b0b85a = true := by decide +kernel
theorem c48 : R 48 4 0x20e83a6583a3f9561708d00c330747b21c1c000181420780e0480603802550302840100c09024090240100c090240300c0100401000a0 = true := by decide +kernel
theorem c52 : R 52 4 0x2018ae1d9580d8765eb202840f02c090040b0147e0685080a0081204812048120280a0480a028160380a041410040006c090240500405004050040902409024090240902407018d2 = true := by decide +kernel
theorem c56 : R 56 4 0x20081e13802028020480a13802028020481201806048105a40701c6b334d7484e53342e16a008160380e030650ec3b1fc3b6fd0310046 = true := by decide +kernel
theorem c60 : R 60 4 0x2058021803a91a400a97e170b53143132c8d235250b84681e0080a0080a0080a008020080202802928060180200169494050040909c0902409024050240104c050240104c050240104c0300c09020fa = true := by decide +kernel
theorem c64 : R 64 4 0x806018120481204802018120480201802018160514102d6f7c5bb6e4d51dca4142568ae3bb1a6ab6e2b08d1ec33315291dc390c846 = true := by decide +kernel
theorem c68 : R 68 4 0x866b7b7a0ea82e08382340300c0300c0f00c0100c0100c0300c03004030001f00c0102c0a34a0380e0483c0f80e038120f812048120480e0480e0b80e0480e0b81204806018120421d7040100c090240902409024090240100c0300c0100401000be = true := by decide +kernel
theorem c72 : R 72 4 0x22badea08765eb221d08d504050040902409024090240902409024050140b02c0501405010d280200812048120480a0080a0080a048120480e031410bc2d3141d0cc7607846 = true := by decide +kernel
theorem c76 : R 76 4 0x2000420080e548620e83a5c85a170dd01c010e4bb48cd7354bb0b85a882168ee1d8aeae8ec234010040f0040500405004050040100405004051dc0100407018c8 = true := by decide +kernel
theorem c80 : R 80 4 0x80e0380e0380c1280e0380e0f80e0380e0f80e0380e1f8160281e1380e0380e0320901c0710c0701c0701c0701c0f10c0701c0701c0701c07018be04a0280e078141181e0781e038060181e0780e0781607168084010c41d0b4b90b42f0b05a = true := by decide +kernel
theorem c84 : R 84 4 0x2038020080a0080a01800158020280201800148060180200802001a50282701c0b02c0b014060840700c3100c1d00c2d00d0b0b4b902c2e3701380012876169f616882160b500027004072a0230ec3b3ec2d1006e = true := by decide +kernel
theorem c88 : R 88 4 0x80417806168721283a0e004140c901c010240701c0101407004040b401004010140300c03004003201680e000560080601802000b5004070040100832 = true := by decide +kernel
theorem c92 : R 92 4 0x80a0380a02800194070140f0140f004040cc040c405014050140b02c0501405010c8806188620e8600305a170a00bc030b4250742e0102b0c85a = true := by decide +kernel
theorem c96 : R 96 4 0x1b806160661d8822e0162b0b50083700c2d0e0310ec3b170081920480e0380e0380a0780e0281c1a80a028020280a028160580a021a40d407010330040103c050105a = true := by decide +kernel
theorem c100 : R 100 4 0x203a7a1c8623599c0985c2850500c6d00ce10e4a1294a5110101ba0380e038da0306e0380e0005e0585a0584a0583a0585e05888078c06e4030b0350ec411700d10050 = true := by decide +kernel
theorem c104 : R 104 4 0x80e0080202802018001c806038020280201802048060180200802001b80e02d494ab1e4790b8468f20080e0f8060481204812048120481200812138060481201806008120980200812098009140100c090540902409024090240100c090240300c010040100409050dc = true := by decide +kernel
theorem c108 : R 108 4 0x896028161a8020481204812048120481204812028121380a0480a0484e02816038120284e07259014010241102409024090240902409024050140909c0b02c0501405010e68626283a198ec1c85c234070cc312341d12c790b850 = true := by decide +kernel
theorem c112 : R 112 4 0x2168ee1d8aeae8ee2008d01c571044b0ec5d12c401420380a0281e0780a0080a3b8020380a0480a0280a028160580a0280a021cd1d8351fc4b1e44b10046 = true := by decide +kernel
theorem c116 : R 116 2 0x80e9e9740e9980b966170a10040102c0a0e832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (appendSafe (cs c28) (cs c32)) (appendSafe (cs c36) (cs c40))) (appendSafe (appendSafe (cs c44) (cs c48)) (appendSafe (cs c52) (cs c56))))) (appendSafe (appendSafe (appendSafe (cs c60) (appendSafe (cs c64) (cs c68))) (appendSafe (appendSafe (cs c72) (cs c76)) (appendSafe (cs c80) (cs c84)))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c92)) (appendSafe (cs c96) (cs c100))) (appendSafe (appendSafe (cs c104) (cs c108)) (appendSafe (cs c112) (cs c116))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 4 0x802008120080a0080e0283e038020b81602842038020b802008020280e0283e0181601802128960380e0580e03806008520580a108060380e0580e008000280e0080e0082d1344b014010341101c6d02c6d0340d034070342b01c0b01c0d0ac050040d044070340d0a40b034370340701c0b01c0503401054070141f034010540b01421034010540d0300301c0d01c0d0aa58802048220080e14816128020081a028360081a02836038020b81a02822038020b81a0680e038160380e0681a148160686e0680e038160381a060020381a0381a154110500505413044130441304413054120080106c130443d044150441517c111c41504415044150445b1694a = true := by decide +kernel
theorem c4 : R 4 4 0x80e0182e0181e018160180e0180e008da00806009720001200bde00bda59966009e6008489140100009004010440506401014010141f04c0100413044010048001c0500405004050840105c05004050040508c0101421004150445f0140101401014210043f01405044050440507c0507c1e98a0380e0380e0380e038da0381603802038163b81630816d98165981630816798961721d00c0701c03008072e4b32ecbf334f309082 = true := by decide +kernel
theorem c8 : R 8 4 0x80200812008160284205802288060288e058022880a00802008020580a108060180600a72008f20581601816058060098e0180a2380605816018160080628802018020001d13479014010341102cdf00cdf0340d02c0d0dc0b00c0b03437034050040d0440b0340d31c030343d0340b02c0302c0b014210340105403014470340105405034010540d00c37034030340c0325880204822008168d8069c8020081a02836058022881a02822058022881a028220081a0681605806058160681a638060687a06816058060581a0186e0680606818054110500f05413044130441304413054120300b06c130443d044150441517c111c4150441504415044992614a = true := by decide +kernel
theorem c12 : R 12 4 0x20480e058160181606802038164380a3f02e148060380e0380c0a8160580e058148240b37c0337c050040d0340b02c0302c0b0340d0a4030343d034050040b02c0302c0d0340d0301302c0d02c0d0dc050140500c210140b0ac0500c21014030d9f48020002e038520590e008020681a028020380a1580e0082e0580a1b80e0082e0681a0680e06856038160381a1580e0681a148160686e0680e038160381a060220381a0381a15461020150240f0243f03c430240f0240f0241103c130240f0347f034cd0340f0240d03013030110243f0243f02409124091240902411024150243f0243f0243f0243f0244f13c0904409044090440904276 = true := by decide +kernel
theorem c16 : R 16 4 0x8120281e028160786a0580a10806078260580a1081e0280a0280a078160786a008060080a1291a058160181605816018160280a5f81602816028420280a0583e028080e8051348d03c050342302c8100c810340d0340b0343702c0302c0d0dc0b02c0302c0f034050440b03c35034050440303c13034050440f034050440d034bf02c0d02c0d0dc0d0340b0ac0d0301b00a5880a04846028169d8061281a078320281a078320580a1081a078460580a1081e0281a068160580605816058060581a0697e0581a0581a1b81a068161581a06032014110401d08c2708c2708c2708c2606819064270642708c1b08c1108c1108c4908c7108c2308c7108d134494a = true := by decide +kernel
theorem c20 : R 20 4 0x80200802008120080a0080e0283e038020b81602842038020b802008020280e018026181602842018ee0380e0580e03806009860580a108060380e0580e008001180e0080e0082d1d54102c2900c25014010340d0340b0343702c0302c0d0dc0d0340b0340d0a4030343d034050040b02c0302c0d0302102c0d02c0d0dc050140500c210140b0ac0500c21014030da308020080e828168281a0681a0680e038160380a0080e0681a618160686e0680a0080e02856038020b8160286e038020b80e038160381a0603e0381a0381a153e90041f005110040101401014010140101411000230041f0041f03477034bb014190041f014430041b014010140106c050640101411004150140101401030210301f014210840506c05044050440506a76 = true := by decide +kernel
theorem c24 : R 24 4 0x80a038141d8061680a02816028160280017804138140380e18814694070140503c0b004040e40303c13004010103702c0b00c0b02c010102d00c0f04c010140102c0b00c0b01035014040940b0140b0142101405014030840502c1f014030840500c208ea008360006600836008220283200822028320083e0283200822008001805e02802028020205a0082604802028220080a13826028220082a0280202802028220082a0280a0880a0880a0880a0880a084ed0041b0002b0041f00411014190041101419004110141900411004000a0270140101401010250041301401014010440508c01014110041501401014010141100415014210840504405044050440504276 = true := by decide +kernel
theorem c28 : R 28 4 0x8060782601806018120082a0180201812048120480e0304e5c8181f81a5d81a5f81a6681a6381a1728101c050340701c0702c0710c0b0142100c0f04c0b01c550140e0f40b02c0302c050140b004040cc0303c130040b02c0302c01014040ac0b0140b01421014050100902c05014030823a8022a802108022a802088121b8022a80a08886348022a80a08826028220c802009001d80a0080a008081c8020280202802028460080a0080a0080a0080a0082a0280a0880a0880a0280a0f83d3103d01c0502c8100c8102c0a0dc040c4030040b00403004050102902c8101c8102904 = true := by decide +kernel
theorem c32 : R 32 4 0x8e008060482604812048120481e018120981202816008120186a008120186a040621681a3b81a8e81a8181a1481a6381a2032100c0f04c0300c0302401054030040302409024090040b0202f0b40d30c0d2ec0d4740d3340d31c0d1014a8060181e0180201802018060180600804218060080e038002280015802888025f02a3f802638021728010c0100c0904c09024090240100c0904c0902401024030d401024030d407018292e40d1dc0d2fc0d1fc0c1040d31c0d0b986 = true := by decide +kernel
theorem c36 : R 36 4 0x2480e04806018c01d9865da7666a361710500c0701c0300c250b4872ec253353918082816618064380a0081a0d81a06816058060581a068160681a618060687a0680a00816058060581a0681a0607e0581a0581a1b80a0281a0880a018420281a0880a018420281a0d46100c0303c03004030040300c0300c030040211c0300c0b00c0130c000cc0130c014742940c0131c011014a = true := by decide +kernel
theorem c40 : R 40 4 0x80e0280a078160786a008060080a16802028ee05816018160080e05802029860181e098020280205816018160281a028082281602816028420280a028061080a0583e028061080a018412740700c1700c0f00c0300c0700c070040302c6d00c030042d004250055b0042521c8700539004604da0380e038d8238142180e3b07a468fe258f04644b02cdf00cdf0140710c010340d0340b0343702c0302c0d0dc0d0340b0340d0a4030343d03405034230040b02c0302c0d0340d0304102c0d02c0d0dc050341101405034110140b07c05034110140308280 = true := by decide +kernel
theorem c44 : R 44 4 0x8060a806238021380623802138062380213806238062388e018062380213802008062380201806928060080600806008060080600806008060088e0280a01842008010940111c0111c0f0540111c0509c273740109c0508c0111c01044010140109c0509c270140109c050054212c0500405004050040500405004050040509c050140509c050121c80601a4a01806018260188e1e9ba00a8600806008060187a1e8020d806008061e802018020180201802018021381a0c8226e802138061b88e4c802138061b88e4c8021e81a068061b802004b100c47054dd00c4700c0300c030004b00403004030341900c470043d09cdd00c470042700c4700c3d0f40100c0100c0100c0100c0100c0100c010f40d034030dc0100212 = true := by decide +kernel
theorem c48 : R 48 4 0x2018060780600806008060180601806008042a806018022e8022e8022e8002897a72802638022026c1540100c0904c09024090240903c030241302401024030d401024030d409174fb0355d0304f035690345d034c7034405f20181e09806018060080604802098060481204812048ba7d8182981a6a8182681a7281a6381a2026d0405108c2708c2708c2708c261384d0642708c1b08c1b08c1108c1108c4908c7108c233251308c231c14a = true := by decide +kernel
theorem c52 : R 52 4 0x20380c2d80e0380e0380e0381204812048120483a0e81a0e81a0e81a4381a3f81a3581a0e24502c0302c0b02c0b00c0b028550040702c033bc03114034940342403114793cc0b0b90e0b205816018066799c2b9a8259ca8d85c4140300c0300c0300c0015c0100c0111c031443d3c40300c030f43d00c0100c0100c030dc3d00c030040c14c0100c0111c031440100c0100c030dc3d0043d0340111c0d0440111c0111c3d3c258 = true := by decide +kernel
theorem c56 : R 56 4 0x20580e0481204812038120580e0580e1d87606aae068fe06ad206a060688206874824070185d01c0701c0701c07024090240902409024090ec3b0343b0343b0347f034e5035030343a4da0380e0380e0380e0480e0380e0380e050b60380e0583a0583a0583a05996038fe038d60e85c9640b01c09024090240b01c0b01c0b01c1d0740d35c0d21c0d1fc0d2ac0d0bc0d07104 = true := by decide +kernel
theorem c60 : R 60 4 0x2040c60481e0487e078860481e0481e04822078260481e06956068d60681e0481a060c2060be0487e0487e048122481224812048220482a0487e0487e0487e0487e0482a0a812088120881208812084ed01c0b1540b00c0b00c0702c0b00c021705b00c1d00c1d00c1d00ccb00d091fcb302c1c4620580e05812038fe0e83a0e90e728fe0e10501c0701c0701c070240701c0701c0701c0a1740701c0b0ec0b0ec0b0ec0b1fc073940740c3b10136 = true := by decide +kernel
theorem c64 : R 64 4 0xce0380e0488604812048120380e048860481203812038860381203886048120e83a0683a069960683a068fe069560685cc340703c4301c0701c0701c0901c3f01c0902409024090241d0740d0740d35c0d4840d3340d1ac0d0b940802018120481204802018120480200802008621681a1981a1281a0e818098183081a1923100c021940300c090240100c0100c0902409024090241d0740d1ec0d0cc0d21c0d0740c0440c17936 = true := by decide +kernel
theorem c68 : R 68 4 0x802018120481204806048120480200802008821681a2b8183581a1d81a2e81a1481a2b23100c021bc0300c090240100c0100c090240902409024090243b0ec0d2b40d15c0c1a40d0ec0d2f40d0a14a810368122781e1a81207812078121181e138120781a3f81ac581a0781a07818358183481206812278122781227812278120a81224812248120484604846048122481211812118122787e04846048913b40f01c0900c07000661941d0741d218141888c = true := by decide +kernel
theorem c72 : R 72 4 0x80e0380e048043983a3d8664383a498504140f01c0900c07000701bc3b0ec3a1b4bd0a08c0e20380e0488604812048120481e03812218120381203886038120388604812048761d81a1d81a3f81a1d81ab481a8181a2032101c0f10c0701c07024070fc0701c070240902409024090243b0ec0d0ec0d55c0d62c0d3940d3340d1014a = true := by decide +kernel
theorem c76 : R 76 4 0x81a058160489e0680e0080a068320081e04ad666a843980605816058120280201812058160581601806288160489e0480a02812058122780a028160380602842018122743902c0300c0702c0b00c030287102c0101c0a19c03074030740332c03074034247f2cc0b0b9220ea038120380e668d6359ae909ca6685c4140701c1701c0701c0b01c0701c0702c070186e1940b0cc0b0740b1ec0b21c0b0740b248172c92c = true := by decide +kernel
theorem c80 : R 80 4 0x81e0080a0080a0080a0080200802028083e8020080a1880a1880ab690e6580a5f8083d802172581f4050040909c0902409024050240104c050240104c050240104c09024310c40d3140d32c0d0940d2fc0c1e40d0b9728020784e0080a00812028220080a0081204812048621881a4381a9181a9081a5f8183b81a172590407b08c2708c2708c2708c261e0770642708c1b08c2708c1108c1108c1108cdd3742308c7108c710894a = true := by decide +kernel
theorem c84 : R 84 4 0x40816038120481603812048120580e04816038669e81a6281a9481a3b81a1c81a3d81a1924501c0101c07024090140701407024090cd3d034c50343303433034770343903432412058160181605816058060580a030fa03806628061880665806468069291ad98161721c1fc0b02401004310c48748d2012d3b0b882 = true := by decide +kernel
theorem c88 : R 88 4 0x81605806058144281601104408063d806198066280694806778ee7a816191e020c0b01c090240902c07024090240902c070240b01c576d40d1dc0d6340d3540d6dc0d2b40d1593680e00812038120280e0280e04812048aeda81a3b81a2b81a2b81a6a81a6181a2b20901c0701c01014070140700405004010040500400204050cc050cc056b4334a4052ec050e4010c936 = true := by decide +kernel
theorem c92 : R 92 4 0x8020f802ad8020080a0080a0080a0080a08800468020f8020f8184581a1c80a0c8020f80a218020d80a0080a00836028320080a088020a80a0080a00818448184380a2388e028360282202822028353b40102c210040b0040100c010140100c0021401014a9014a9015bb0cdb9014d5014bb004a048a0080e038020280e0280e0080a008020280041802028ae028ae029762bb1a029aa02976008ac9640900c0b0188501c770e4c54a4d51dc7b0c88c = true := by decide +kernel
theorem c96 : R 96 4 0x80e038120f1220380e0483e0481204812038120382e038120382e048120481219a7e0698a0683a06866068ee061160685cc340703c1f0040701c0501c090141101c090240902409024392a40d0e40d48c0d35c0d2ec0d0e40d0b94011e00806048120481204812048120080600802008023d85a068660684a0683a0604206112068389b40300c09024090240100c090240100c0100c330b40d0cc0d0940d0bc0d0740c07c0c21918 = true := by decide +kernel
theorem c100 : R 100 4 0x12e0080604812048120481204812048020181200802008025685a068ae0612a068760697a0685206874a540300c09024090240900c090040300403024570b40d15c0c24c0d1040d0ec0d1740d3091880e0380e0080a0380a03802058020280a00802008004780a1980a5480ab683a0e80a8880aad8021728100c0300c0303c03004030040300c0300c0100c022440300c010bc010b4010cc010941d0740008c002314a = true := by decide +kernel
theorem c104 : R 104 4 0x80e0783e0080203812028220380a038120481204812048121c9520687206b1e06aae069aa0697606880a540510c054440f0140f0140f0140f0140f08c042640d1dc0d63c0f1240510c0f1240510c0f0fc050640f0140f0140f0340c2540c24c0f0640f03c0f0640f0640f08c0f0d43503c1903c2303c2303c189da05816058060581605816018160512c4780619806b7806de8060e80649a824b8160e21d02c0902c0700c310c4390941d24c2907082 = true := by decide +kernel
theorem c108 : R 108 4 0x13a03812038025d8721ca466b9aa5d85c4140101c070040501c0501c0102c0100405014010040025c0101457014a9015110ec3b0145d014c30044052a018060180607806008060080601806018020113601806008820085a008ae001321d876008ba00984a040701c090789b01c070241f024090240901c0901c1701c0901c170240902409024574fc0d1dc0d0ec0d15c0d5740d1dc0d10190 = true := by decide +kernel
theorem c112 : R 112 4 0x508020380a028020580e028144f80a0280e0280a0381e5481e1883a0e81e5c81e1680a1780a1626d014050140701c1d2a4311acfb2e4250b0828060382e0180e0180e018060180600806058da01806009c20094200872009425294a0088a009849b40701c0701c0702c0701c0701c6d0189b01c002440b0bc0b0b40b3140b0740b0cc0b3bc771d92c = true := by decide +kernel
theorem c116 : R 116 4 0x1560080e028020280e028145480a0280e0280a0381e5481c518761d81e7d81e1680a2080a16258298a50fc430fc430fc4228c230ac430ac2b0ac2b124190fd1f0fc3f0fd1f1243f0fc9525449124491214a80e0380e031420380e0383e0380e0380e0382e0380e0382e058020288e03a7e038620383a0385a039720385a1885cb940701c0701c0701c1f01c070141f01c0701c0701c07074072a4070c407074072e4070b4310b92c = true := by decide +kernel
theorem c120 : R 120 4 0x2011560580605804568060781603816018405080605806008620083a0085a00a16169720185e01858a040b02c2101c0b028ad01c07018a901c0b02c2101c0501c0b00c5502c0b0089f01c032a4030c403074030740342c2d2e40b0b99080e0380e0380c5580e0380e0f80e0380e0382e0380e0382e058020288e0380e9f80c5380e1d80e1680e7d80e16882202f901c0701c0707c0701c0701c0507c0701c0701c0701c070ec072a406294070ec073ec070b44110136 = true := by decide +kernel
theorem c124 : R 124 4 0x2038020080a00802018005c80200802018005b802008020080a1680a1980a1283a0e8081280857802192950041b000b50041f00411014190041101419004110141900411004002c8b10140101401010af0041301401014010440508c010141100415014010140101411004150144711c05044050440504405042768020480e00816009020580200802038020080a1680aad80a1290e4380a22808048021223100401004070242d21c390946b1100709082 = true := by decide +kernel
theorem c128 : R 128 4 0x2028320218607892028460789202886078920284607892028446017e0780a0780a0780a0717a0284e0780a0780a078120784602822078460781e0784607846078460786a1a81e1181e1181e1181e114ed01c010240701c0101c01004042ec0100401004030040101431014a9014310741d0102b010b50042e5005d80e001720080601802008661883a180505912d004070040100c1d0e431070262c06e = true := by decide +kernel
theorem c132 : R 132 4 0x2038020480e0380e0380200808648020080200806008020080a1680a54808618761d80a2e808198022029432407000c70040300c01004563043b1045c0c09680203802008061d8705f8762e05c37407004010140100c0031c0100403000c50040100401004050b40515c042f43b0ec05174040b40115940 = true := by decide +kernel
theorem c136 : R 136 4 0x19e0380e008021883a1c8623599c1d85c4140702c0102c010040b20400334010040100405384052a405284a529405114040e401281188160580e05902038160518e03814658160280e0582c5c8160580616806128060e806178062206e30816192a901c0701c0701c07018cd01c0705c0701c0632c07018c501c0705c07004062dc0b0b40b0e40b0940b0740b0740b1103518186 = true := by decide +kernel
theorem c140 : R 140 4 0x2018060780600806008060180601802011aa0180205816001ae0016a00ab6000f4318d60098e0085ca00d5004030241302409024090040302413024090040900c350040900c3502c0a2cc2d0308b03079034ab030d3034c70342e61a0181e09806018060080604802098060481204812058145885a061a206872060ee068d60698e0685ca040701c0702c03028c901c0b0140702c162ec0b204030c4030c403074030c4031103d1840b0b92c = true := by decide +kernel
theorem c144 : R 144 4 0x80e008020280a018006d80603802008020180204802008020080a1880a1980a1883a0e808228086b802172a8368ba1f06636042350461b20080e0f80604812048120481204812008121380604812008120980200812098021885a068660684a0683a06082061a60685ccd40100c090540902409024090240100c0902401004010040904c1d0740d0e40d21c0d0740c0fc0c3440d0b954 = true := by decide +kernel
theorem c148 : R 148 4 0x2008060482a0481204812048120080604812048020081209802008761d81a1c8186e81a1d8182981a6181a202bd03c01014010140101401004010040501400384010040701c0438c0430c054406d1fc0414405474011014a1c2028020484e04812048120480a048020980a048020980a0481e118120480e031805381a3b81a3f8186f8182781a8e81a203210040f09c0102405044010140101401024090240902407018be2940c3740d63c0d62c0c1340d4740d1014a = true := by decide +kernel
theorem c152 : R 152 4 0x20481601806011d20e872438d42b9861710501c01004010140500c0039c0301c0100403004090040100401004050b40515c0438c3b0ec051740530c011015e1cc641c0381c82a08c230e50040707c030240902409024090240903c0908c030240902401024130040102413004410b40d15c0c37c0d0ec0d1740d0a40d101a4 = true := by decide +kernel
theorem c156 : R 156 4 0x20580e058160180e058147380e0580a038146d8160580618806628060e80619806778ee3b8161726d02c0b00c0b00c0b02c0302c03150e500c0b008d900c0700c3300c3100c8d00c1d00c4512c6102c2e50203804671d44e0fc3a0b0240b5004010040701c303a4bb0c4cd33c610b882 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (cs c24)) (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))))) (appendSafe (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (appendSafe (cs c52) (cs c56)))) (appendSafe (appendSafe (cs c60) (cs c64)) (appendSafe (cs c68) (appendSafe (cs c72) (cs c76)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c80) (cs c84)) (appendSafe (cs c88) (appendSafe (cs c92) (cs c96)))) (appendSafe (appendSafe (cs c100) (cs c104)) (appendSafe (cs c108) (appendSafe (cs c112) (cs c116))))) (appendSafe (appendSafe (appendSafe (cs c120) (cs c124)) (appendSafe (cs c128) (appendSafe (cs c132) (cs c136)))) (appendSafe (appendSafe (cs c140) (cs c144)) (appendSafe (cs c148) (appendSafe (cs c152) (cs c156)))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 4 0x20182e0182e018260b8b6018260087e0182e008220182e018040780601826008220180201802098420180636012008060080600806008060084e018020180201802008260801a089727a8ee0897e598fe089e608849544070180b01c0701c0701c1f01c170ac5b01c0702c6d01c0701c2b0ac070ac0702c070ac0701c0707c0705c2b16c0701c0b0dc0d01c0702c0701c1f01c2b05c9502c210341b05499034070ac612e4591dc592fc592cc59184593c8050bae480e0b87e2d80e0b80e0380e0380e0380e038140480e0b80e0b80e1583e3780e0b81a0880e0b80e0380e158560380e0580e0380e0380e0586e0680e038160381a03856309722c9662c9762c97e2c9662c9e40185d4f41a01c1b0441904419044191a4110a41918c110941b0400400c65044652dc112441920c732441906c1906c191a41b1f4530a41918c8b49c1b1f41906c1923c1b23c192241b23c1914c52004191a41914c191a4533aaa8 = true := by decide +kernel
theorem c4 : R 4 4 0x20c04e2484624846249b611a76248be1184a24844120466084660946119062494e329062484624832249120c912248fa0c91224832249164597e249b624916249b645a4e2489224916249166dace2491645042248bd5440c07c0d0240d0ac090fc0d0240d0dc090a40d0f40921c0d064090440d0244d1fc4d3344d0244d164091640d1d44d1644c0744c06c0d0ac0d0ac0d0340d0dc0d214850a40d0f4851f40d2140d0640d06c0d0ac0d0ac0d0dc2b2240d0dc2b2240d0f42b1f40d0dc2b2240d214840640d0dc0d2140d0dc852240d0640d0640d0643d2240d0643723c0d0643d2240d0643d224888340b8360883208832318228d8325a8229c8320883608028098ca41822b2832a88e6b2832398320d832318363e8a6638325a916c28363e8320d83244836448323e836448320d8322996aa7832298325a832298a40855101c1701c1701c3f01c1701c1f01c1702c2101c1701c1705c0701c0701c1701c1f01c0b0080f01c070180b01c0701c0b01c0701c0701c0b0840301c0702c070040705c213d421184213d4212fcb32cc213c8070ba9e = true := by decide +kernel
theorem c8 : R 8 4 0x8282482a0982209822098220987a0908c22836098221e8920a8222f82a089ba648220a8220a822088bc1985a618ee29a3a14a062998e29880e141410c1504c1104c1104c1104c15048400fc1b04c110f411054110545f0447105411054110541116c5a0c4b80a47714cbe0647f14cc714c2e70a028ca0207a0288602832079820283207982028860786a60946028220c076078266094e028220c85a028081c06e0780a0786a0284207826028420706a028220780a0780a0786a028360c06607826248be0283607832028360780a0786e0286e0787a0286e0783202836078320c0620786a078320786a0c8c60783207832078320c01a078321a8d2078320c86207832098c64440510c05444050140f0140f0140f0d40530c0f04c050940f064040bc0510c0510c4d1dc4d2ec0f3040510c0f0d4c128c050844320c0f04c3f29c050846520c0f0140f0140f0d4051cc6530c0f04cc129c051cc0f0640506c0f0140f164051640f1d4051644c0b44c0ac0f194640a40f0d40f1940f0d46520c0f1940f0640f1941320c0f064352dc0f0641320c0f1941320c88 = true := by decide +kernel
theorem c12 : R 12 4 0x8060b8060b8060b8060981e1f8060b802098222f8060b802098420182a01806018020182600822018020980609806018d827802018020180201802018021380600806008060080209822308201d9863b8229d8523f8228d822175a100c1700c1700c1305c5b00c130043f00c170041100c1700413084030085500c0304c0104403004030041300c1300c031b04d004030040300403004030040304c0100c0100c0104c01044250442d094770442521c7f0453904460b402980a0081a0880e368163681a0681a0381a1580e0580e0685602802068220381a0608e0581a1b81a0380e0580e0281a0082a0380a0f81a0082a0580a1081a0082a068182080e0680e068541c85a268ee2604a268fe260a22602968401024110040613c0a134010040d0141b0040d0141b01c0105c0d0141101c0105c0d0340701c0b01c070340c1140b034370340701c0b01c0d0303f01c0d01c0d0a8370b44c12c4d2ec4c08c4d3344c04a80 = true := by decide +kernel
theorem c16 : R 16 4 0x8162889e4c816288160581605816058043580605816288162881a0d816288061b88e4c81628816058161b86e01816018160581601818318060580605806058061b81a22a163a0d23ab123a0b23ab54099e62c85d4f41419c1504c1104c1104c1104c3d0486418c1b04c110f4490541117c1504415044150445f0445d3ec5d35452184bd3945331c53101a49682f8be6e8e02e8e26e8e26e0b42cb0ea88e2a88e26e8a63e8e25a8e25a8e2c2916458be938e23828100401024010140101c0507c070041702c050840700417004010040501c0507c0302c030005414c0701c0b01c0700c001240b0142100c0701c0b01c010004301c0101c0105c0415c040f405444040981f1fc0405a9e = true := by decide +kernel
theorem c20 : R 20 4 0x21f0e61f8861f8861f886278861f8861588615884380de1f87e8f87e1fa3e2787e2787e2787e0e83a0e9ae44996478fe478d60e85cd240b1440b1440b13c0b1440311c0b1440311c0b1440b1445102c0b02c0b1440311c0300c0b1440b02c0a1b40b00c0b00c0b02c0b00c0219c0302c0302c0302c031440111c4511c4511c451185f24d0805cf30842ea7a018a2018a2018a2018260789e018a20082623932018260182a018060180201826008262380201826018066f0d60080600806008060080609802018020180201802098020899e0899e229aa080ba499ca08a360885d5440b0286d02c0b02c0b02c2102c510dc9900cdf00c0b02c0b02c370dc030f40b00c0b0dc0b02c0b0840b14437264030306500c0b00c0b00c0b00c470341b0549900c4702c2b1449500c370344542c753bc7416c7542475110153cc590bae4 = true := by decide +kernel
theorem c24 : R 24 4 0x2038aa038aa038aa03886038861fa3e038aa0782a038aa0387e0380e0380e1f80e038860b8162780e0380e0380e0380eb50f60380e0380e218160380e2180e0580e0580e278fe278d60e9ae279961f9ca1f8fe0e85d5440300c0300c0300c015ac0100c01144031540300c0300c0100c030dc3d00c030040c1dc0100c01144031540c1c403004030045100c55004030045100c3f0741d1ccd71cc871cd692acb31d42f1d41c9da058aa058aa058143e81605816058043d806058162a8162a8162a8162a8061f8162a816058161b8160187a058061b87a05816018183a806058183781601816018160e83a3a83a3a83a3a90e3aa123f9662c8394a43e1e43f10c3f10c3f10c4f10c2b10c2b10c2b108761d43f47c3f1243f0fd1f0fc4f0fc4f0fc3b0ec3b55c891fc8f3948f40c3b101a4 = true := by decide +kernel
theorem c28 : R 28 4 0x20382e0382e0380c4c80e0380e0380e038144b80e0b80e0b80e158560383e0382e0586e0382e0380e038560385603856038161b80e0380e0380e058184680e03816038184080e0e83a2c8f62c8662c90e2c83a2c9240d9655e4082540903c090fc0f10c0903c0903c090440f04c0d03c0c24c0c2440d03c0d03c0c23c0c23409124090fc091240902449024150243f0243f0243f0243f02449024090440904409044090443b0ec3b15c8422c852f4850a2bc81044812078121f81e2181207812078120881e0981207818438184281a0781a0781841818408121f8121f812048920481224812088120a8121f8121f8121f8121f8120881208812088120883a0e83a1990a439080c9083f57901c5501c5501c5501c5501c1701c5500c3d01c5501c551540701c071540701c1701c0b1440701c0701c0701c0700c0a1f40701c070187902c070187301c0b01c0b01c5107451074510745132c174247f2cc1d0ba9e = true := by decide +kernel
theorem c32 : R 32 4 0x816058160781e0589e038162a81e048920581e0189e018160b8120380e078860481e018020482201ab04d9bc4b80e0381e008060380e0380e0780200802008104f8120e83a198124381249812144d902c0a2740b02c0b1540b154372540b02c035640302c0b02c0b0dc0b00c3d02c030f40b0ac0b1540b154372540b02c030309300c0b02c5502c371549500c170341b0fc5b02c2b0dc0c21c0b00c0b00c0b0741d1d41d1d4cb1d41d1d5091fcb31642ec32058aa2792a058aa0581605816058160113601816058aa058aa0586e2a9b2058aa06856058aa0186e1e8160581605806058061b8161b8160580606122018160610a05806058060583a0e8ea0e8ea6b8ea908ead599a598b21758d02c0b02c0b02c0b02c0b00cdf00c2102c1702c0b02c3702c3702c0b00c0b02c0b02c0b00c0c23c030840b05c0b02c0302c0b0ac370308302c030840b07c030840b0ac310b4750cc7509475074751101d184590ca9e = true := by decide +kernel
theorem c36 : R 36 4 0x20581455816058161a8161086e648160580640806058161b86e0586e058061e816018160581601816018160586a0586e109320182606832089ba0182605856108b60614a058060581a05856188623a98a3a9963a84a3a0b41297e2c85d7240b0844f3240b0840b02c0b02c0b02c022a40302c0b0dc3518c0b0840d0640b0840304c0b0840b0dc3702c0b00c0b00c0b02c0b00c0b00c0b030a302c0302c0d02c2b0c4311d4871d5231d5211d05808cbf1642ea7a0814e1184e1184e1184e1184c521460c84e0c84e1184e1182211822118221184638846118e2188621298a439964597e451422985cd240b02c0b02c4f01c0b1540b02c0302c0b00c3701c0b05c0b02c0701c0b1540b00c0b00c2101c0b0289d02c0b01c0a264070189502c0701c0701c062240b01c0b01c0307403074030740321c032481f2ca80 = true := by decide +kernel
theorem c40 : R 40 4 0x816058162a8161081605816058066f806058162a8162a816058160580606166018160586a058aa0187a058aa05816018160186e1e81856816018160181619a7a3a98a3a8663a8663a9de3b9ea2c8653b41f07c4307c4307c4307c342c44307c4307c6910c1f1a43507c4307c43078ae2b41910c1910c392a4d33143335cd31dcd30e4330b9a481627816108161a81610806098161080609816108161084205816108161a816018260080605814558160581601816018160581601816018160214e058060580a0583e098620986209ada43996090bc1397e1085d4f401084010840f13c010840509c231c4010840508c0108401044010140109c0508c010142704c05004802a40500405004050040500405004050040509c05014050140509c230c4230c4253148732c22174234ec110baa8 = true := by decide +kernel
theorem c44 : R 44 4 0x2038aa0383e038aa038aa0383e218d2038aa02826038aa0380e0380e0f80e2180e0383e0b8160017a0380e0380e0380e0f8160380e0380e031726f80e0f80e0280e0280e1a8ee1a8722198a199ae219aa218ee1985d5440b1540b1540b1540b0840b0d40b1540304c0b1540b02c2102c3502c0b02c03000bd00c2104c0b02c0b02c03000bb00c0b02c0b00c0b008b702c042c40b00c0b00c0b04c3304c3304dad0cd2904d892ecf508432a7a0f83e2183e2183e2183e1a1761583e218d20f8320f8860f8860f16859886348860c8860c8861c952698ee2baae699aa698ee2b880d240300c0300c0300c002e401008b70045100c5500c0300c030040c2d40100c01144031540300c0100c030dc3d030af00c010f4030045100c550043d00c011440310c334f473314734a4733bc773d4751ec750ca94 = true := by decide +kernel
theorem c48 : R 48 4 0x20083e001ba0080202802028020280202822001b6008360083e061b2061ae028320083e028320083e06802028360080a0d8020a80a0080a00818678186680a0d80a028360282202836028222b85a321aa1d876328ba329855e40b028d302c0b02c0b02c0b008d100c2102c1702c0b02c3702c3702c3702c030f40b02c2b0dc0b02c0b02c03030cf00c2102c1702c0b00c0b030c302c030840b07c030840b0ac7b0b4750cc7509475074752482d25c59072bc80e0380e0380e0b80e0b80e0380e038168280e0380e1585603856038560380e0580e0383e0382e0380e0380e058186680e0f80e0b8161b80e0b80e03816038186080e1985a2c8662c84a2c85e2c83a2c888159e94f40107c0032c0100405004050040500405044003240107c0107c0c31c0c314050640107c050640107c05004050041b0140106c050440105405004050040c30c0c3040506c050440506c05044330b4650941d074640a4642fabc = true := by decide +kernel
theorem c52 : R 52 4 0x80205842038162a8160081605802028360580201842018160b80e0083e008020280201802018007180e039006f80a0380a038020080468a0a00802008020080a1880a1880a1283a0e80a2280a614d901c1705c0705c0705c070fc0705c0707c0705c0b0840705c0705c0705c0701c1701c1f01c0701c0b008e301c07018e101c0701c0b01c0701c0701c0b008db01c0702c07000c901c210bc210b4210cc210941d074211102f3d2c681605816058162a8162a86e4f8160580640806051c205816058aa058aa1b93e05816018186c8060581605806058061e816158162a8161b8aad78060b81a0c83e7e8161586e0618e058061b8160186e058669f8ea628ea0e8ea198ea778ee3b8b21761902c5513c9f02c2102c0b02c0b02c0b008df00c0b02c5502c5502c370d46302c550341902c5500c370f40b02c0b02c03030d700c0b02c0b00c0b00c3702c37030c502c0302c0302c392a4750e47548c7535c75624bb2ec590bac6 = true := by decide +kernel
theorem c56 : R 56 4 0x20f83c791e22183e2183c7782215856218d20f8320d8560f856158320d886348860c8860c83216952691da1d876699f66985a20880d241f078ea3a44307c43078e7044430ac4307c6910c1f1a43506c2b0ac2b0ac1906c19064190642d2a4d30c41d074d32e4d30b4310b9a480a02b607281e0281e0281e0282207826028aa0780a0780a0780a0c81e02836078a20283e0c8d20780a0780a078320281e2880a1b81e0c81e0781e07832078aa0786a2185a549821883a359827d9825c832128321655102c5502c5502c5502c2102c3502c5500c1302c5500c211440b02c0b02c2102c3502c0304c0100c2102c2102c0b02c0b00c003740302c0b02c0302c0234c0b010cb02c0302c0302c130cc132a4135b41d07413115113d4210bac6 = true := by decide +kernel
theorem c60 : R 60 4 0x802001f6008020880a0c802028020283e008220082608802009007c80a0080a0080a108020b80a0080a0080a00822028420082a088be0280202802028420087e028220280a0880a0f832168661c8321290e358322283006822125a101c0701c55154071540701c1701c023dc0b01c0701c5501c551549f01c0701c063cc0b02c0701c0701c0302c0715407154556bc0705c0710c1f3f40b1440b07c353f4063ac0700c076c40b05d3f05c3105c1d05c2d05d0b0b4b90c42eb92038aa038aa038aa2a93e038aa03886038aa018aa0993e038aa0380e038aa2a80e0380e038060580e0380e0380e031e2058160380e0380e01816031d203806031ca0582e0e82e5482e1882e0e82e8585a5c8621753d00c03008f700c0300c0100c030841700c0300c03004043bc0100c210045100c5500c03004030041300c01144023d40e39c03004030041300c5503c030d40104c0310c112a4110c41d0741142c2d2e4130bc130b29e = true := by decide +kernel
theorem c64 : R 64 4 0x20581610816038aa0581603816058160580e0122e05816058161081602816058061080e0582e058160580c8581603816032020580c7c80e0183a01872018620183a018881b8c11840b1540b0840b02c2102c3502c0b02c030011502c170840b02c0a44c0b02c0b00c0b02c0b02c0b00c00424030840b05c0b02c0302c030840a444043fc0b00c2102c1f00c2102c1f04c2d04c3304c250741d04c440d46108432b1a008360021e00836008220283200822028320083e028320082200800862160280202802022120082604802028220080a088020a80a0080a0080a088020a80a0880a028220282202822028222b8720c20e1d8760c8ba0c0655e40106c004140107c0104405064010440506401044050640104401001024040500405004043fc0104c0500405004110140104405044010540500405004050440105405044050440504405044330e4190c41d074180c4183f2bc = true := by decide +kernel
theorem c68 : R 68 4 0x8288f82a0982209822098220982a092388d836098221e8220a8220a8be088e20a8220a8220a8224c9307e8585f872291403f8d62998e2985ce140b1540b0840b0dc0b1540b1540b1540310c0b084030841302c0b0291902c0b02c0302c030840b0840b02c0b02c030010f00c0b02c0b00c0b00c0b05c044140b00c2102c043ec0b04c3104ca904c310741d04c440f4610842eb1a008aa00842008aa008220486e008aa02822218d2008aa028220c802009008b80a0080a008088a8020280202802028020880a0080a0080a0080a0082a028220280a0880a02822028220c862188720c8620e8d60c99e0c0760885d6840b02c0a4640702c0b02c0b01c5502c0b0840b01c032040b02c0b00c0b0091301c0b02c0b0810d02c0702c0702c0b02c5100c050044702c030840702c1e40c0b01c8101c030cc030c403074030c4031103918294 = true := by decide +kernel
theorem c72 : R 72 4 0x82096846138461384613846132549483213832138460d84608846088462484638846118463884689a24831d86a8ec458fe450c245a3a29880e140300c0f00c0100c0100c0300c03004004940300c0049c004140032c00298881cc0010c004792c24a00806048260481204812008060482604812008120186a0081201868811d60618e0614a0610e062460608206238b940303c1300c0300c0100c090041500c0902409021003a40c4840c3140c28c0c2140c0fc0c4692c = true := by decide +kernel
theorem c76 : R 76 4 0x816058160581605816058049b806108160b86e37816058161b86e0581605806058161586e05816058160181897806108160b81605806058161586e0624205806108160f86e2d8061081a0883a0e8ea1c8ea438ea0e8e834096598b2175c900c0303c03004030040300c0300c03004004cc0300c004d40043c00374004b0941e40019c0012136266008060482604812048120481e0181209812008120186a008120186a04218798186c81895818498189881832818232f900c0f04c0300c0302401054030040302409024090210a3c40c4bc0c35c0c4a40c2440c18c0c11136 = true := by decide +kernel
theorem c80 : R 80 4 0x8020d80200802028020880a0c8020283e098020082608802009009c80a0080a0080a108020b80a0080a0080a00822028420082a0280202802028420487e028220280a0880a0f8222d80a0f83e0c862188ee0c8604f8fe0c99e0c8c20885d7740701c0b01c0701c0702c064cc07001250293f02919028ab0289d0293d0286c1480a43a058149e8160581605816058066f8061082e4f8160b816058160586e1b8161b8160187a058061b87a058160581601818988061087a648160b81605806058061b87a06246058061087a4c8160f81a088562d8160f862168ea198ea128ea0e8ea220a2308b2176544ec07024030093845936378a82686a13882 = true := by decide +kernel
theorem c84 : R 84 1 0x40b1542102c0b02c0b02c2102c3502c0304c0102c170840b02c0a4fc0b02c0b00c0b02c171540b02c0b02c030013500c2102c1702c0b00c0b00c2102c2b0112702c030840b07c030840b07c130c4130cc130c41d07413110573d4210bae4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (appendSafe (cs c24) (cs c28))) (appendSafe (cs c32) (appendSafe (cs c36) (cs c40))))) (appendSafe (appendSafe (appendSafe (cs c44) (cs c48)) (appendSafe (cs c52) (appendSafe (cs c56) (cs c60)))) (appendSafe (appendSafe (cs c64) (appendSafe (cs c68) (cs c72))) (appendSafe (cs c76) (appendSafe (cs c80) (cs c84))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 4 0x9b01c9b24a9b24a8dc1b9e24a9b24aa664a92299068199b26c8de47062789b24705e6c9e26c8fa4483a0e83a6bbd265aa6848fe5983a173713c02d3c49918c992d02b2d4993c4980a027545652d56518cf12d47c094b53c47d224b53c4b553c531150b114ef7982324d0802cf34642e6e20d0420d8220c8220c8220c8d20803e0c8c60803a0d8200d032328223296e089220c906399220c8360c8360c8d20d8fa2902e0c8c645a4e0d8fa0c8360c91e0d91e0c9120d91e0c8a62902a0c8d20c8a60c8d2299d409858088ee7601c068fe760158646e0246f16c6916c6916c6201c6f1680400cb716c83244691bc691bc6349c7d1a46f2248f14c693ac612e4f51dd192fcb32cd193c8010b9b8 = true := by decide +kernel
theorem c4 : R 4 4 0x8424f840388421086a1086a108243782631840368424f8424f8b0358b03486a518424f826538424186a1086a10826390ce098c6108de1a8423a8b23a0ca2c0c6320c21a8264186a348264186a5b86616a6e1283a0ea6e220227a5a127c9f2549f2549f1685f2605d2549f2549f16cb616c9927c9527c914c85815cd21549529c9529ca30e4a9554c50ccd7554ef1dc770cc2e6e2310a66d9926d9922f0a22f9902709a51992539062f9926d8c63e9122f8c6450966d8be6d9166dace188621298a43996f50440797e8c85cdc4361243713c373644f2543713c3c11c3d18c4f16c3713c581145810c5913c7516474104580fc3736437364370dc3d2103d0f4630dc6f0dcd90dcd90f47d0dc892103b0dc3d18c371a43d2243723c1d0741d0cd3521d352480d2cad0 = true := by decide +kernel
theorem c8 : R 8 4 0x8284e82a0982209822098220987a091344c83609836098920a8222f82a0882a0882a088be081043b0cc2d8a44b078188a4128a40b3490509505413044130441304413054122489106c1306c13044150441517c110545f044150441420074180551484a0e82f148151488e692109061011a1093e108c61a946108c61a9461093e0994e08116108404410e1a842098420910a108b61a8421a8420983441826318423786a1087a1b82631842378304086a098c61a8d20c0fe1a8d219872538620e83a53888098c16849f2787c1ec9527c5b2787918c954cc9527c5b2d877264834cc9f2453329c8334875254a72507328c2d2a5550c41d0755542c2d2e4310b9b8 = true := by decide +kernel
theorem c12 : R 12 4 0x80e0b80e0b80e1f80e0b80e0f80e0b8161080e0b80e0b82e0380e0380e0b80e0f80e058420180e0380c5280e0380e0580e0380e0380e058044e80e03816038004a80e101521011a100e2100a42407210058100114f40305c0305c0305c0304c0f0fc0305c0104c1117c0305c030540300c030040304c0104403004130840300c6c2840100c0100c0100c0100c0100c130040300403004130041029c102286e17c10140460dc100ac1007aa880e0314a0380e0380e0383e0382e158b60380e058da0380e038561580e1580e0586e0380e0380e0f80e0b8562d80e03816061360380e0580e0383e038560b92a05842068360a93206126031103e8b0358b0278b0228b0518b014034025c901c170fc5b01c1701c0701c0701c0701c07028a101c1701c1701c2b07c6f01c170341b01c1701c0701c2b0ac0701c0b01c0701c0701c0b0309901c0702c0703091018861ec5827c581a4581345810c580981800a9e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x46e07c6f16c6916c6916c620746f1681a064b716c83244691bc691bc631f0171a46f2248f148151a0120400e035180280801d1801002001b8 = true := by decide +kernel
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
theorem c0 : R 0 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk book p10u2d7 p10u2d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem c0 : R 0 4 0xa00005000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 4 0x1500c0b0281e804000280000a = true := by decide +kernel
theorem c4 : R 4 4 0x8010280080a0000000a = true := by decide +kernel
theorem c8 : R 8 4 0x30140180a806058140f40201014 = true := by decide +kernel
theorem c12 : R 12 3 0x100a00805000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12)))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 4 0x20080200a5c1440503c0f03c0f00c5103c0f038648060188e0180a018060780601804374034bc0f03c0f03c0f03c0103c0f03878 = true := by decide +kernel
theorem c4 : R 4 4 0x20781e0781e0380c1e4d0000148060188e01806018020180a0180640806018044b4012040300c034b83c = true := by decide +kernel
theorem c8 : R 8 4 0x20101500c02052018040a000 = true := by decide +kernel
theorem c12 : R 12 4 0x20581e0180e0581e0780e030b50080a80601029008000081e = true := by decide +kernel
theorem c16 : R 16 4 0x20180402816050650080a9020502900c0b00c050140b01846 = true := by decide +kernel
theorem c20 : R 20 4 0x20001500c0300c0b01832806018040f40300c0b02828 = true := by decide +kernel
theorem c24 : R 24 4 0x20180c0a403008148060102900c1300c0100c470042700c0100c46010030040300403014030040500447118fa = true := by decide +kernel
theorem c28 : R 28 4 0x806400290000a806018060505100c030081e = true := by decide +kernel
theorem c32 : R 32 4 0x80e018040f40002a01806018141440300814 = true := by decide +kernel
theorem c36 : R 36 4 0x8000400c0105101d810a008004060f20385201804144070080600028 = true := by decide +kernel
theorem c40 : R 40 4 0x10080a806050290040300c0201032 = true := by decide +kernel
theorem c44 : R 44 4 0x23c81e0781e0781e07806010b502c0a0500040300814 = true := by decide +kernel
theorem c48 : R 48 4 0x806018160505100c0a0520501500c0f014050140302846 = true := by decide +kernel
theorem c52 : R 52 4 0x20001500c0300c0b02832806018140f40b02c0b01828 = true := by decide +kernel
theorem c56 : R 56 4 0x8060102900c0a052010150080a = true := by decide +kernel
theorem c60 : R 60 4 0x218ac617b52680141e00b03c0f03c0f03c0f02c0a16a0001500c0300c0b02832 = true := by decide +kernel
theorem c64 : R 64 4 0x103c0f03c0f02c0a0f28b87007838000181e00a03014 = true := by decide +kernel
theorem c68 : R 68 4 0x20380e0380a028160508d0000e0401e81405000 = true := by decide +kernel
theorem c72 : R 72 4 0x100c1300c0100c470042700c0109c02048110040300403014030140237200806018040906503c0b014050140701846 = true := by decide +kernel
theorem c76 : R 76 4 0x2688040a54202a02a860781e0581c1e40303c0f03c010040f03850 = true := by decide +kernel
theorem c80 : R 80 4 0x2008000a4010001400103c0f03c0f03c0701846 = true := by decide +kernel
theorem c84 : R 84 4 0xa86008000f000802070290000a = true := by decide +kernel
theorem c88 : R 88 4 0x2008080a40202a0081e0580a02806038082856b03c0f03c0f03c0b00c0f03864 = true := by decide +kernel
theorem c92 : R 92 4 0x2008000a40402a008020180602065004010001e = true := by decide +kernel
theorem c96 : R 96 4 0x20080601808144010050607a008020180602065004010040141832 = true := by decide +kernel
theorem c100 : R 100 4 0x93a1c02e1d02a14079790140527c9a220c3af29a01e4010040141828 = true := by decide +kernel
theorem c104 : R 104 4 0x8000b0290080a00103c0f03c0f03832 = true := by decide +kernel
theorem c108 : R 108 4 0x816030290180a802018040c0510080a = true := by decide +kernel
theorem c112 : R 112 4 0x80c054020381b018288060580c0f000 = true := by decide +kernel
theorem c116 : R 116 4 0x20580c0a40b02c0302c0b02815028508140a816010510180a = true := by decide +kernel
theorem c120 : R 120 4 0x8140540b028148140540b02c0b00c0b0280e07050 = true := by decide +kernel
theorem c124 : R 124 4 0x2030150180a80c0540b02814 = true := by decide +kernel
theorem c128 : R 128 4 0x10180aab2d30295600a = true := by decide +kernel
theorem c132 : R 132 4 0x2000380d0201440f0281480c05000 = true := by decide +kernel
theorem c136 : R 136 4 0x20080601804090650040f02c050140301c041420181e0280a028060508d03c0b014050140701846 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (cs c28)))) (appendSafe (appendSafe (appendSafe (cs c32) (cs c36)) (appendSafe (cs c40) (cs c44))) (appendSafe (appendSafe (cs c48) (cs c52)) (appendSafe (cs c56) (appendSafe (cs c60) (cs c64)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c68) (cs c72)) (appendSafe (cs c76) (cs c80))) (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (appendSafe (cs c96) (cs c100))))) (appendSafe (appendSafe (appendSafe (cs c104) (cs c108)) (appendSafe (cs c112) (cs c116))) (appendSafe (appendSafe (cs c120) (cs c124)) (appendSafe (cs c128) (appendSafe (cs c132) (cs c136)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 4 0x8020784e008069781204810008020480a0880202812048120481204812048107d40300c0f00c0100c0100c0300c030040312c0300407018b489600806048260481204812008060482604812008120186a008120186a0380c7d40303c1300c0300c090041500c0100c090240902407018b4 = true := by decide +kernel
theorem c4 : R 4 4 0x816058160586a0581e0581605812058160589e0580e0516900c073dc0b83c090240901c0702c0702409024f70240800409024070240b024090041501c0901c010594a81e0080a0080a0080a00802008020280a01802be80a0180200806011b95f4050040909c034bc09024090240902409024090240104c050240104c050240104c090240902136 = true := by decide +kernel
theorem c8 : R 8 4 0x20180601806028020080600806018060a802018020182a008220180204802018020180a01802028020b82caa40300c1300c0300c0f0240100c0100c0900c0100c030000302407018dc8020080a0280a0080a0084e0284e008120480a0080a0080a00006078860080a078860284e1380a1384e0280a132d100c0300c0304c030040b00c0300c030040903c0102c031540102c030d407018fa = true := by decide +kernel
theorem c12 : R 12 4 0x20188e099ba018060180201802018020182a04846018020188e0400a048020188e0080600806008120082a0a2bd00c0300c0303c03004030040300c0302409004030040303c030040304c0109c030040f03c03004170594a8060081201806008020080a04816038020082a0580e008005f40300c0300c0f00c0100c0100c2100c0302409004030040303c0f0042700c0100c1303c3500c0103c510040105968 = true := by decide +kernel
theorem c16 : R 16 4 0x207802028020080a1380202802008020080a00802008960180200802008030a1f500411004050042701423004050042602007014010140002c05004050040509c010140f0142709d2f0142709c05014265f22580a008121301204812048120481002812048120281200826028120082602812008260481204813092950040f09c0001c0902405044010240509c010140902409024090240902409840fa = true := by decide +kernel
theorem c20 : R 20 4 0x20180601806238020180201802018060188e0481200806008060084e01802018260084e0181e01802078020b82cb440300c0f00c0100c0100c0300c0300c0100c4b00403008b4896008060482604812048120481e0181209812008120186a008120186a048107d40303c1300c0300c090041500c0100c090240902409020b4 = true := by decide +kernel
theorem c24 : R 24 4 0x8122581204812048120481204816048022380604816038120487c694030041500c0300c0911c09024090240300c09024090041500c0100c090040101c0643a018020181e0980a04812018120581e018020181e0981e0781e0186a00802078061a802078061a80e0329503c0f0240902409024090240801409024031440102407018be = true := by decide +kernel
theorem c28 : R 28 4 0x8060181201804190110380f00c030240900c0902409024070188c806018060101a0180201802018060181257812008060080600812008060a8020880600812048060082e0b2a900c0300c0300403004030040300c030040312c0b00c0100c07018d2 = true := by decide +kernel
theorem c32 : R 32 4 0x80a0102e01804194010040100c080540611809806018041440100401008073d83c = true := by decide +kernel
theorem c36 : R 36 4 0x80601a960405100c020740300832806010360180419400034d006028 = true := by decide +kernel
theorem c40 : R 40 4 0x20581605816058160181601816058160581604812018160586a0581e058060586a07816018162a8aa0181caa402040148060181e0401e018020781e0781e0780e0311900c0300c0300405004030040300c030240f0040300403004030040304c0109c0303c030040f004170594a = true := by decide +kernel
theorem c44 : R 44 4 0x20180601806008060080600806018060481200806008060780600806098021380600806008060082e0b29512c030140808409024090240900c0b024350240301c0302408078d2816058160581605806028060581605816288160481201816288160586a01816018260581e05806058aa2a806072d112c0302c090d409024090240903c0b024350240301c0302408078d2 = true := by decide +kernel
theorem c48 : R 48 4 0x20404a0080601806058142840008c000240300c0100cf616a07812008069880601816050b512c0100c0904c09024090240902401024030d401024030d407018d2 = true := by decide +kernel
theorem c52 : R 52 4 0x896258020180a0507912c09024090240f00c0904c09024010240e0840f024030d407018d2806018060181e0180201802018060181204802018020181e01802018260084e018020781e018020b82ca549b004090040900c0103c0301864 = true := by decide +kernel
theorem c56 : R 56 4 0x8060181605051004020a40300c0b028468026895c138020081e018042d40f12c0300c050283c = true := by decide +kernel
theorem c60 : R 60 4 0x80601826018060180600806018060780600806008041180600806018000580e0320900c0304c0303c0300c0100c0300c030053100c0100c022d200806078260481201806008020181e0981e07802018020180e031a500d4b0140100c0900c0b0285a = true := by decide +kernel
theorem c64 : R 64 4 0x806018260180607806008060180201896018020380c55401024010149b00401004040bc0b01c01004542581781e018120a8060081207810168040a8060181e0780201802018020080e031f50240303c0100c0f04c09038250002b0040100c0f04c0f03c030040100c0100c070190e = true := by decide +kernel
theorem c68 : R 68 4 0x20182a01806098060080609802088060080609806010500d8020180201802018260080609802138060080600806008260930d00c0304c0300c0300c0100c0300c0f0240100c0100caf00c0101c063720182a018060180201826008220180201826018041303200806008060080600806098020984c18806078060081e0082e0b30d00c0300c0300c1300c0100c0005c0100c0300c090140102c030840100c03004070190e = true := by decide +kernel
theorem c72 : R 72 4 0x20180601806028020080600806018060a802018020182a008220180204802018020180a01802028020b82caa4030141300c050140503c0503c030240300c0100c0100c050140501405014070190480601806258041940900c0f0040303c130240e0740900c0100c0f04c0f03c0100c0100c0100c0701904 = true := by decide +kernel
theorem c76 : R 76 4 0x20180607806008060080601806018060080625806008060117d12c0100c0904c09024090240903c0302413024090040900c350040900c35024084120181e0980601806048020a806008060481204812048120417d00c0300c0303c03004030040300c0302409004030040303c030040304c0109c030040f03c03004170594a = true := by decide +kernel
theorem c80 : R 80 4 0x201806018060080600806008060180600806258060080e0317d0244b0240902409024090240111c0900c17004090240902407018d28060082a018060181223812048120480601812048120082a01802018020080e0320900c0100c0f04c090240302c0f00c0100c0f04c0f03c0f094030040f004030040f00c0701922 = true := by decide +kernel
theorem c84 : R 84 4 0x24d802048020484a0081e01804324080dc0100c0300c0b028508020080600812120682303300c0300828 = true := by decide +kernel
theorem c88 : R 88 4 0x2018020a8060181223812048120380601812048120082a018020180e0380c78401024010149b0040100401016160f40100c0301c062a81e81e018120a80600812078101d8041a8060181e0780201802018020080e031f50240303c0100c0f04c0903837000390040100c0f04c0f03c030040100c0100c070190e = true := by decide +kernel
theorem c92 : R 92 4 0x24d8020480200806018060480c3240100403004090183c80601806018020180201802018060180201896038060080e0380c6940912c09024090240901c090044702403004090240701c090fc07018dc = true := by decide +kernel
theorem c96 : R 96 4 0x80e0380e0b80e0380e0280e0380e0380e0311900c0300c0301401004030040300c0305405054030041500c0104c210040900403004030140300405004010515e8020084e058060081e0581600802018160180204802008060080001802018047d401024010149b00401014030040101c0115407018a0 = true := by decide +kernel
theorem c100 : R 100 4 0x80a0280a02814038102340f02c092040902c0b03c03004090240900447024090200502409020dc806018120280e058160280600852038060b812018060080e0b80605802051e101c030240301c0700c0104c0501c09004170040700407018be = true := by decide +kernel
theorem c104 : R 104 4 0x204896048120781604812048120088e0181204812048105a4030041500c0300c0911c09024090240300c090240502c090041500c0100c010040843a0080213816008020080a028060081e0581600806058060007e0080200016008060121d0103f0040100c01000090205a = true := by decide +kernel
theorem c108 : R 108 4 0x2008120293600802008082280200806011041140f00c090540300409020430084103c0303c0f0140b004030040300401038fa93600812008060081e010a1004010040210032 = true := by decide +kernel
theorem c112 : R 112 4 0x802039620081e0380c230a011c0701c0901c0300c021420380e0380e0380603806038160380e0380c4640701c0702828 = true := by decide +kernel
theorem c116 : R 116 4 0x80e129a0268520580c258160101a030f101c0301c2900c030281014203852d08120480e0380e0380604826058122780e0380e048100780e0480e031f501cd01240102c0611c020305a = true := by decide +kernel
theorem c120 : R 120 4 0x80e0580200802030820506a030c900407094010040302c070a4240cce61e2038520584a0385205806148140880c3c4070a40b094090240701c0b01c07024090a40b0244f0240701c0b01c090200f01c0901c090f92c = true := by decide +kernel
theorem c124 : R 124 4 0x802038020081603b3a05036030c9004076004c12407004070a04e064061e20180c2380c2580614812010b52c40b0040101c2902c07028170186e = true := by decide +kernel
theorem c128 : R 128 4 0x89600806048260481204812008060482604812008120186a008120186a0380c7d44b02c0b02c0500c0911c0b0040b02451024090240302c090d40b0242102c010040100c0900c3502c01004090240b1517c80603806038060180e030a101c030040101dd90281d0185a = true := by decide +kernel
theorem c132 : R 132 4 0x80e369620385205802018141b80c3740701c0701dca0fc03028230186489600806048260481204812008060482604812008120186a008120186a0380c7d40700c01014070041f01c0902c0100c0f0540700c0f04c0103c1103c0701c0f0041301c0102c010040f0040f04968 = true := by decide +kernel
theorem c136 : R 136 4 0x2038060380e038060380e01816050dd0040701c018640b00c0302c020a4061e20080ec080e03802140a20380e0180e018160104e0315501c0301c010a40301c0700c0902c0b00082 = true := by decide +kernel
theorem c140 : R 140 4 0x2008220080a0084e028460080a118022380a0084c2809e02802028020280207802078020281e0284e130620280a0284e0082609335014070284502c0701c070183d0186e802038160380e00086058020180e01816010760314100407094010040101c0b01c290283901882 = true := by decide +kernel
theorem c144 : R 144 4 0x806018060180a0080201802018060182a00806008060a80208806008120080600806028060080a008a2282a900c0304c0302c0300c0f0240100c030041300c0900c030041300c0102c0b028fa8060180601826018020580601806018020481e00806008160186a04816051e102c0b02c0b02c3502c0f02c0302c0b03c0b02c0b02c0b028be = true := by decide +kernel
theorem c148 : R 148 4 0x81e0080a0080a0080a008020080202802008f200802011691e4050040909c09024090240902409014090041301409004130140900413024090210e8020784e00812028020480a138020281204812048120416900c0300c0303c03004030040300c0302409004030040303c030040304c0109c030040f03c03004511414a = true := by decide +kernel
theorem c152 : R 152 4 0x20781e0480a04812048122a81204812078120186a00812058146440300c0f00c0100c0100c0300c0300c0100c7900c0115403008c88f2008060482604812048120481e0181209812048aa008120186a008120186a048108740303c1300c0300c0100c090041300c09024090240915409020c8 = true := by decide +kernel
theorem c156 : R 156 4 0x8123c812048120481204812058a2048022380604806058105f4030041500c0300c0911c09024090140300c090240100c090043500c010040b02904806008060782604812018160780600806078260781e0781e018020081e0186a00806058149140b02c2102c0b02c0b02c0302c0b02c0b00c0b02c0502c030140b028dc = true := by decide +kernel
theorem c160 : R 160 4 0xa6018160180419401004010082880601812038060107900c0300c0300403004030040300c03004031e4030040b028be = true := by decide +kernel
theorem c164 : R 164 4 0x806018120180419401005a21602880a010ae018041940100403004081503c = true := by decide +kernel
theorem c168 : R 168 4 0x806018120181e008260781e0781e078160511900c0300c0300405004030040300c030240f0040300403004030040304c0109c0303c030040f004511414a806019c42e05100c0216c0300832 = true := by decide +kernel
theorem c172 : R 172 4 0x20581605816058160180a0181605816058a205812048060586a058161a806058060981607816018a228806072bd1e40302c090d409024090240903c0b024350240102c0302408178d28160581605816058060580605816058160581204806058161a81607816018161a81e05806288a20181ca540300814 = true := by decide +kernel
theorem c176 : R 176 4 0x81e048020180e9880602806058143747900403024130240902409024090040900c350040900c3502c0a34a018060180600806008060080601806048120080600806078060080609802138060080600806008a2282951e4030140818409024090240900c0b024350240102c0302408178d2 = true := by decide +kernel
theorem c180 : R 180 4 0x806018060181e0180201802018060181204802018020181e01802018260084e018020781e01802288a0a549b004090040900c0103c0216a040ca008060580601816050b5000630040300c0100846 = true := by decide +kernel
theorem c184 : R 184 4 0x802d1a98338020081e018042d40f1e40300c050283c8f23c8020180a050791e409024090240f00c0904c09024010240e1840f024030d40b028d2 = true := by decide +kernel
theorem c188 : R 188 4 0x200806078260481201806008020181e0981e078020180201816051a500ce3014010086900c0b0285a8060181605051004030240300c0b02846 = true := by decide +kernel
theorem c192 : R 192 4 0x3781e018120a8060081207810368042a8060181e07802018020180200816051f50240303c0100c0f04c09038650006b0040100c0f04c0f03c030040100c0100c0b0290e80601826018060180600816018060181e0180201802010c60180201802058147d40300c1300c0f00c030040300c0300c03004174c40b00c0100c03008dc = true := by decide +kernel
theorem c196 : R 196 4 0x8060a806018060080609802088060080609806010cc2c802018020180201802098060980213806078060081e008a2282f900c0300c0300c1300c0100c0015c0100c0300c090140100c0102c03084030040b0290e8060182601806078060080601802018f2018020581455401024010149b00401004010106f00c0b0088c = true := by decide +kernel
theorem c200 : R 200 4 0x205842058160584205816108060981601816108160581610816018160184228816050d02e80605806058060584201814be40300c031e4020ca04806078020181e09812070b60480600806078260781e008060080600806058148240300c1300c0300c030040300c0303c090040300403534030040b028dc = true := by decide +kernel
theorem c204 : R 204 4 0x20181e0980601806008060480209806048120481204812048106440300c0300c0f00c0100c0100c0300c090240100c0100c0f00c0100c130042700c0103c0f00c011445052a0180601806028020080600806018060a802018020182a008220180204802018020180a0180202802288a0aa4030141300c050140503c0503c030240300c0100c0100c0501405014050140b02904 = true := by decide +kernel
theorem c208 : R 208 4 0x8060082a01806018122381204812048060181204802018120080600812008160520900c0100c0f04c050240900c0b03c0f00c0100c0f04c0f03c030040f0040f00c350040f00c0b029368060181e0180201802018060180601802018f20180600806011911e40100c0904c09024090240903c03024130240902401024030d401024030d4090210e = true := by decide +kernel
theorem c212 : R 212 4 0x8020080600810390781c40300c020a2018060180600806008060080601806008063c8160180201816051a5024790240902409024090240902c510240111c030240302c09020d2 = true := by decide +kernel
theorem c216 : R 216 4 0xf6078060482a018020481e040f2010e6018060781e008060080600802058147d40900c0f0040303c130240e1d4001dc010040303c1303c0f00c01004030040302c0a43a4d80204802048060081e010b5020750040300c0500c0b0285a = true := by decide +kernel
theorem c220 : R 220 4 0x207802028020280202802008020080a02802d2802008005a5a501401024270240902409024050240104c050240104c050240f08c09024083ea0081e13802028020480a08802028020481204812048105a401024010149b00401004041ec0302c030088c = true := by decide +kernel
theorem c224 : R 224 4 0x81e0080a0080a0080a00802008020280a0089600802008022a19112c050040909c090240902409014090041301409004130140903c2302409024091510e8020784e0080a00812028220080a008120481204812048122a19145501694e94044b1e046 = true := by decide +kernel
theorem c228 : R 228 4 0xfe0781e0781e0781e3d85a04a5a0483a048f60495e040f85f4770c48d0742f12c7811a188624683a178963c08d15c4112c3b1044b1e046 = true := by decide +kernel
theorem c232 : R 232 4 0xfc418621c84a0e85c061002d40300c030088100c0100c0100c0300c081f4090040300403004090040305401044030040902403004511415485a0e85e1285ea59c42307f0c41d58c2f0bcd168850 = true := by decide +kernel
theorem c236 : R 236 4 0x201806181121c84a35024380b50c42f0e425070102184681e0781e0785e178121c812128120e810078104214021c0e2140300c09004090240904c09024090240b028aa = true := by decide +kernel
theorem c240 : R 240 4 0x20185a198f6128380b0ac2840300c2d074390941c0d05416a01806181161c84a35064290b500c030b41d0e425070141c85a = true := by decide +kernel
theorem c244 : R 244 4 0x23c80202810478120481204802018120981204812048061a8120486a058147840300c0300c010140100c0100c0300c0902401154030040305c0100c0100c130042700c0f00c0103c0114451001688061883a1984a170382d0a10088345c1d0e08d070181605a = true := by decide +kernel
theorem c248 : R 248 4 0x22580202810488120481204802018120981204812048061a8120486a0380c7840300c0300c010140100c0100c0300c0902401084030040304c0100c0100c130042700c0f00c0103c0105c1657a19862468f20e85e2508d00c0b01c05014030140f0b4090cc0f0940e23c0f0740e080be = true := by decide +kernel
theorem c252 : R 252 4 0x806058621984a3d85c120e82d4330c48d0742f12c7811a19862468960e85e3c08d00c0f01c050140f0b4090cc0f0940e2440f0740e180aa = true := by decide +kernel
theorem c256 : R 256 4 0x21983a4683a3d8963c08d0cc312341d0bc4b1e0468661891a0e85e258f02340302c070c4330947f0b83619064 = true := by decide +kernel
theorem c260 : R 260 4 0x8060180605816168661285e0e0583c0f100c0300c310cc330941c0a876192188669683a1795ea608d00c0302c0b45c3224c1d0b8261986e = true := by decide +kernel
theorem c264 : R 264 4 0x802168661283a0e078370a100c0300c0b02c2d0cc250bc1c0e86c1e2018060186219866128381c0d4324010b4330941d0702e1e850 = true := by decide +kernel
theorem c268 : R 268 4 0x2048f20481204812048160480223812018a2008120480e03812058146e4030041500c0302447024090240700c0302409004030240100c0b02c0a39a01806018060080600806008060180604812008060080600806008060980201802018020180228800a0401044010140109c0508c010142300405000922340500405004050040f0040f004050040501427098950140509968 = true := by decide +kernel
theorem c272 : R 272 4 0x802048020293600802028060080e01806058144b49b004090040100c0300850802008060005100c0300c0300403004030040300c03004031e40700c0102c0b028d2 = true := by decide +kernel
theorem c276 : R 276 4 0x9de1891a0e85e258f02340f0040500405004050040100401014050048100401018b4902028020484e04812048120480a048020980a048020980a0481e118120480c7d40103c2700409014110040500405004090240902409018b4 = true := by decide +kernel
theorem c280 : R 280 4 0x2008120080200812018060280a0880a0280a0280a0380c5a4010040f00405004050040500409024050040500405004050040503c0503c0509c050140509c0510c4252a008020780a028020280202802028120280202802028020a81e0081e0080a07822028220280a028220283e0f2bd01c030c0970e4251ac450a05a = true := by decide +kernel
theorem c284 : R 284 4 0x81e0781e00812078460081e038120781e0480a038060416903c0101401014010140100401004050140112c01004002d22580a0081213806048120481204812028120082602812008260281207846048120421d0040f09c0100c09020990040500405004090240902409020be = true := by decide +kernel
theorem c288 : R 288 4 0x8020084e008020781202802028020280204802058120080200802001b903c0103c0f005a712846896008020484e048120481204812048120784e028120082602812008260281207846048120380c9b40103c270940903c270240102405024090240902407018b4 = true := by decide +kernel
theorem c292 : R 292 4 0x20380e0380e0380e0386a038160080e2a80e0380e0380e028022a80e0381603816008160380a0880e0280a0f2bd004050040f09c090240100c0b03c0f00405014010140f004130140f03c4303c0f03c0e4620080202802028020280202802048120280202802028020f80a0080a0080a0780a1380a0280a1380a0283caa40f03c05024090240903c090240104c0b0240902409020b4 = true := by decide +kernel
theorem c296 : R 296 4 0x80202822008020484e04812048120480a0880202802028020480a048120480e03209004010140101401014010140100401014050044b0040101c06322048960481204812058120284e04812048120580e048122a17d004050440100401024270240902405024050440101401014010140302409024070190e = true := by decide +kernel
theorem c300 : R 300 4 0x2008004f8020280202802028020495e0480a0080a0080a0080a0480a048120480a0880a0280a0880a0f83caa40e2740902409024090209b0240901c0620a0080202802028020280202802008020280a0089601802008020380c6e40912c0902409024030240509c0900c21024090240902407018c8 = true := by decide +kernel
theorem c304 : R 304 4 0x14a00812008001940501405004090240611a00802008021206428c0e28401014090240102409024090240701896 = true := by decide +kernel
theorem c308 : R 308 4 0x20213e6881014405000a9004000ca0280a028001440501405000a70903c = true := by decide +kernel
theorem c312 : R 312 4 0x81e04142008120080a0781e0781e0781e0380c4b401004050140500405004050040903c0500405004050040f0040f0040503c270142701405014270141f079548020013a04051004002ac0100032 = true := by decide +kernel
theorem c316 : R 316 4 0x80601806018020280201802018062380604812008420180201826078060082601802018a20b81e018020780200824b944b02405024230240902409024090040703c0903c2303c09020b1020dc15c5681e0281e0281e0281e0281204812041360480a048120781e0781e1181e078260b81e0781e0781e1181caf40028814 = true := by decide +kernel
theorem c320 : R 320 4 0x20216a008020780a07812030b503c050049b0040300c04142258020181209812048120481204812008120186a00812078460380c6e44b00405020b3024090240902409004070240900c3500409020b1020dc = true := by decide +kernel
theorem c324 : R 324 4 0x2008020780202802028020280204812028020280202802028020281e0281e0284e0280a0284e0283e0f29560c0502401014010040e142c180a048020080a0781e580b5020b7014010240100c030105a = true := by decide +kernel
theorem c328 : R 328 4 0x2029a25780a0781200802070b503c4b00403014040f22589602806028081e44b0240902409024050240104c050240e2cc050240f08c0902407018dc = true := by decide +kernel
theorem c332 : R 332 4 0x8020084e00802008020280a0081e0080a0080a0080a0016a0081600802008007d4010042703c010040500401004050149b69c0100401000b48004e80a02802048060115c2d40100c022b028 = true := by decide +kernel
theorem c336 : R 336 4 0x2048060281ec180a0080a0280a0280e031050240503d83010bd014050140501405014242305e802048220080a0481e041760014e02802028020281e0280a0781e0780e031f50240103c050040f09c090240e2dc042e40b03c05004050040503c0105c0f03c070190e = true := by decide +kernel
theorem c340 : R 340 4 0x8120081e028020784e0481207156048020280a0780a0080a0080a0781e1181e0780e032310040109c0100401004050140103c090140101401014012bc010040101c063c200802008020084e02802021520280a008120280a018022380a0080a008020080e0321d0040109c0103c0101401004050140112c0100407018aa = true := by decide +kernel
theorem c344 : R 344 4 0x896028020484e04812048120480a048020980a048020980a0481e1181204812048108740103c270040901411004050040500409024090240902409020c88020284e0080a0281e0281e008120280202802028020280a0280a0280e031e1004010044b41032 = true := by decide +kernel
theorem c348 : R 348 4 0x8020081e1380202802028020280204812028020280202802028020281e0281e1180a1380a0280a1380a21884af40103c2702409004050240902409024090208c8020081e0280a0080a0080a0080a0080a0080a0080a0082607802078020281e0880a0880a0280a0880a0f83caf40f0040500405004050040100401014050044b0040100401000c8 = true := by decide +kernel
theorem c352 : R 352 4 0x896028120481200812138120481204812048020980a048120480e031b900401004000a0608020417e0480200a0c2840f03c0100028 = true := by decide +kernel
theorem c356 : R 356 4 0x80202822008020484e04812048120480a088020280202802048120480e031e1004050040f09c090240103c010140f01401014010140f03c0f03c0f038e6936008120280201806070a1020c3024010240100c030105a = true := by decide +kernel
theorem c360 : R 360 4 0x204802028024d8020280a018020080200800464090140103c270140103c2702409038c22fc0832405004050040503c0f41c05004050040503c0f03c0f01c0657a008220080a0084e028460080a11802028021318c6280a0080a0080a0080a0080a0080a07a0e0284e0280a0284e0283e0f30d0040109c0103c0101401014010140100401004050140112c0100407018e6 = true := by decide +kernel
theorem c364 : R 364 4 0x8ae208961d8823c8942340300c0f00c0100c0100c0300c0300c0100c7900c01008b48f2008060482604812048120481e018120981204802048061a802048061a8107d40303c1300c0300c0100c090041300c090240902409020b4 = true := by decide +kernel
theorem c368 : R 368 4 0x659f21d9a2208822e9a0280cb03c0f03c0f03c0f2b42d024af0243b024ad025db024ae2fa2088225876208ba2508d1044112c3b1045d12846 = true := by decide +kernel
theorem c372 : R 372 4 0x6981c68806018120081204812098120481204810500ca33cf90e09f0ec403342816a01806018046680600806008060180604bb6048020180201812048020a80600812048060082a0026d0b43b1009d1045d38846 = true := by decide +kernel
theorem c376 : R 376 4 0x8060185a1d870538762e0802d40300c9c354382946b1742816a7c8821c1461d1a61408d03c0f03c0f03c41104090e408284090ec08344090a0aa = true := by decide +kernel
theorem c380 : R 380 4 0x201806018064e1b21c1821d8ba140dd00c032743b0e0bf2b45d0a05a8046793a1d8706b8762e8502d4030b4572b0a90ecbd0a050 = true := by decide +kernel
theorem c384 : R 384 4 0x8ae208962e87620894234571044b12c3b1045c11a008060780e0280a0280a0785a048ae071660785207876078b8644033e43b158ab1045d76050 = true := by decide +kernel
theorem c388 : R 388 4 0x22088225876208ba2508d15c4112c3b1045d12846896028020484e04812048120480a048020980a048020981204846048120380c7d40100405004050040500405004090240500405004050041f01401014010140f0142701405014270141f07954 = true := by decide +kernel
theorem c392 : R 392 4 0x22b876258765697a2508d15c4112c3b1045d128468ae208961d8822e89423403274562dcad1045d0a050 = true := by decide +kernel
theorem c396 : R 396 4 0x2018060193a2b8ac5c8762e8503240300c0b02c9d158c32b441174281ba7c8ae57876208ba5708d00c0302c0b2745636c3b1045d0a06e = true := by decide +kernel
theorem c400 : R 400 4 0x2018064e8ae1c18a568ba140b5004110040500427014230040508c0101401098da35c0500405004050042703c0103c010140f09c0509c050140509c0509c266420085a2b17a1d8762e0882840300c0302c0b0b4562ec410ec5c10878 = true := by decide +kernel
theorem c404 : R 404 4 0x80a008020180602079004010040101832806018064e8ae1c1921d8ba140c900c0302c0b2745631cad1045d0a06e = true := by decide +kernel
theorem c408 : R 408 4 0x8060181e01802018020180601806008066f80600814554df004030241302409024090040302413024090040900c350040900c35028f08060782601806018020181200826018120481204814554050040f09c090240103c0701401014010140f03c0f03c07018c8 = true := by decide +kernel
theorem c412 : R 412 4 0xfe18ac617b52229a2ee0a101c030c439090e11ac450a05a80e0180618872121be35888230c901c0701c030c0dd0e425074450a06e = true := by decide +kernel
theorem c416 : R 416 4 0xbc20584a04812038160380e04816048420180e0580e04812038120b816051e102c0220d170e0e51ac44120e219212bb871816018160180c2840701c0b01c0632c0701c001fc0b0c40b58c0b0bc0b6a40b77cd1180dc = true := by decide +kernel
theorem c420 : R 420 4 0x2071d217872128d6228502840700c3039c390946b1142816a0081e138020480a08802028020280204812048120480e0317d02c2500c0b00c0b01846 = true := by decide +kernel
theorem c424 : R 424 4 0x20319e018621c848778d4750943240b02c0b00c0b02c0b77c0b02c0b02c0a3b0cd008eb00c0b028c8816058160181605806018a20180601806018066f806011696842f0e61b1ac4578046 = true := by decide +kernel
theorem c428 : R 428 4 0x2058160581605816011e601816058160581605816011f20181605814698147840b02c0b02c0b02c023dc0302c0b02c0b13c4f02c0302c0302c0b02c03020d100c0b00c0b00c0b00c4f021541ea05814798041940701c0702c07018ce20c0b45c0b0e40a3c40b0740a3b04d180c8 = true := by decide +kernel
theorem c432 : R 432 4 0x80e018607f872128d47c8502d40e3f42f0e4251a8f70a05080e018607d872128d47a8502d40f75c2f0e4251a8f30a050 = true := by decide +kernel
theorem c436 : R 436 4 0x2018061820a1c84a3599e140b52c1030e4a1284a51142814203962702021c94252926140b578c39284a5114a10a046 = true := by decide +kernel
theorem c440 : R 440 4 0x741f60080c1440f0c10b0e4251a90d0a0501d212216170504090178c0302c02425592040b018d502c0302c0622c010190705c0b018e6 = true := by decide +kernel
theorem c444 : R 444 4 0x1fad08020380c1940b02c2102c0b02c0b00c0b028f1028e502c0302c0b0288c438c8800778020080e0580c2310502c0300828 = true := by decide +kernel
theorem c448 : R 448 4 0x806018060180202802018020180623806048120084201802018260780600826018062882e078060081e00802092d102c0b02c0b02c0b00c0500c0b02c0b02c5102c090240302c3502c0b0d40302c0304c0b03c0b00c51144030395e8060180601802028020180201806018120480210806008060980201802018260084e0181e01802078020b82caf4003fc01004070183c = true := by decide +kernel
theorem c452 : R 452 4 0x8060780e0280a0785a048660784a072220783a072245547900c050211302409024090240302c090d4090040b00c090205e34a0380a0080a038021f80e04816008060782a0381e078520081e0881e0380e0781c8880e008020780207824aa44b004050211102409024090040302413024090240900c35024090d407018f0 = true := by decide +kernel
theorem c456 : R 456 4 0x22b882258961d8822e08d0040303c070140503c2d024570391503c2903c3b03c5c2d225802028108a81204812048120480203812048061a81204162041a50cc312344b0742f1e046 = true := by decide +kernel
theorem c460 : R 460 4 0x23c80201812098120481204802018120981204802048061a802048061a816051f50cc312341d0bc79128468f200806048260481204812008060482604812008120186a008120186a058147d4070140b00c0900c0702c0702c0703c0703c0f0a40b03c3500c0701c0b01c0f0389101c0101c0f05c0701954 = true := by decide +kernel
theorem c464 : R 464 4 0x20180601862198661283a678503240b02c0b02c0b02c2102c0302c0b02c0302c0302c0b02c5100c050044700c0702c162491648a0080e008160180605806030b50cc312341d0bc4b1e046 = true := by decide +kernel
theorem c468 : R 468 1 0x401044010140109c0508c01014230040508c011191643c0500405004050040f0040f0040f0040509c0501427098950117c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))) (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (cs c52))))) (appendSafe (appendSafe (appendSafe (cs c56) (appendSafe (cs c60) (cs c64))) (appendSafe (appendSafe (cs c68) (cs c72)) (appendSafe (cs c76) (cs c80)))) (appendSafe (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (cs c96))) (appendSafe (appendSafe (cs c100) (cs c104)) (appendSafe (cs c108) (cs c112)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c116) (appendSafe (cs c120) (cs c124))) (appendSafe (appendSafe (cs c128) (cs c132)) (appendSafe (cs c136) (cs c140)))) (appendSafe (appendSafe (appendSafe (cs c144) (cs c148)) (appendSafe (cs c152) (cs c156))) (appendSafe (appendSafe (cs c160) (cs c164)) (appendSafe (cs c168) (cs c172))))) (appendSafe (appendSafe (appendSafe (cs c176) (appendSafe (cs c180) (cs c184))) (appendSafe (appendSafe (cs c188) (cs c192)) (appendSafe (cs c196) (cs c200)))) (appendSafe (appendSafe (appendSafe (cs c204) (cs c208)) (appendSafe (cs c212) (cs c216))) (appendSafe (appendSafe (cs c220) (cs c224)) (appendSafe (cs c228) (cs c232))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c236) (appendSafe (cs c240) (cs c244))) (appendSafe (appendSafe (cs c248) (cs c252)) (appendSafe (cs c256) (cs c260)))) (appendSafe (appendSafe (cs c264) (appendSafe (cs c268) (cs c272))) (appendSafe (appendSafe (cs c276) (cs c280)) (appendSafe (cs c284) (cs c288))))) (appendSafe (appendSafe (appendSafe (cs c292) (appendSafe (cs c296) (cs c300))) (appendSafe (appendSafe (cs c304) (cs c308)) (appendSafe (cs c312) (cs c316)))) (appendSafe (appendSafe (appendSafe (cs c320) (cs c324)) (appendSafe (cs c328) (cs c332))) (appendSafe (appendSafe (cs c336) (cs c340)) (appendSafe (cs c344) (cs c348)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c352) (appendSafe (cs c356) (cs c360))) (appendSafe (appendSafe (cs c364) (cs c368)) (appendSafe (cs c372) (cs c376)))) (appendSafe (appendSafe (appendSafe (cs c380) (cs c384)) (appendSafe (cs c388) (cs c392))) (appendSafe (appendSafe (cs c396) (cs c400)) (appendSafe (cs c404) (cs c408))))) (appendSafe (appendSafe (appendSafe (cs c412) (appendSafe (cs c416) (cs c420))) (appendSafe (appendSafe (cs c424) (cs c428)) (appendSafe (cs c432) (cs c436)))) (appendSafe (appendSafe (appendSafe (cs c440) (cs c444)) (appendSafe (cs c448) (cs c452))) (appendSafe (appendSafe (cs c456) (cs c460)) (appendSafe (cs c464) (cs c468))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 4 0x8020482200806039ee059fe0080206818068020680a0d80e0082e0680a0880e0082e0681a0680e038160381a0681a069ee068180381a0680e068160681a06000ff41002c2309c2317c2708c274bc2309c70020070645f09c1909c2306c4917c1108c1108c4908c711c41117c5e57a01806018060182e0182e048060086e018020186a018060182e0182e0681a00842018020187a0182a0a8be0182e0481200822018020189e0a9ee008220182e0082a27812278060082a0482a0082a0a4ed0500505413044130441304413054120080106c130443d044150441517c111c41504415044150445b1694a = true := by decide +kernel
theorem c4 : R 4 4 0x802008020080a0780a0080a0080a08802098020081a0680a0080a0080a088000a80a0080a0082202822110260080a088020a8121f802048921f80a2789e0282208ae90940300c0300c030540304c0900c0100c0100c0300c02044030f40d0340100c010080f00c150545f00c15024090040305401044030041100c1500409054091243f004150521c802008120080a0080e0283e038020b81602842038020b802008020280e0283e01816018027f8960280e038160380a00806009ee00808058060180e0181601802000090944b014010341100c073dc0b3fc0d0340d01c0d5d40702c070342b01401034110340d0340d3dc0d030090340d01c0d02c0d0340d0041501c0507c0d0041502c050840d004150340c00a44 = true := by decide +kernel
theorem c8 : R 8 4 0x8281682a0982209822098220987a0905414836098221e8920a8223882a0882a0882a088be2f2590402708c2708c270882509c2309c70088210642708c1a07c2306c230442204c1108c4908c711c4231c4718015e80200802008120080a0082602822008260803a02802008020681a020360080a088021e80a008120480a00822028220082a088be02846008122489e0487e0080a2787e02822080311d40300c0300c030543c05c0304c0103c0100c0100c0300c030f4472d40304c0d0340100c350040300c1500c15004030040305401044030041100c150244913c01024150041505230 = true := by decide +kernel
theorem c12 : R 12 4 0x201826018260180601806008060080610802018060a8060981c198060980208806098060181a068021e842008060980201802018260084e018020186a008060082e0b425004010040101401014010140101411004130445f004010340d01413004010f41101401014010440508c010141100415014010140101411024490142108405044111ba128060982a2f8060a80601806018020180201802018061e82a2f8060981a248061e8020d80609806018181881a00806098021e82200806008061e8021e8340f8060080600804078020b82d2740300c030540304c0300c1300403004030040300c3d00c1300c0304c0d0340100c0100c010440305401054100bc03054090541100403054010440302403004090041705a1c = true := by decide +kernel
theorem c16 : R 16 4 0x201826018260180601806008060080600806070f60182600822018260082201826018262381a0680201802018020182600806098021380600806008060082e0b3fc1e07712c0c1d0721c40d0406f0486c1a8681986418c0d0340d52caf030370340d030310340d03411034141805f0340c0ac0c08c0d0340d0340d034110305d0505b0341103059050570342b0aa620aa090a4288120a09c268182509023088210801f81a0a81a098181e8341d81a0981a0881a1e81a0681aa595e0681a0681a0681a06818148181081a0681a0681a0685615439004010040101401014010141100039014010040103037034010f4210141300405004050041b014110041506c5f014190040406c010141103035014010142107c0506c1b1ba26 = true := by decide +kernel
theorem c20 : R 20 4 0x8020010a008020880a0c802008260880a0c802008003408a02802028220087a0280202802028020880a088020a8222f80a1180202802028220410602802028420f80a088222d46100c3d00c1300c1500c130388100c130041100c1300c1500c0300c0100c13004130440100c1300c0219843004030840100c0100c0100c130042700c0104c03004030041304a268020d80200802028020880a0c8020082608802000c82080a0080a0080a088003f80a0080a00822028221104a0080a088020a80a0080a0080a088020a80a1084202822089ed13403054030540304c1517c0304c010440304c010440304c030087d00c0304c01044030040304c0104c1100c021883f0040300403004030040304c0109c0300403004030041304a30 = true := by decide +kernel
theorem c24 : R 24 4 0x8060a80609124488060a8020d80609802088060a8060a82a01806008044380042806008043e806010ee2509a00806008060080600804168001380600806008060082e0b43900c1500c130041100c130041100c13004130408f00c1300c1500c0304c150040304c01044030040304c030087412c0100c0100c0100c130040304c0109c0300403004030041705a3a8020d80200802078260880a0c8020280208802000e42480a088004680a0080a0080a0080a088020a8204580a0082202846008120080a0480a088020a80a088020a80a0f83d1340222403054030540304c010440304c010440304c030088700c0304c0f04c110040304c010440300c021c047004030040303c030040304c0109c030040f03c030041705a1c = true := by decide +kernel
theorem c28 : R 28 4 0x20a13e0a8260882608826088261e8244e1360d8260887a2482a088be388220a8220a8222f8bc964010040100409004050440104c102640500405004010040d03405044010f405004050040902405044010541117c05004110141108c2500405024150243f00415014110141100415054050fc3e98a01806018060182a1e12e018260081e0080600806018060187a2396a018260681a0080600806878060a8060a802018020182a00822018020a8220489e018020a8120a8020a829184030541500c030540106c03004030540106c0300c021e04f004030040300c1500c1300411038950041100c3504dc90041100c130040300403054010440300403004030041705a30 = true := by decide +kernel
theorem c32 : R 32 4 0x89602802068205715a1784a0681a068185281a0681a0681a8780a0081a0881a068184e81a0681a1281a0681a0681a0680a0881a0082a0281a0082a0680a0881a0082a0681a1546100409044002a8a90bc25004010340506c0d004130340506c01034050440d0043d0340d0340d0340d0340d0309b0340d034250340d0340d0340d0342a782008020080202802028220014e0280202802008020614a0680a0088e0284e0087a02802028220082a0d8be028020d80a0c8020282206146028020280202836028220087a1e80a0f83d2240304c0304c0300c0300c0100c0100c0100c030540304c0e2840304c0104c1100c030340d0042100c0104c0304c0100c0100c130041309c2500c0100c0100d2b0041705a1c = true := by decide +kernel
theorem c36 : R 36 4 0x80200802008120080a088020980a0082602802008020681a028220087a0283e0080a008120480a088020a80a00822028460080a0487e0a8121f802028220283e088b60282202822080320287e1f4d900401024010040506c0300413014010040504403004150040100401010b500c05004030042512c0100c0100c0100c0027c010040509403004030040300401059fe8020016a008020880a0c802028020880a0c802098020015c5580a088021e80a0080a0080a0080a088020a8222f80a00822028221184a0080a088105980a0080a0080a0880a08802098260283e0f4d900c3d00c1300c1500c13038b100c1300413044030540300c030040304c01044030041300c1300c022b0a90040300403004030040304c0109c0300403004030041304a12 = true := by decide +kernel
theorem c40 : R 40 4 0x2008006080200822028320080a008260880a0c802008005f17a028220087a028020280202802028220082a028020880a11802028220082a02802028020282202822088be028220283e088b60283e0f4ed12c050040d040bf024071b40d0340d030b9034070342b01c0d01401034110340d01c0d034290340d0340701c0d0141103401054070141f0340105405034010540d01c0d0ac0701a3a802048220017a0480e148020081a02836068020981a02836038020b80a0081a0681a0680e0381a0680e0681a1481a0681a0380e0680e068560380ceb401004010040500405044002ec0500405004010040c2e40d0140105c4701427004050040504401054050041b01419004050440c2dc0507c01014010141b0141f0445b014110141f06c6f0141f07a6c = true := by decide +kernel
theorem c44 : R 44 4 0x20280a0781e0780a0780a1381e0284607846028420681a0780a078560281e0281e09808618121f80a0487e0287e078121181e118440981e0781e1181e0981e118463880a088220289e1f81e0981e114ed00401004010440700c0b00c01014070141f00c0b00c010ac010040700c010a40b0142100c0d0240500c01054070141f00c0105c0b0142100c010540101c0d01c010001101c0101c0105a4e80e0187e0180e01806058060387e018060182a0380e0b8060482a038020180605806018560381a018160187a018061e80601816018520080e01816018120189201804078051340100409004010141b00c0104c070141f01c0105c050040100401004043040301c0507c030044b0040301c070040301c03004290140100c0701c0101c0105c0701a08 = true := by decide +kernel
theorem c48 : R 48 4 0x80e0080e008086481a038020283600816038020282203802028360581e1b80e068086380e0380a0380a0380a0380e0f80a028360580e0380ce1401004010040f014050040507c0105c050840105c010041b01401014010141f0043d068c501421064630043d0140d014010141f0043d014210041503c0103c2b0041f0143703c430141b068970141f0141b0141f06c6eaca01806018060182a1e18a018260081e0080600806018060187a2396a018260681a0080600806c98060a8060a8120a8060082a018020a89e0082a088be0182a0082a08812278060082a0482a008020a82ab0515004010440101c0302c03004010240d014010040507c07004170040504407004170340101c0105c010141101c0100c010a401010c300c0700c0b034010001501c0101c0105a26 = true := by decide +kernel
theorem c52 : R 52 4 0x20084e088e200842008020280202802028030180a0083606892008420286a0084e02822098186681a02802028220084e0280202802028022480a0680a0d8340f80a0280a0d8021e8792240101c0102c01034010040701c0105c0b0143701c07004050a40b03c370040d00c0701c031540b01c3701c050141b01c0507c0702c070142b01c0507c0502c05010ca84a0080200802048020283e0082e028020980a00826008020681a0283e0082e021960080a0086e048120283e11a260082e02802028020a822148121f82a2d8021f80a0082a0282a0482a0283e028220f8b60288e1080a088200c80968401004010040900405004050fc0104c0513c0104c010040d0340500404324010ac05284010ac0900405004050fc01054110a40513c2336c0105405004050fc091240913c0105405044102640507c050440507c1116aa8 = true := by decide +kernel
theorem c56 : R 56 4 0x8120281e0280a078320580a1080a078460580a1081e0280a0280a0780a078c20080a0080a1280a25816008060080a0580a0580a0204e0280a028080580a0080214411014190140f0142303c490140f1240509c0f01422340cf03c0503c0503c13010d303c0503c0503c0503c230144f03c0903c230882503c0f04c0f08c231c40f03c230142709c050441103c1303c229b22581e0281a118c2141a21281a0681a068160686e06806068186681a06816068160681e0680a088160786a0680a08806078260680a0881e0680a0881a060460681a068180481a0681a1449d0140908c051842833c250340d03c190140d03c1902c050840d03c2302c050840f0340d0340b034030340d02c0d02c0d030210340d0340c01c0d0340d0a1ea = true := by decide +kernel
theorem c60 : R 60 4 0x802001be008020880a0c802028020283200826008006d1b202802028220087a0280204802028220080a088460280202822041ba0280202822028220280a08802098250944b014010341036c29105770340d0340d0340c35c0d0340d0359302401034110340d034370340d0340d0140d00415034050440d00415034050440d004150340c2740d0340d035608ea00812088006c85220aee008020680a0d8020680a0d81a008260680a0881a0087a0681a0681a0681a0681a0681a1b81a0681a0681a061360681a0681ab03d50040100401014010140101411004290140100401030d7034050040504c010f40d0040506c01014270d405004050440c354050040506c05044050141b0043d0f1fe = true := by decide +kernel
theorem c64 : R 64 4 0x806018260180e0b8060182e038060382e0180e0180203806058060182e01806018020180601806098060780600806018007080601806018160139902409034078140a3840d0340d0340d0ac0d0340d035cb0340c3340d01c0d02c0d03407034010540b014210340d0303101c0d01c0d0a9ae802008020084e0280202802028020980a108020b8020084e0681a028020283e0080a108020b80a1180202802028020a822ce80a10846648020b812008120087e0289e0487e028220805e0280a1080a0f8222d8020b82d594010040900405004010141b00c0104c010141100c010540100401004050040437c03004030057712c0100c0100c01004050840100c0100c010009f004010040158208 = true := by decide +kernel
theorem c68 : R 68 4 0x81a03962258064081a0381a061ae068060687a0681a0381a0681a0581a0381a058420680a138060186a0681a0614a0381a06816069ce0681a153990040506c01004063940b09401034270340d034070340b03401004070340c3540b034370340d0141b0040d0141b01c010fc0d0144f01c0105c050340431c07034070142b0340c28c0703407034e69b20080a008120880e078160781a068020181a051c6038120381215802028020482204812048520481212812038120082a0580a27812028020380a1f8120082a0580a108120087e048105080e0480e0487d4040701c0701c0701c0701c0701c0b01c0701c0638c0701c1f01c0307c3501c0701c0701c0707c0304c0701c0701c0700c0b01c1f01c0301c1f00417059e0 = true := by decide +kernel
theorem c72 : R 72 4 0x81a2580e588165881a0381a068520581a1b81a0681a0680e038160381a0181a0284e0381a01842058022881a068185c80e0680e068560381a1580e0580e06854ff4010141b004070a40b09401034270340d0340d01c0702c070040101c0d0342902c0d0dc0d0340506c010340506c07004170340504407004170340501c0702c070340c2dc07034070342a93a03802038007380e0080a0d80e0081600802028020283e018020096201806008060082602800728020080201804b4401004010040500405004070141f00c0104c0b0142100c0105c010040501c0507c0302c030042512c0700c0b00c0700c010a40b0142100c0101c0101c01000a701c0101c0105a30 = true := by decide +kernel
theorem c76 : R 76 4 0x2008020080077802028020283e00852028420084a008020695e0680a0080a158020b80a1b8020b80a0680a0080a0f8021e8361480a10832318021e80a0680a1581a1581a1b8021580a0d8341d80a0f80a0d80a0f836375643b4083ac0101c290040d0340506c0103407004170340d01c0701c070340d0a40b0343701c0701c0d0303d01c0d01c065f2008020080074802028020283e0085202802008020695e0680a0080a0f8020b80a0082e0281a028020283e0082a0d8be028420c8c60080a0080a1f81a1581a00856028360d0760283e0280a0d8020b82d40401004010040500405004070141f01c0105c0b0142101c0105c010040501c0507c0302c030042512c0301c0702c0701c030042902c05084030040701c0b01c01000bb01c0101c0105a44 = true := by decide +kernel
theorem c80 : R 80 4 0x1ea0081a058020384a00802018020185212152731410140b02c050140b0140b014010a0ce1040b03428282008020680e00852058020080600806148481f9fc500f3020f1004070a40b094010340d0141b01c0d0ac0d0342f01c0105c0d0340701c0b01c070340d0a40b034370340701c0b01c0d0303d01c0d01c0d0a9e0 = true := by decide +kernel
theorem c84 : R 84 4 0x80a03848771d20380a039a07e8520580c7d816060920316903c003e40701c0b01c010a40b0040101c0101c2902c0702847018d280a148160280a0080a0380a038520517a0380e068167f1690140700c0501407014010140a3640d090f62ac0b090aa = true := by decide +kernel
theorem c88 : R 88 4 0x200802008020281e028020283e0082602842008260080206812028020283e0082e028420082e02802028020283e0082a0885202842119920082a048020487e0087e0289e0487e02822080a20283e028220283e088b5544010a40b0040101c0101ce3034070340a40c290284f018b4802002020380e0580e0080e128020080e0080e148142680c5f4010040d0a0ff0240101c250040101c0101c290284b018b4 = true := by decide +kernel
theorem c92 : R 92 4 0x22580e368020181a0a80aa480e0381a1581a0681a0281a0c8020381a1581a048060682a0281a068520380e0681a0385602816028020081a0189e028022381a0620a068182c8091840300c0300c0305c0304c0100c0100c0111c030d40300c0305c0305c0d0340100c0111c030f40305c1516c030540900c0100c0111c0313c150a4090fc030fc010440313c172540111c2100403004150243d004150505700446b1a0080e14816121e47680e0080e038520584a148142a80c5a40100409030f100409030eb01c0105c090141101c090fc070a40b094090240701c0b01c07024090a40b0244f0240701c0b01c090205301c0901c090f9e0 = true := by decide +kernel
theorem c96 : R 96 4 0x802008020080a0080a0080a0f8020980a10802098020081a0680a0080a0f8021580a10802158120080a0080a0f8020a8221480a10846648020a80a0080a1f8021580a278021580a088202f80a0f80a0880a0f8222d55112c0100c0d054074140b4140d0340d01c0d0ac0702c070342b004030341501c0d0342902c0d0dc0d0340c42c07034070342b01c0702c0701c0105c0d00c4f02c011440d00c4e8c22580e36802078188480aa480e068560381a0681a02802068360381a06852008060682a0281a0c81a0380e068188380e028160280a0681a0189e028022381a0620a0680a068351840300c0300c0305c0304c0103c0100c0111c030d40300c0305c473f40305c0d03401084030044700c37054f100c1700c1505429004030040300447044dd00c4f0243f00c3f004150445f00c17004470840900c010540906c010540111c15262f8 = true := by decide +kernel
theorem c100 : R 100 4 0x8188780a0081a05802038da58a1e00852128060080600804569cc6940502c0b02c0a434050a0d10040b00403004050006502c0d1b0c88120680a0080ee680236816581c200852128060080600804319fc6944b014010341101c6d02c6d0340d034070342b01c0b01c0d0ac070340d0a40b034370340701c0b01c0503401054070141f034010540b01421034010540d0306101c0d01c0d0aa30 = true := by decide +kernel
theorem c104 : R 104 4 0x896038da058da0681a0680e06856038160381a158120081a0880e0681a148160686e0680e038160380a068020a80e0283e06810848160489e068020a81a060da0381a0381a15461004010040102401014010141f004130142100413004010340d014010141f0042b014210042b02401014010141f00415044290142108cc900415014010143f0242b0244f0042b014110406b0141f014110141f0445aaa2bf80a588160680e0380a148160080a0080e008160017e0380e068167f1cd5fc0501c0301c0d02c0436c0d0940101c010140900c002bc0b1b0d2 = true := by decide +kernel
theorem c108 : R 108 4 0x202802068d88a8120080e3680e03802148160180e01816010ea031a501407094d12bc07019130142902c0701c05024064440b0340101c0102c001cc064120480e0381603896008da0580e03802148160180e07816010e2031a512c071b40b1b44b014071b40b1b40701c010a40b00c0703c0b0086f018e6 = true := by decide +kernel
theorem c112 : R 112 4 0x802008220081200806008260080a108060080200802028020283ee6802018020180201803038020284a018020180201802000fa00802008027f399014010241101c0f02c0f0340d0040701c0b01c01014050040904407024090a40b024370240701c0b01c05004070141f024010540b0142102401054090207b01c0901c090fa26802368167180e0381e028020680e068148b802148160180e01816010f2031e101c0702c07004071b40701c0b01c010a40b00c0700c0b00877018d2 = true := by decide +kernel
theorem c116 : R 116 4 0x20281a0380e0283e0181e09816bf80e0380a0181602802021be0280a0784a0080e0323a01816028085a80e0280a0580a1080200848d211d024010341b004050340703c090fc0b034370391b000f701c0702c070040101c09020dd02c0913c090140101c050fc070043f02c0513c0700417014070141f01c0b01c050fc09020b301c0901c090fa8081a0081202802048220680e0685607816078121221e022307380e0480e0280a008120880e04812148160489e0480e048021f8160289e0480a0080e0287e048020a81602842048021f8120416203812038121f5290040104401004010040501c0507c0302c030041700401024010140101c0507c070041702c0508407004164340701c0105c0b0142101c0100c010a401010d300c0701c0b01c010007f01c0101c0105a76 = true := by decide +kernel
theorem c120 : R 120 4 0x8061e806018060182e1e8de018260081e0a8020d8060088e0182a018060182e0182c881f60080600806288060b8060a82a148020180201802088060487e0187e0082a088be0182e0088e10812018020a812008022382a4c5790040100401004110040501c030042902c05084023e40501c0507c0702c070050f004010340f014030041301c0507c030041302c05084030041301c030042902c050840301c0702c0700400224070040700416a520080208802008120380e0082e0580a0880e008020280e0292e03816038020b8960380e0580e03806008520580a128060380e0580e008004380e0080e0082cfa4050340301c070141f02c0f0d4075fc0501c0702c0701c010142902c0f0d4010040701c0b01c05010c101c0501c0507c070141f0140b014053f9cc = true := by decide +kernel
theorem c124 : R 124 4 0x81a0081202802048220680e06856078160781212202068020380e0580e0280204822038120485205812278120280e0287e03816038020a80a0080e0283e048020a81602842048020a8120412203812038121f5290041b0040104401014010440506401014190041301421004170445b00400450ff01401014010142100417014010440500405004150459d0142108cc9004170140101401014210043f014110408f014050840507c1116c0104c12b420080208802008020080a0380a0f806058060084a008020481a028020380a0f80e0082e0580a1080e0082e5780e038160380e0180214816028420180e03816038020011a03802038020b49d0041b004010040500411014190040507c191a40104c050840104c1160401001123f4050040507c0105c050840105c05004050040504401054110a4050442247c0105409004090fc010fc0513c090fc050441022c0507c050440507c1116aee = true := by decide +kernel
theorem c128 : R 128 4 0x80601806018060a8060981201802018020180601804918061e81a0680201802012420182a0a8be0182a04812008060a802088060082a08a3e008120a8122487e0082a0a4390040f0440103c0f03c0901c0503c2902c0913c050040d004010140101c050fc070041702c0513c070041703c0701c0b01c0f01c0f03c2902c0f0d40f01c0703c4302c0f0d40703c0e2540703c0703c42a020182e098b60182601806098060182600822018020180209806098060b8060b8060982e2d806098021f8060b802088061082e4f80209842018048b206008060082a0180201802018020980609802018020186a00826005650040701c0b01c01004070944b0042902c0701c0700c0b00893018d2 = true := by decide +kernel
theorem c132 : R 132 4 0x82097846138461384613846138e0962560c84e1183611836118221182211892118e238846088bc9b401004010040900405004050440104c104a405004010040d0340500405044010f40500409024050440104405044010541117c0508c010244913c090fc010141513c05044010523080601806018060a8789380609802078020180201806018061e88e5a8060981a068020186a008060182a0182a00806008060a802088060082a089b604892278020482a0082a0a46100401004010140f014010140104c050440104c010040d034050040504401014110012501401014010440508c0101411004150243f004091243f01415054050440105212 = true := by decide +kernel
theorem c136 : R 136 4 0x200802008020280202802028020282200826088be008020681a02826008021e82202802028020880a11802028220082a02802028220080a088122480a2388e02822008250e40304c1517c030540300c0300c0100c0100c010093900c3d0545f00c130344900c3d0043d06c6f00c03031370340100c130043d0440100c0100c3d0041b00c0100c01009210045114244806018060a80609806018260080600806008060187a01826018060981a0680201802018020a8222f8060a802088060a8120a822008060a802088060480600812008a22843905135054130441304413044130f4124c93106c130443d124150445f1c5cf04415044150445f17936 = true := by decide +kernel
theorem c140 : R 140 4 0x2f8bd8f2062f0bb2ea06820b9824b82dcb62d4b42ce0681a069c6a68189f81a068189b81a0681a0881a0a2c8b181a062660625a0681a0681a0681a08818b0828af81a08818ae828ad81a1b86d311590495655409051525440c5394c529485194450c0d0540d04c0d06c0d04c0d0bc110bc0d0f40d0340d38d4d0340d0340d0340d0340c4c40c4ac0d0340d0340d034370da1c802008020080a0080a0080a08800a080a00802008189f81a0087a1080a0980202802028020d80a088020a8362f80a0c80202802028220627a028020288e1080a088021e43900c1300c1300c0300c0300403004030040300c1500c130393b00c1300413044e700c030340d0043d0840100c13004030041300c130042700c0100c35004030045114212 = true := by decide +kernel
theorem c144 : R 144 4 0x20187a018260182a018260730a0182600826089320182a01806018020182600826088020182601804b528e008060080600806008060980213806008060080600826094250041b004010040500411014190040104c11004005a1450140101401014110018301401014010440508c010141100415014010140101411004150144711c050440104a128060a8060a8060982a2f806098020880609802098222d8060130201806098020880600806098020982201804b328600806008049c80201802018260084e018020180209806008260948900c1300c1300c0300c030040300403004030397f00c130041100c130041100c1300c1311c0d0340100c0100c0100c130040304c0109c03004030040300451141fe = true := by decide +kernel
theorem c148 : R 148 4 0x20182a01826008220182600826088be0182600822018260182a018060982a0080609802088060080609806012f0a78020180201802018260080609802138060080600806008a2284750041b004010040f04c11014190040500411004005d94d014110019101401014010140101411004150418f014010440508c010240101409014110041501411004150142108226804c68060a8060a806098020880609802088060980601316018060981e0982200806098020880601804ba2960080600806078060080609802138060081e07806008a228439004006240100411014190040104c1101419004010016c5240500405044010f40500405004050440104405044010541117c0508c010140101411021870140101447084050440104a3a = true := by decide +kernel
theorem c152 : R 152 4 0x20080200802048020280202822008260833a02802098020081a0680a0080a088021e80a3d80204812028020880a088020a8222f80a1180202812278121f8020a80a0a89e0082a0a47500c0300c0300c150f19b00c130040f004030040300c0300c3d11cb500c130340d00403004031ec03054030540100c0100c150041100c010440305401054110244f00c010540905401054149620182a0a8060182a00836018020182a0083601806012f8a980201802018060a806098020881ccc8020880609802088061a824cb802018020182a00822018020180201802288a118403054030499464c030540106c0304c0104403054030541500c030040262c006240300402604030097b1e151004030040300403004024d4004bc030040300403004511421c = true := by decide +kernel
theorem c156 : R 156 4 0x20081208800d735a1784a00802028020680a0d81a008260680a0881a0087a0681a0681a0681a0681a06818cf81a0684a0681a0681a0681a0686ce640100401004050040500405044006ac05004010040c6a40d014010840504c010f405004050041b014110041506c5f0141900405004050440c69c050bc0101447084010f43c89a01826018260180601806008060080600806108060a8060981cd280609802088060980209822018060681a0084201802098060980201802018260084e01802018020185e008a228475051a3054130441304413044130f4126819f06c130443d124150441517c1117c7104415044150445f1794a = true := by decide +kernel
theorem c160 : R 160 4 0x802008120080a0080202836018020980202822018020a8020080202802023720180201802128f200806008060080201800d18020284a018020180201802008a0ff401001b900401044050640101401044050640104c01001b26bc0500405044010f40500405004050041101411004150445f014230040500405044086dc050040511c210041304a308061e806098060a8060981cda806098020880609802098220182a0180601802018260082201802098060980601360d680201802018f600806008060980213806008060082601802098252747901401034106c9b10bc250340d0340d031a90340d0340d1ec050040d0440d0340d031a10340d0940d0340d0340d0140d00415034050440d00415034050440d004150340d0da30 = true := by decide +kernel
theorem c164 : R 164 4 0x20180601806028020080600806018060a802018020182a008060a80204802018020180a0180a018661c83612836178320e8344b8349335d00c0300c0303c03004030040300c0302409004030040303c030040304c0100c130040f0040f0460d0cc390460b126090401d0419c692018020481601816008020080e0480e008020a80a1680a1c80a1281a0e8080d80a1780a3d24500c0300c0301401004030040300c030540100c0100c1500403054010240100c0100c0500c0500c330e41b0941b0bc190741a05c1a669ae = true := by decide +kernel
theorem c168 : R 168 4 0xe080201812098120481204812078060482604802048061a802048061aa021681a8a818de81a7481a8081815818d02e500c0f04c0300c0300403024010540302409024094042d034e903439031bb034e9030290319e4b20837e1184e1184e1184e1184cde3760c84e0c84e118361182211822118921184638846388e09640300c0300c0f00c0100c0100c0300c090240100c0100c0f00c0100c130040304c0103c0103c11384330e4112844929410264104a1a4 = true := by decide +kernel
theorem c172 : R 172 4 0x392008060482604812048120481e0181209802048061a802048061a8821681a2b818e281a1d81a208184e818992d100c0f04c0300c0300403024010540302409024410b40d0ec0d0e40c70c0d0ec0c26c0c4c122820e384613846138461384613388e183213832138460d846088460884624846388e2118e238b9c9b40300c0f00c0100c0100c0300c0300c01001c100c014540140401454006fce93a4000b4006892c = true := by decide +kernel
theorem c176 : R 176 4 0x810e58120481204812048120480e0b812038120088e1885a0684a0683a0685e0606e063520685c9b4030041500c0300c0911c09024090240300c090240100c090041500c01024010c42d03439034250341d0341d03035031a661a018020181e0980a04812018160480e018020181e0981e07806078061a802078061a802078061a8121681a1981212812558123d81019810d238500c0303c03004030040300c0300c03004007240115c011040115c0071c3b0ec0027c004d122 = true := by decide +kernel
theorem c180 : R 180 4 0x810e6812048120481204812058a204802238120582e048621681a1281a0e81a178185281a3b8189f28100c010540300c0302447024090240500c0302409004030240105403004010c42d03439034250341d0341d030a30313c5f2018020181e09812048060580e018020181e0981e0781e0780601802078061a802018121681a1981212812558123d810508109d33500c0300c0300403004030040300c030040072c0b00c0300c010c4010c4010e4010941d074000e4006a94a = true := by decide +kernel
theorem c184 : R 184 4 0x80601806013ae01802018020180601810e7812008060080600812008060a8020182a00812008121885a0d8720d84a0e83a0d0760d3a8d740e74c090240902409024090c42d0341d03433034250342f0354b034e239a0781ce8812048120439e0481204812048f61681a1981a9681a0e81a3d81a5781aa621d00c0300c0300403004030040300c03004007340300c010c4010c4010e4010941d0740029c0050136 = true := by decide +kernel
theorem c188 : R 188 4 0x3c601806018621883a1c84a35150a30f10040100403021e10b41d0e425070446bc2e230ef80601806188620e872128d4213583c1dd039db00c03024010240902409024310b40d0740d0e40d0940d0740c0f40c76104 = true := by decide +kernel
theorem c192 : R 192 4 0x8060181201806188620eb8e128382529c41400759d07a431074390941d0b8485307880a013ce018060e85a1986612838232944140100403004087942d074390941c2ac2e5208c = true := by decide +kernel
theorem c196 : R 196 4 0x2018060480607810ed8060781e0781e0483a1785e048720484a0483a040a6042ac8240300c0300c010140100c0100c0300c0903c0100c0100c0100c0100c130040304c0f00c0f00c110bc330e411094490741014410551a4806013a60485a0e8721784a0e09ca90f100c027ac0300c330c41d0cc250704c54082 = true := by decide +kernel
theorem c200 : R 200 4 0x20581605816058160180a0181605816058a205812048060b816058161a806058060586a07816078160a85a1e8660a84a0a3ea0e83a0a2bcdc1f300c05021f102409024090240302c090d409024090240902c430c42d0343303425031ef0341d0342f0305c57a0581605816058160180a0181605816058a205812048060b816058161a806058060586a078160182605886078160a85a1e8660a84a0a3da0e83a0a0b4f0402774310742f0e4250705456064 = true := by decide +kernel
theorem c204 : R 204 4 0x810ff802018060181605862188661283a170ccd81407f40100c0904c09024090240902401024030d401024030d4310b40d0cc0d0940d0740d0bc0c1840c5914a80601806018020180201802018060181204802018020181e01802018260080609802018020182216836cb8221283a0e8202f820b13487ec03014087e409024090240900c0b02435024090240b10c310b40d0cc0d0940c7dc0d0740d0bc0c5814a = true := by decide +kernel
theorem c208 : R 208 4 0x806018060181e0180201802018060181204802018020181e0180201826008060980207802078221686619822128920e82035820b734926c0102401024030040f00c2d0cc250742e2bc2e5b0aa81100802018060181605862188661283a17158b514126c01024010240300c0103c2d0cc250742e1a1b30b8aa = true := by decide +kernel
theorem c212 : R 212 4 0x800e8415048020081e01806188661283a1785c392ec5540e81c0300c050141d0b4330941d1e8705d08c409018020180a02862188661283a170dcb911880c09024090240f00c0904c09024010240e7e4010240e7c4310b40d0cc0d0940d0740d0bc0c1b40c5c14a = true := by decide +kernel
theorem c216 : R 216 4 0x2013a60280201812018160585a1985e1283a170f0be15500c0302c0b0cc310cc250742e1d97a1e2078120440e004064d934fe390e03f4f98661985e18afa4683a0e85e17896258f23c21d004030240300c0b02c310c5730941d0b8745e096 = true := by decide +kernel
theorem c220 : R 220 4 0x200812008024d80200802004220285a028660284a0e83a0210a023720285c7821103c030241500c010240f03a0f009e100c0303c0f0040300403004010242d0cc33024250241d0241d02083021b65ca04806078020181e09812043fe0041a008020181e0981e07806018020180201812188661c81212812358123d81040810da30d0040303c130240900c030040100c0f04c0f03c0100c0100c090c40d0cc090940921c091ec081ec085f94a = true := by decide +kernel
theorem c224 : R 224 4 0x201806098060181e0180601806008010380601802168020e802198021283a0e80043800c5245004090040126c01004010040085c010142d01433014250741d010b50142f011884110b81e018120a806008120781d0a804f28060181e078020180201802008121686619812128120e8120e81059810c32e50240303c0100c0f04c0902201002130040100c0f04c0f03c0300c0100c0100c090c4330e409094091ac091ec082c40861186 = true := by decide +kernel
theorem c228 : R 228 4 0x8120181e008060782604810f5812018020181e0981e078020080201802018121886619812128120e8121781048810c92f900c0304c0300c0300c010040300c0f0240100c0100a0b00c03004310043300433004250741d0008d001905520182a01806018020182600822018020880601805043d20080600806008060082601826008060981e0181e018228b8661c8210c83a0e82045820c73ad00c0300c0300c1300c0100c0279c010040300c090140100c0102c030840300c010b4010cc010bc010941d074002240063186 = true := by decide +kernel
theorem c232 : R 232 4 0x200802008020480202822008260280202802098020081a0680a088021e80a0080a1080204812028220082a028020880a11802028120a8121f8020b80a0880a08822028220082e0a80a2789d2c4030141300c050140503c05014030240300c0100c0100c0501405014050140f0b40f074330cc0f0940f0740e2540e6617c81605816058160580605806058160581605806058060981605816048120181601816018161080605826168250d87a1c8261283a0e826e437100c0300a0500c330bc330941d0b89265082 = true := by decide +kernel
theorem c236 : R 236 4 0x2008011380200822028320080a0082202832008260080112446028220087a028020280202802028220082a028020880a11802028220082a0280202802028220283e0880a088020982602842104c51e4050040d042250240b1b40d0340d0321f0340d02c070342b01401034110340d0340b034370340d0340b01c0d014110340105405034010540b01421034010540d01c0d0340d02c0a9120081208801118120584a008020680a0d81a00826028020680a0880e0082e0681a0681a0580e0681a068160686e0681a068160381a0381a0681a05814f0401004010040500405044008840500405004010040c87c0d0140111c0509c0105c050040504401054050041b01419004050440c87405004050dc010141b0141f044050440105c3d0142108258 = true := by decide +kernel
theorem c240 : R 240 4 0x23680201812098120481204812078060482604812008120186a008120186a049021681a8a8191581a7481a8081a2e81a1430d00c0f04c0300c030240105403004030240902409024094042d034e90343903229034e90345d034285020845a1184e1184e1184e1184d154520c84e0c84e11836118221182211892118e211846118e2118468929500401024010040506c03004130140102c05084070041700401004010122700c0502c03004251e40100c0b01c0100c0102c05084030040302c0700407004010040b02a12 = true := by decide +kernel
theorem c244 : R 244 4 0x2018060180600806008060080601806008011780e018060580218802188021c8021283a0e8005d801102950222f02409024090240b0240111c0900c510240302407024070c42d034250341d0342f034ef030b90321e552018020a806018122381204812038060181204802018120082a018161885a068720684a0683a0683a0616e06438b440300c0f00c0100c0100c0300c0300c010046d00c0300c014540140401454008b4e93a401174010a140 = true := by decide +kernel
theorem c248 : R 248 4 0x81205936058da198624683a1788a258f04149b004090040100c0300c090b4330941d0bc2e2fa242aa00802018020485a0e8721283a17179111048c4070240300c310c41d0e4251ac450a082 = true := by decide +kernel
theorem c252 : R 252 4 0x20280a0480a0780a0780a078460284e1146a0780a0681a0780a0780a07846028360780a0780a04822278120481e1181e07846078460781e1181e1184607846119910440300c0300c050040100c0100c0300c150141500c0105403004090040300403014030140300415004570e41a8cc1b104190ec1b1741a311b88020080208835198021380a0780a0080a0080a008020d84e388021381a0680a0080a008260280202822118e20082202846008220482a008120889e028120880a0880a0880a028220287e1f4b1004090040126c010040100c0101c01004050b4050cc050941d074050bc04304048990e = true := by decide +kernel
theorem c256 : R 256 4 0x80a028120281e0284e078460284e0780a0780a0681a0746e0281e1180a0d81e0281e028120882a078120a8120481e1181e0781e1181e1181e118463881e1181e1181e1f87d1340b00c0901c070040b00c0104c0b0240105c0100407014e101439014a1034a501445010c9014a04da0580e0582e05816058160580e008160185a018720184a018d60188a0218e019988240300c0300c0f00c0100c0100c0300c090240100c0100c0f00c0104c03004030040f00413004110b4570e4108d4491ac112f4110a1a4 = true := by decide +kernel
theorem c260 : R 260 4 0x80a0281e0281e0281e0281e0281e1180a1381a0681e0281e0281e0281e1180923812028120281224846078460781e078460784607846118e2078461181e1184689411022450241103c270242303c0903c0903c0903c25032430341b0340c9040d03c0d03c090323f02423024110242302411024090240904409124230244902409024490243f0fa268211e846138462f84e1184e1184d1d4720c84e0c84e11836248221182211892118e211846388e09b4030240300c03004010240b02c010041500401004050b4050e4048dc0d0ec05104052b4050a12c = true := by decide +kernel
theorem c264 : R 264 4 0x80a0281e0281e0281e0281e118092a81e028192981a0780a0284e1a81e0281e0281e0281e118192881e0681e0c81e07832078460781e0c81e1a886078320c49cff40109c0109c01004050040500405004050040e9340109c0509c231c40109c0508c0109c0d0340504c01014270d40500427014010140104c0503c0509c050140509c0509c2689a0280a0780a0780a0780a0780a078460284e118e20681a0780a0780a0284e1a81e0281e0281e0481e11812248463881e1181e0781e1181e1181e118463881e1a86a07846114951840109c111c401044010440101401014010140101401034490041b0141900427014190042703249034050040500427014270d40500405004050323f0141b014050141b0141b06a30 = true := by decide +kernel
theorem c268 : R 268 4 0x802088020880a118021380a118021380a11802138020053a028460080a0080a0084e0284e115093180a0080a0080a0080a0080a0080a0784a0284e0280a0284e0284e13438a6a9912a96a540d08a9309a90a3a8d0228aa2286a140c974af032590340c94c0d0340c9240d0340d0340d0340d08c0ca0c1117c0d08c0ca04109fc0d08c0c9f4489ec0c7140d0340c8ec0d0ac2a9b13c84d3b4ea04821394e1374d935811344cd324c6064c20c4be0684e068320684e0684606836064ba5781a0681a0681a0681a0681a0681a06482063860681a06472068561544d0140503c0503c0503c230125b03c0503c05032590340506c1303c0504c0f0140e8dc0503c230325703c0503c0d03c1903c0f03c1903c1903c2303c2303c1903c4310a12 = true := by decide +kernel
theorem c272 : R 272 4 0x2028095381e2480a0284e0981e0284607892025193581e0281e1180a0d81e0281e0281e0281e1180a0881e0281e0481e1181e0781e1181e1181e1181e1181e1181e218850e405012a503c490140f0140509c2303c490128a9a40f0140f0140f08c0506c0f0140f0140f0140f08c08a8c0f0240f08c0f03c2303c2303c0f08c0f08c2303c2308c2484a008360084e075420084e0284e118e20084e028460084e008220080a0084e028460080a1384602802135113380a0080a0080a0080a0080a0080a0780a1380a0280a1380a1384d184050640503c0508c0f1240503c490140509c22a1a6503c0503c0503c0503c230129f03c0503c0503c0903c230244903c2303c0f03c2303c2303c2308c7103c2308c0f08c2344a30 = true := by decide +kernel
theorem c276 : R 276 4 0x2008220880a0c80202802028020880a0c8014d4e60280202802028020880a1181d5980a118020984e5a80a118021380a118021380a0080a0080a0480a0880a0280a0880a0f83d182b0abc01044050640109c050640109c0508c01044010441101400aa404a9c01012a5004050029ca644a9c40500405004050040500405004049140471c05014048f40507c1e89a028320281e13846078920281e2480a0780a1152d3781e118095681e0281e0281e02812028120281e04846078460282207846028220784602822088be078460781e078460788621475002ab0041101423004270142300427014230042700400aa40f09c23014010140109c0508c00a526d014010140101401014010140f0140f0142701405014270144310a12 = true := by decide +kernel
theorem c280 : R 280 4 0x802048220058961882bd81a00836068021381a028360080a0081a02822068021e81a0681a0681a0681a0657a0681a0656a0681a0681a8381a0681a06af20681a0d411022c10241103c0908c0f09c48afc0903c0903c0903c0d032bd024490341b0340f0340f0240d02409024090440908c091240908c090440908c090440912449024490240902449024491224e80200802088355d8021380a0080a0080a0080a0082600836138e20084e0681a028020280202802ca80a08846388020880a0884604802048020282204822028220280a028220287e1f489042b908c2708c2708c2708c26adab5064270642708c1b08c1108c1108c4908c7108c231c47108c711c14a = true := by decide +kernel
theorem c284 : R 284 4 0x80213836388021381e135a9698021380a13846388021380a13846008220080a0084e028460080a118020284e0084d6458602802028020280202802028020281e8380a1380a0280a1380a1384d3140109c0100411002d101401014010140101401032c7034050040500427014230043d03449032cf014190041101419004110043d06c0500405004050340506c050140506c0507c1e8ea0084e0084e00802028020280202802028020759a0084e0284e118e20084e0284e1181a0680a0080a0080a138021380a0080a0080a07a0e0284e0280a0284e0284e1342512acab24050040d044415ec0d032c70340d0340d0340d0340d6540d03409034490040d0440d032b70340d034050340105405034010540d01411034091240d0340d035790340d0623a = true := by decide +kernel
theorem c288 : R 288 4 0x20181e0980601806048020a8060080604812048122085a06876068720656a06876065b20685096414b741504c1104c1104c1104c3d04adab641b04c110f4490541117c7104415044150445f0412c8020083600802138120080a0080a0080202822018020a80200802005ae008020280a0080600af6008022580201582008020257200802838020080200af2008022341100400b5c05064010140101401044050640104c010440106acab140500405004050040508c010440508c010440508c010440104c27014010140101409014110140501411014110423a = true := by decide +kernel
theorem c292 : R 292 4 0x20181e09812018120181204812cfb3e06956068720657a069c6068ba069c47840300c0300c0f0140100c0100c0300c1500403004030040303c1500c010540303c0303c0300415004570e41b1041aaec490ec1b1741b0a1b88060181e0180201802018060180601802005be018022b802208022b8015c8761d8016e80214258b7c0100c0904c09024090240903c03024130040900c350040900c35024410b40d15c0cadc0d0ec0d1040cb6c0d0a172 = true := by decide +kernel
theorem c296 : R 296 4 0x2018020a806018060488e048120480a0180604812048020a8060080600816048821681a1c8192881a1d81a1d81a2e8186a30d00c0100c0f04c050240900c0b01c0303c0303c1303c0f00c0100c0103c030d40f0242d034570224d024ab024ad024bd024286420781e018062b8822b5821d95a2e8503c40300c0300c0f04c03004030040300c0302409004030040303c0304c0104c03004030040f00413004113e45715c10afc492ac112f4110a1b8 = true := by decide +kernel
theorem c300 : R 300 4 0x81171812048120481204812058120088e048160b81204882168192c81a1d81a2081a2e81a2081a1428100c010540300c0911c09024090240300c09024090041500c0100c09004091042d03439032570343b0343b0345d034285f201806018060080600806008060180601802005c201806008820088200872004aa1d876008ba00850a0408b84090240902409024070240111c09024410b40c94c0d0ec0d1040d1740c35c0d10118 = true := by decide +kernel
theorem c304 : R 304 4 0x2018060180576806008060080601806045ca048020180201812048020a80600812008120082a00882168361c8352f8761d835758361435d03ae90240902409024090240967c2d0343b034570325d034410345d034e23c20781d7381204812045ca0481204812048125685a068ae0695e068760695a0697a0695c8c40300c0300c0100c0100c0100c0300c0300400b8c0b00c0300c0110401104010e40096c3b0ec01174010a154 = true := by decide +kernel
theorem c308 : R 308 4 0x20080200806168761c4d61d8ba208503c4010040100af70b43b0e2690ec5c364402097a806048060193a4e8761c4ce358ba14104bcc0ebc40300c09004090240902409024410b40d0ec0d0e40c9840d0ec0cbbc0d0a10e = true := by decide +kernel
theorem c312 : R 312 4 0x806018060185a1d871628821d8ba140f0bfc03022fd0240300c9d2743b0e2c30ec5d0a096801765cd7d9f21d87137876208ba140f101402be40300c3b0b45715a6d0ecbd0a082 = true := by decide +kernel
theorem c316 : R 316 4 0x2048060781178806048060781e0781e078121d882208121c8113b8121d8122e8121421d00c0300c0300405004030040300c030240f004030040303c1300c0104c0303c0303c030041300411104570e4109d4490ec11174110a1ae806015d20485a1d872204e61d8ba140f100c02c040300c571043b15a710ec5d0a082 = true := by decide +kernel
theorem c320 : R 320 4 0x183806058121a81204812048120481e058121a81201812058862085a068ae06506068ba068760688206850aa30500c05023030240902409024090240902c090d409024090240b10c410b40d15c0ca040d0a40d0ec0d1040d17168816058160581605806028060581610816058a205812048060b8160586a0586a078160186a0581e058061a816078160a85a1e8ae0a4fe0a8521d8760a8b8f5402bccf90ec410e2790ec5d0a064 = true := by decide +kernel
theorem c324 : R 324 4 0x811888020181201806058164e93a2b5121d8822e8505530f0040900c09024090240302413024090240900c21024410b40cb1c0d1040d0ec0d1040d1740d0a14061a0080604826048120481204812008120186a008120186a048821681a2b8198581a1d81a2081a2e81a142a900c0300c0300403004030040300c4700c090240100c0100c0f00c0104c03004030040300413004110b41b65c10c243b0ec11174110a1ae = true := by decide +kernel
theorem c328 : R 328 4 0x62604812048120481e0181209812008120186a0081207606048821681a2b8194881a1d81a2081a2e81a142a900c0300c0303c03004030040300c0302409004030040303c030041300c0100c0103c0104c010442d15c570428f1243b0445d044286924d802048020180201806168ad46876208ba208505049b004090040300c0103c2d15a8b0ec41170db100a0 = true := by decide +kernel
theorem c332 : R 332 4 0x8118e8120181201806058164e93a2b5921d8822e85055400b9b1ac64010040f00c033e456a5c3b10441174282aa0762e018060580a1d85a2b52a1d95a5e85046314c4c0100c0b0144110456a4c3b1045d0a08c = true := by decide +kernel
theorem c336 : R 336 4 0x8057480a008060480605816168ae205361d8822e8505540300c0b02c5710456a643b1045d0a0788120781204a618b801899364d6196f60d823922b8ae20882258961d876208822e8ba258949153100c0900c0100c0b02c2d15acb1043b1045d0a0a0 = true := by decide +kernel
theorem c340 : R 340 4 0x81204806078020181e09812046220063e078020181e0981e03802018020181e04ba22b87204542048d60495a0497a04850c340300c1300c0300c0f00c0100c0100c0300c0300c010030f00c03004410044100457002d10ec3b0045d0042857a0180a0a80601812098120481204806018120082a0180201812048122085a06872068760659e06876068ba06850b44030040303c13014090240300c0f03c0303c1303c03004030040303c090b40d15c08b34092ac092b4092f4090a168 = true := by decide +kernel
theorem c344 : R 344 4 0x80601826018060780601806018020062e018060085a00876008ae005521d876008ba00850914010240b0049b0040100403004010142d01457012a70ec3b0145d01441014283ea008120093600801918020080a1680a2b809528761d80a2e8086f80a201ccc8c0f00c09054030040903b2100af703c0303c0f00403004030040103c090b45715c08a8c090ec090ec092f40837172 = true := by decide +kernel
theorem c348 : R 348 4 0x8060a8060182a0180201826008220180208806018059464e0080600806078060980209806008060080600826008224e8ae1c8216995a568222e822143c100c0304c0300c0300c030040100c0303c090040300402c6c0300c03004f90045700457002ad0ec3b0045d004285a20182a018060a8060080609802088060082201806238058c5f60080600806078260180209806078060780600826008224e8ae1c821928761d8222e822143d500c0300c0300c1300c0100c02be4010040300c090140102c030840100c0300c010b40115c0110400aac3b0ec01174010a186 = true := by decide +kernel
theorem c352 : R 352 4 0x806018058a8062b8822b5621d8822e850414090240303c0100c0f04c09023010240303c0f00c0f04c0f00401004030040303c093e45715c08abc090ec0910409174090a1908060480601a62018060080201802168022b8016b802208761d8022e802141e1024090040303c130040303c1302408c72fd0232b03c0303c0f00c0f04c0f0040300403004030040303c097445715c08b54090ec092b4092f4090a1d6 = true := by decide +kernel
theorem c356 : R 356 4 0x8960665e0280206822058da0681a0681a0681a0580e068560681a0281a11802068220681a0381a0681a068160380a068020a80a068020a81602842068122481a0680e068560380d1d401024110040ccb40b0940d004110340109c0d0141b004050040d0141101c0105c0d0340d0340b01c0d0340d034070340d0340d02c070342b0340d01c0d0ac0701a0880200802088021380a0080a0080a0080a00826008360084e0681a0280202802028020b80a118020880a0884600822028421180208812008120080a108120880a0880a0280a0880a1f87d274030141300c050140503c0500c0900c03004030040301405014050140f0b40f0ec5715c0eacc0f0ec0f2f40f0a168 = true := by decide +kernel
theorem c360 : R 360 4 0x20a66e0a8260882608826088260a8259a6660d8260887a0882a0882a2f8223882a0882a0882a089320829500401044010042702401014010140102c0508407004170040100401004050140b00c01094010044b02c07014010140101c05004030040b01c01004070041701c06822008220084e028460084e028460084e0284e118021380a108460084e008220080a0084e028460080a11802028420084d9765a02802028020280202802028020281e2180a1380a0280a1380a0f83d3640109c0109c01004050040500405004050040ecc40109c0508c0109c0507c23004270142108c0109c0d0340500405004050840109c05004050040503c430142701405014270141f07a44 = true := by decide +kernel
theorem c364 : R 364 4 0x201806038060193a4e83a1c65a0e88a1410500c0303c03004030040300c0300c010046d00c0300c010cc010c4010cc010941d07400cdc010a1368da00806048260481204812008060482604812008120186a008120186a049021681a1981a1281a0e81a178199a81a142f900c0f04c0300c030240105403004030240902409024310b40d0740d0e40d0940d0740cccc0d0a136 = true := by decide +kernel
theorem c368 : R 368 4 0x8020181e0980a048120180e078060782607802018020181e0485a068ae046620495604882048ba04850a540701c6d0cc3112c8d0742f1144a1ba0380201806018160593a4e8659783a1788a1412cce40701c070240300c310c41d0e425074450a096 = true := by decide +kernel
theorem c372 : R 372 4 0x200816408020780e0567618872128d63d8887385c5040701c0702c0701c0702c06b8407001cd02c7702c3102c8d02c1d02c2f02c4512c604399d80e038120380601806188621c84a0e83a221c85040701c0701c0701c0702c0702c0b01c0b0b40b7140b2ac0b1ec0b24c0a38c031d904 = true := by decide +kernel
theorem c376 : R 376 4 0x20380e036820380e0387e0380e058da0380e0380e1f80e03816045ca0380e0580e0380e1f816048220439e038f61686e9686e0e86e3d86eea95e4b3accfc091b40902c090240701c090240902409021cf1ec2d0352d034ab0347b03493034af035d24b20380e038160380e03816035c60380e0045e059de058620591a0583a0585e0588a258c08c33d01c0900c0300c310c4390941d074450a08c = true := by decide +kernel
theorem c380 : R 380 4 0x80e0380e0180e038060082a038020180601802058da018060086200862008720084a0e8d60088a00850a5401004010034300405004050040508401094010040d74c0d014010140105c050840105c05034050040507c0106c05084193240105405004050342b0344f004170141b0140506c0507c1b16c05084209da0380e039620380e0380d7480e013a60585a0583a0585e0584a0585e0588a718c08240701c0701c0b01c06d033f01c06b9c0701c007440b0c40b0740b58c0b0bc0b0bc0b114d11812c = true := by decide +kernel
theorem c384 : R 384 4 0x69a0381201806188620e872128d6228504140303c1300c0300c090041500c0100c090240902409024094042d0343b034390334b0343b035c303428529a4811a38020584a0081a0680a0d8020280e0682e0681a0881a0680e0580e0381a0581a1b81a038160381a0680e0685605814c840acfb450040302b3a75c310e4251ac2f110e8d08a0 = true := by decide +kernel
theorem c388 : R 388 4 0x80e0380e0180e038060082a038060180201816368060180218802188021c8021283a35801a9802142811445114450d545111b5311c51144510ddd50dc3d14447144210dc470f2eb11c510f4370f45111cf10694a816018060569a013ba1885e1c84a35888766904b35102b4f0240901c0b01c0b0240b00c0904c0702c0702409021db01c2f0bc0d0e40d0940d1ac0d1140c3ac0cd1968 = true := by decide +kernel
theorem c392 : R 392 4 0x20380e0380e0380e0380e056ca0380e0387e1f80e0380e0580e0380e0380e058117880e0381603810ed80e1785e1b8721b84a1b83a1b6b8788c0e636301c08d84310c41d0e4251ab5b0a078815af89dae81628816058160581605805ad80605816288161b81a0d8161b8061b87a4c816058161b86e01816018160581601819778060580605806058061b818ff40701c0701c0b01c06d040701c0701c06d62ed01c0702b5675c0b0c40b0e40b0940b0740b0bc0ad50ef18154 = true := by decide +kernel
theorem c396 : R 396 4 0x1b6806589c252872509425288a140dd01c052c36b00ce1384a50e4a1294930a0826d2008027094a1c9425288a508503740701c0701c0701c0701c0ad840701c0701c0701c0701c0ad9c0701af27740b0c40b0bc0b0e40b0940b0740ad78f31817c = true := by decide +kernel
theorem c400 : R 400 4 0x80da782e016d9b56d20580e0380e0180e036ea0082a0380201962365e8f1862186e5b88661c84a1283a3588a221ea142f8dbc0300c030c431074390946b33c281e20181e0980601806048020a8060080604812048121885a0683a068720684a0683a0699e068509634f01c0ed85d70742f0e4251ac450a078 = true := by decide +kernel
theorem c404 : R 404 4 0x80e0380e0380e039620380e0b8020380e0380d7c80cf381616816198163d816128160e816491f24b28101c0701c0701c0701c0705c0701c170040701af67940b0b40b0740b0e40b0940b0740b110f7181366de0180618861bc872128d6228503734f01b6302431073770e4251ac450a078 = true := by decide +kernel
theorem c408 : R 408 4 0x1a780e076c9a86fe0e85e1c84a3588a1410501c0701c0701c0702c0701c170040701c06c01eb02c3102c1d02c3302c2502c2f02c44404604b20380e0b80e0380e038160380e0380dac80da280e0380d7d3d205a2e0583a05872056fa0583a058887e8c0aa40301b3b01b5700afb02431074390937b1ac443e8a0 = true := by decide +kernel
theorem c412 : R 412 4 0x20581605816058160180a01816058420581628816048120182e0581e058061a816078160186a0581e0582a1687a2b829c382a148761d82a2e38502c0b02c0b02c0b00c0500c0b02c0b02c5102c090240305c0b02c0b0d40302c0302c3503c0b03c0b0542d0f43305425053830741d053846e201806018060182e018260081e008060088e0186a018060182e238de018560681a0084201802238061b82a788060b8060a82a148020180201802238226e806278121f806158020a821c18060b812018020a8120d8020a8022382a4c5b501c02d34070236700c30e041d0e4251ac450a096 = true := by decide +kernel
theorem c416 : R 416 4 0x72e0180a0472a0481204812048120481204816218821681a2b819c981a1481a1d81a2081a2e258e440301408e3c09024090240900c0b02435024090240b10c310b40d0cc0d0940ce240d0740d0bc0ce314a896038da0081e0671602a920381a1580e0681a0680a0081a0d80e0681a148020181a0a80a068320680e0381a067120380a0281a068062781a0620a0680a06834ff401004010040503c050040507c0104c050840104c010040d0340504c010141f0d4010ac050840105c1101401014010141f00415044290142108cc900415024010243f0042b014210243f01411041f50141f014110141f0445b0141f07ae4 = true := by decide +kernel
theorem c420 : R 420 4 0x73a00806048260481204812008060482604812008120186a008120186a048121885a068660684a0683a0685e067360620cc344b0140f0339901c6d02c6d0340d034070342b01c0b01c0d0ac050040d044070340d0a40b034370340701c0b01c0d03401054070341f034010540d034150340c7dc07034070342b01c0693a028020280a0080600809cb801c88020180a1980a1880a468963080a0e80a1780a2221d00c0300c0300405004030040300c030041100c0100c4f0041f00c0103b9500403004030040303b8f00c0100c110b41b0cc110938b1841107411111d6 = true := by decide +kernel
theorem c424 : R 424 4 0x80e038160380e0380e0580d8374201816198161881646816228160e8161789630208e840100c0904c09024090240100c0904c0902401024030d401024030d4310b40d0cc0d0940d0740d0bc0c42c0ce797280e0280e0261982738fd8661891a2583a1788a2514101c030040501c0107c070240b0040700c0700c0f04c0103c0ec0c0701c0f0041301c0100c0f039f9004090b40d0cc0909408e64092ac0911408421d6 = true := by decide +kernel
theorem c428 : R 428 4 0x80e038160380e0580d8980e0040605866058620591a0583a0585e0588a258c07d40701c0701c0701c0b01c0701c8101c0701b1101c0705c07004028040b0c40b0cc0b0940b1fc0b0bc0b1110f259688da00806048260481204812008060482604802048061a802048061a8124085a068660684a0683a0685e0699e06850b940701c0b01c0701c0702b0d01c007f40b0cc0b0c40b2340b0740b0bc0b1144b18104 = true := by decide +kernel
theorem c432 : R 432 4 0x80e0380e0380e0382e038160380e038160380e0382d8c80e0580e0380e2a816008062841205a2e058660574a0583a0585e05888898c0d740700c06c640301c0700c0902c0b0c433093a30742f111102fa0380e038160362e0380103816198160e816468160e8163d816498964b1cd01c0702c0701c0701c0b01b1501c008140b0cc0b0c40b2340b0740b0bc0b1144b1810e = true := by decide +kernel
theorem c436 : R 436 4 0x8060181e018020180201806018060081636806018021980218802198021283a0e802678021425900c0700c0300c0301c032c401004050040b02c0300c01384010cc0128401284a529401114010a1368160380e058120580e0580a038120580616806468060e806178062281a308063b20901c0701c0701c0702c0701c0b01b1b01c0082c0b0c40b0cc0b4b40b0740b0bc0b114af18122 = true := by decide +kernel
theorem c440 : R 440 4 0x69a0380dd3806018061886219866128d6228504b40701c1701c0701c0702c0701c0701c1701c0701c1701c0101c0701b1e84c0b0c40b0cc0b0cc0b0940b0740b111192597c8120181e00806078260481636801d380200806078260780601802018020181e04862198720484a048d6048f60499e04850c340501c4301c0501407014030040b01405014050140f3840f294330e40f2840f2940f24c0f0a12c = true := by decide +kernel
theorem c444 : R 444 4 0x80e0380e0f80e0380e0380e0380d9180e0580e0542e0585a058660584a0583a0583a058888e8c09b40701c0701c0701c1701c0701c0701c0b01c0701c16c840701c0705c0701c071540b004031421502c2d02c3302c2502c2f02c1d02c4446c60709a680e0381201806018621883a1c84a0e88a1412d01c0300c6d01c0701b4d00c310e42f0946b1ec450a0aa = true := by decide +kernel
theorem c448 : R 448 4 0x2008020080202802028020283e0080a10802098020081a0680a0080a0f802028420082e02802028020283e00822028420082a02802028021f80a108021f80a0880a028220283e088b60283e0f4c50846308435084c90d4db0841317c2704c20e937d0d42104c2104c2113c210544f04c2108a190d4130d42308ba85a200836008020080a07822028320080a0f8320080a108020982200801d16f602802028020b80a108020b80a0080a0080a0082202842119920082a048020483e0080a108121f80a0880a0f80a0880a0f8222d80a0f83d5440b01c0b02c0b02c0b02c0102c0701c0102c030b4030cc03094032ac031140525c031e918 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))) (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (cs c52))))) (appendSafe (appendSafe (appendSafe (cs c56) (appendSafe (cs c60) (cs c64))) (appendSafe (appendSafe (cs c68) (cs c72)) (appendSafe (cs c76) (cs c80)))) (appendSafe (appendSafe (cs c84) (appendSafe (cs c88) (cs c92))) (appendSafe (appendSafe (cs c96) (cs c100)) (appendSafe (cs c104) (cs c108)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c116) (cs c120))) (appendSafe (appendSafe (cs c124) (cs c128)) (appendSafe (cs c132) (cs c136)))) (appendSafe (appendSafe (cs c140) (appendSafe (cs c144) (cs c148))) (appendSafe (appendSafe (cs c152) (cs c156)) (appendSafe (cs c160) (cs c164))))) (appendSafe (appendSafe (appendSafe (cs c168) (appendSafe (cs c172) (cs c176))) (appendSafe (appendSafe (cs c180) (cs c184)) (appendSafe (cs c188) (cs c192)))) (appendSafe (appendSafe (cs c196) (appendSafe (cs c200) (cs c204))) (appendSafe (appendSafe (cs c208) (cs c212)) (appendSafe (cs c216) (cs c220))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c224) (appendSafe (cs c228) (cs c232))) (appendSafe (appendSafe (cs c236) (cs c240)) (appendSafe (cs c244) (cs c248)))) (appendSafe (appendSafe (cs c252) (appendSafe (cs c256) (cs c260))) (appendSafe (appendSafe (cs c264) (cs c268)) (appendSafe (cs c272) (cs c276))))) (appendSafe (appendSafe (appendSafe (cs c280) (appendSafe (cs c284) (cs c288))) (appendSafe (appendSafe (cs c292) (cs c296)) (appendSafe (cs c300) (cs c304)))) (appendSafe (appendSafe (cs c308) (appendSafe (cs c312) (cs c316))) (appendSafe (appendSafe (cs c320) (cs c324)) (appendSafe (cs c328) (cs c332)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c336) (appendSafe (cs c340) (cs c344))) (appendSafe (appendSafe (cs c348) (cs c352)) (appendSafe (cs c356) (cs c360)))) (appendSafe (appendSafe (cs c364) (appendSafe (cs c368) (cs c372))) (appendSafe (appendSafe (cs c376) (cs c380)) (appendSafe (cs c384) (cs c388))))) (appendSafe (appendSafe (appendSafe (cs c392) (appendSafe (cs c396) (cs c400))) (appendSafe (appendSafe (cs c404) (cs c408)) (appendSafe (cs c412) (cs c416)))) (appendSafe (appendSafe (appendSafe (cs c420) (cs c424)) (appendSafe (cs c428) (cs c432))) (appendSafe (appendSafe (cs c436) (cs c440)) (appendSafe (cs c444) (cs c448))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 4 0x8342c83608832088302b8222f832348221483208836080a8298c828822538ca5b82248832398320d832298363e832348363e8a614832458360c09e0d8fa0c8d20d91e0c8360c8a60c8d2299d60c8d2345010684d06c11064110604b04049064110642f0442506c10118451904304041194110642f1cd0f0641b0645306c7d1483f0641b14c1914c8b0941b1f4180f41a0ec1906c190bc1b4ac1914c533aa620701b8f81a0641805c16054148f813048110400f0380d8a40c8a63e02e2902a3e0240801c068a6759d4a541a02c1b044190441929c1106469044f706463044ff06c1002007194a7044655d4112441939c732441906c1922c1b0645306c7d14cf7064532280506c7d2147d06c1923c1b5d4192241a00c1914c5200280 = true := by decide +kernel
theorem c4 : R 4 4 0x80a0280a0281a0281e0281e1580a0881e0c80a088303481e1e80a0880a0289a2681e0281c3380a3381e0c80a3981e3d80a2c81a0681e0281e0c80a0d8321481e0c80a0d8322981e0c8921280a0d81e0281a4286e4781a1e8563e80a0d81e0c8301e81e1581e0c81e0c81e0c81e1b8324480a0d8364775900401004010041b1c8650041101409014010142b004150143700415004010047309d87004111344d014010146700415014590050f0041b0041b01401014010142b0043d0686301437064890043d0141b064530041b0141b064890343d0040d2143723c0506c0d0ac1b23c0506c1a0ec0506c0506c0506c1b39bca80a0280a0281e0481e0281e1b80a0881e1e80a0881e0c80a0880a0289a2681e0281e3080a2c81e0c80a2c81e0c8083081e0281e0281e0c80a0d8321481e0c8902f80a0d81e0c80a0d81a1580a0686e15912028360690a15a56078320c01e0786e078320786e0c91207832078320c8a6028360d91dd1401004010040106c010440d00405004050ac01054050dc010540100400174011cc4d134050040519c0125c051640016c0106c1b14c0106c0d03405004050ac010f41b0a4050dc19224010f4050640106c0506c1923c050040506c0d0ac1b23c0d2142b4ac0506c1a0340506c0506c0506c1a00b98 = true := by decide +kernel
theorem c8 : R 8 4 0x2008020083600822008020880a0080a0080a0f8020a80a108020a8023980208802008222689a02802028ce008ce028b2008ce0283200836028360c8a60082e0d8de028360c1060082e0d8de068360c80a0080a158021e8361480a1b832448021e81a0081a158021580a1b81a1580a0d8340c80a0f80a0d80a0f836377bd0688106c1106411064110607f0442906441045771cc101f07b194111907904429064411cd932141b0645306c1914c8b49c1906c190a41a18c191041b7f41914c520fc1914c1914c1914c53582628303b892118921189230846148903a8461289211914390e260846609461192e2494e320de248ca248322492e0c912240be0c9122490a249164502a2491624916249164500a2489245832298a6144d901405014050340503c050440f064050440f0ac050440f0dc05044050144d1340e1b40503c190147303c670146703c59014670340d03c0503c190141b03c2b0141b0642903c37124890141b0341b0f40f0ac0d0ac3d23c0d0dc2b224050ac0f0641813c0f0ac0f0640f0ac1923c0f10c191a40f0641914c0f0d41918c0f064181ac06 = true := by decide +kernel
theorem c12 : R 12 4 0x80a0280a0281e0281e0281e218084981e0c8084881e0980a1280a028984789a0780a028e61a112078260a94e028e60780a0780a07886028e6320f20783202836328a6078266094e028e60780a070ce028ce078322611a0785e028b2078ca3208607886078ca07832078ca0786a329ce028e639921d140104401044010040100405004050040507c0104c050840104c0106c010440822c01044050441914c01044050441920c010044d1340504c01014730d08901411004170449101401014010141100415044290141108c2500415014010146700415014590052b01411040410141f014110141f04490e8a0280a0280a0780a0780a0786a02822078260282207832028220c8a60280a2689a078220281e1a82a5180a0880a398324181e0281e0281e1a80a0d8321481e098925380a0d81e0c80a0d81e0281e4b80a2c81e0c80a2c81e0c81a4281e0c8300e81e1a81e0c81e1a8327381e0c81e0c8322980a088224876d0041106c530041b004010040101401014010141f0042901421000870047306c53004111348500473014650041101473194b7004011308513405004051cc0105c11244051cc1920c0500405004051cc011d4730a4051cc641bc011d4050040519c01184051640016c051cc7206c0507c051cc0507c73243b6 = true := by decide +kernel
theorem c16 : R 16 4 0x20082200822008020080202802028020283e008260284200826041ca0082202832008220283e0c96e0082e088b6028420c9060082e088b6008221389a2680a0080a0f8020b80a108020b80a00822028020283e0082a0885202842119060082a02802028ce008ce028b2008ce028220804e0283e028220283e08921ea0e23844b130de370db1341836410358d434c0c3446033c283342e32c251344d134e32bc4c25c4d1346623c611346713459134662150f1344d134191341a320c71344d13467134281f429134581cc251342f1344d1346713467134591346713419130c506c7d1346706469130c3068c11345906463130bf068bd1305411825134671342f13466024e71085d8205c16e068345a166261605715855818548c0538505285c5184a2683626822261423213e268222613a32136268ce088b62685e0c85e268ce399222689a269c65789a2689a3389a3389a2c89a3389a2689a2689a3389a140f61489a2c0e21289a1789a2689a3389a3389a2c89a33898290881189a3389a1789a3300e737e5014050140503c0503c0503c190109903c430142903c35014250140513097134051cc1303c430141f04cb703c35044a30141f03c0503c0503c190141b03c43014731942903c35304a3014730386d0140f0644c2540f19c0519c0f1640519c0f194641440f10c0f1940f10c652dc0f10c652dc0f10c192dc0f0d41918c0f10c652dc06 = true := by decide +kernel
theorem c20 : R 20 4 0x80a021de0280a0c81e6080a0780a028220c8d2078266094e0282202808681520780a078860283e07832028e607826028420780a0780a07832028360c0fe07832028360c8a6078322484a028360780a078560285607832061da0787a0286e078320c096078860783207832078320786a0c8c60282208849db4011cc010440106c01044083ac01044050441914c01044050441918c0106c0100401014010440506401014110646901411004130442500400338a7014010109300413014110050f01401014010141100415044290141108c250041501401014110041501411004150141104049014110141101411044e6eda028ca0280a0281e02832079820281e1a9825180a0880a088323180a021985281e0281e1a80a1081e0980a1081e0c8087481e0281e0281e0c80a0d8321481e0c8903a80a0d81e0c80a0d81e0281e1b80a1b81e1e80a1b81e0c80a0d81e0c8301581e1a81e0c81e1a8323181e0c81e0c8322980a088221476d0041b0041b0041106c53004110141900411014190041101411064690040039c01004110141900405004050440104c110a4050441918c01000ca28c05004051840104c050440021c05004050040504401054110a4050442309401054050040504401054050440105405044100a4050440504405044113fbb6 = true := by decide +kernel
theorem c24 : R 24 4 0x2008360082202832008220283200822028220c8a60082608852028220c1fa00826088be008360080208836028020880a0c8020283e0c8d20082602842008260884a008006f162028020283e0082e028420082e028020880a0080a0f8020a8221480a10846648020a80a0080a1f8021f80a278021f80a088201a80a0f80a0880a0f8222d8350146501405014090441903cc10140f10cc134c050440f0d4050441909405010dc2bc0f064043ec0f0140f10c0507c0f0d40507c0f0140f0640506c183e40f0140f10c0506c190a40f0d44936c0506c0d0140d0ac050ac0f0dc0d0ac0f0640506c0f10c191a40506c1a3dc0f0d41918c0506c1b1f40f064180cc0f10c0f0640f10c191a41a8007a8020d8020d8020880a0c8020880a1f8324b8020b8222d80a27832298020b8222d802001e6008020881208832028020287e00826088520289e0c8f600826008006d15a028020283e0092e0284200a1e04802028020287e0082a088520289e1184a0082a028020287e0487e0489e0087e02822080620283e028220283e088b603405010f1014050640f304050141104c0f10c05044190a40f0d4c128c0504405010d22ac0f0140f064051cc0f10c0507c0f0d40507c0f0140f0140f0640506c0f10c0506c190a40f0d44936c0506c0f0140f0640506c0f0ac050ac0f0dc050ac0f0641815c0f10c0f0640f10c191a40f10c191a40f0641914c0f0d41918c0f064193fc10 = true := by decide +kernel
theorem c28 : R 28 4 0x20d28e0d8220c8220c8220c28a082860c85e0884a0d820a027e328223227a082760c85e398f60c8360c83629832298363e8a49c83229916128363e8320d8309b8349a8321783617832298a6a74c44c9311f12e4b12a4a126491231f1204791c46918459151491314c7c4445243c7c4310a4210714d4f5394a8020d836008020d80a32802028020283e0082a0d85202842329060082a008007116a028020283e0082e028420082e0083600822028320420a028320082a0894e0283e0c8d20082a08852028420c8c60082a0820602802028020283e0087a0d852028420c8c60087a0280202856008560286e00856028360d0720283e028360283e0d8de0d40106c01041003fc0106c05194010440507c651840105c1116c05084190bc0105c1b1bc0106c1b00401014003cc043c4010141e3bc6100429014210042439c25004003844a2cc050040507c0105c050840105c05004050040507c010a0810a40508077094010bc050040525c01184050bc014ac041604c0dc0507c050bc050780b39c10 = true := by decide +kernel
theorem c32 : R 32 4 0x2008020080204802028020282200826082a202802008020681a02802028220087a02802048120282200822028220082a088be02802088122489e028122780a0880a08832168661c8321290a358301e8323d8308653d00c0300c0300c150f14f00c130040f004030040300c0300c3d11cb500c130340d004030d40100c03054030540100c0100c1500403054091244f0243f00c1b0b4330e41b0941b074850741a0ec1a42a7680200802008120080a0080a0082602822008260829a008020681a02802022960080a088021e8120480a00822028020880a088020a8222f80a0487e048921f832168661c8321290a35830098309b8323d50100c0300c0300c150f14900c130040f004030040300c0300c3d11cb500c130340d00403004030d403054030540100c0100c150040305401044030540913c03024490fc1b0b4330e41b0941b074850741a0441a4d29e = true := by decide +kernel
theorem c36 : R 36 4 0x806098060980601806018020180201802018420182a01826072c6018260082201826018060681a00842018021e83e0080600806098020182600806008061a82216822198e6198221283a558200f8209d50100c0300c1500c1300c0304c0100c0100c0100c030f40304c0300c130340d0040300403004150445f00c150041100c15024150440100c15004030540900c0900c1b0b4330e41b0741b094850741a0641a44a8a828b082a0982209822098220987a092bcae83609836098920a8220a8220a882168ae1c8a4ad8761d8a41f8a4882d105159054130441304413044130f4125595506c1306c13124150441517c1105411055010b5150e45254ce93a45205c524e186 = true := by decide +kernel
theorem c40 : R 40 4 0x3220931cc68120a314c4818c3308c1300bf2f8bd81a0a81a0981a0d81a09818bc834bb81a0981a06818ba2e60681a0681a0681a06818ae81a062aa0681a0681a1885a0e83a198721284a0e838220449f2394540100401004050040500405044005c405004010040c5bc0d0043d0840500421014010140106c05044010541b17c050041b01401014110316d014010141b014110c42d19439194250741d190431942f1911aa2a018260182601806018060080600806008060182a01826072d601826018060681a0087a108020f80600806008260182600806098020186a008060885a08866398660884a0e95608082082312c4010040100405004050040500405044005a4010040c59c0d0140107c010f41f014010140106c050041b014110041506c5f014010114b004050440c594310b4650e4650941d07464084644f4650ba6c = true := by decide +kernel
theorem c44 : R 44 4 0x200800df80200822028320080a00822008260880200340be80a0080a0080a088021e80a0080a00822028020880a088020a8222f80a0080a0080a08810de832168661c8321283a0e83017830a2832174ed00c3d00c1300c1500c13039bb00c130041100c1300c1500c0300c0100c130041100c0104c1100c026797b00403004030840100c0100c130040304c0100c0104c0304431044310cc39044250746b0402d04142a5201826018260180601806008060080600806073720182600822018260082201826018262381a0680201802018020182600806098020182600806008060886208866398720884a4390e0804e08241361b66d1b3031b06b9ad034106ac126a1a6691a26819f0340d031745cc0c5bc0d031670340d0340d0440d0519c66c0d0315f0340c55c0d0340d0340d0440c6641465c0d0440c6541464c310b4330cc250941d0742f0b8460914047ad0 = true := by decide +kernel
theorem c48 : R 48 4 0x200836008020081e09822028320080a0c80200800d730a028220039a028020280202802028220082a08396028020880a008220480204802028220082a028220082a0c862198720c84a0e83a0c85e0c0660c2594a40272403054030540304c010440304c010440304c03009c700c0304c0f04c110040304c0100c1300c026b183004030040303c030040304c0100c130040f0040f0441d0442d0cc33044250741d040310412aa2a00800e280200822028320080209822028020880200348c080a0080a088021e80a0080a0080a088020880a088020a8222f80a008220280202822043860280202822028220c85a198720c84a0e83a0c0960c85e0c251544030f40304c030540304c0e7040304c030540300c030040304c0104c110041100c03009a25fc0100c0100c0100c0100c130040304c0100c0100c110c4110c4330e4110941d1ac101241049a58 = true := by decide +kernel
theorem c52 : R 52 4 0x834f08360883208830ef8222f832088323182212836083b8ed8c8ec822538ca08832418e6488320d832298363e8320d8a60c8c645a4e0d8fa0c3ae0d8fa0c8360c9120d8de0c8a60c8d229832298a60c8c63152900c150540300c150041b00c0100c150040305403009b662c0100c0100c030540304c010440e754010440304c01044030d41274c0100c0100c15004030540100c0100c1b0b4330e41b0bc1b0941d0741a0e41a4ca9e8060a806093a0e78060a8020d806098020d806098060a82a0180600804e3800e28060037e0180601368d931200806008060080600804b0802012b200806008061786617862178661284a0e8382606ca3261454030540304c010440304c0104c1117c0304c010440304c030540300c130540100c130041100c010440300c026c18700403004030040304c0100c130040304c0100c0100c110c4110c4335cc110941d074100d4104baa8 = true := by decide +kernel
theorem c56 : R 56 4 0x80204822003e604814f88020081a02836068020980a0081a02836038020b81a0681a068160381a0681a0581a063ca0681a0580e0381a1885a2683a268722684a268d62688a260a6263b527401004010040500405044007bc0500405004010040c7b40d0140111c050041711c050040504401054050041b0140106c050440c7ac0500405084010141b0141f0440506c0507c1116c310b4650e4650941d074650bc6414464762d0828f482a0982209822098220987a093ccf283609836098920a8222f82a0882a2f8220a8220a8222f8228085a8a872293c6749d2298ba29850e14010040100409004050440104c050040500413004010340d014110043d01401014210040902405044010540500411014010440502415014090fc150141101411044050440507c1116c190b4330e419094851ac191ec1813c1875ad0 = true := by decide +kernel
theorem c60 : R 60 4 0x200802048020080a0d80600826028020580a1080e0082e0080200802023f20180a0580a10804fb80201816038020180205806003d2008060580e038020286602862028660284a0e83a0288a020b2023c140401001f900401044050640101401044050041304401001f47cc05044010f4050040500405004050440105405004110140104405044010540500405004050440507c1101411014110445f0642d0cc39064250741d0642f06057061deb6a0182e0182e0182e018260787e0182e00826088be0182e00822018260182a01806018020182600826088060084201806018d8f88020184200806008060080600806098020980600806008260082218822188661c8221283a3582222822145dc7dc050040d041f50240b1b40d0340d031ed0340d02c0d0dc0701401034110340d0340b0340c79c0d0340b01c0d014110340105405034010540b014210340105407034310b44d0cc4d0944d2ac4d0bc4d1144c1544c772b2 = true := by decide +kernel
theorem c64 : R 64 4 0x80e0380e0382e0380e0b80e0380e038160180e0380e0382e0380e038160380e0b80e038160380e0180e0382e0380e0380e01816198161881619816128160e8160e816228023046105c1705c1710c1f07c170841705c171bc1f05c1f05c210f1fd07c2b07c170843d10c170dc1f0694f07c330e483094830bca30748311065181c2816058160581605816278160180601816058160586a27932058021a86e058061a816058160589e28816008060182e058160580605806058061a816008860582a1682a198e61982a1282a0e8e60e82a2250100c0300c0300c150f1fd00c130040f004030040300c0300c3d11cb500c130340d00403004030d4030540305409054030041500c010541117c030540913c03024150fc01054010541b0b4570e41a7ec1b0ec850ec1b1741a18ac6 = true := by decide +kernel
theorem c68 : R 68 4 0x20581605816278160581602816058061080e0582e058160581601816038160b8160580e00816038160b80e038020580e0186601862018660184a0183a0188a0292e018f50e41705c1705c3f05c1f05c4f04c1705c2b0ac1f05a050ac3f05c1f05c4f0520107c1713c490415107c63384330e463284892946324869259b880600806008090281a0581601802028360380a018020282201802028360380e0181a024060280a0580a05806018420280a0d81e1681e1c81e1289a3581e2281c3381e1781e3d4610040100401024010140101401014110041304201004010340d0140101401014110043d024090141100405004090543f014110140504405044190b4570e4187fc851ac192f4190a4192b24e = true := by decide +kernel
theorem c72 : R 72 4 0x83521835208211f83208832088320883220822bd8e51e8211d4711b8ca088ca08832208e6ca9091a835198322991518836298320d8320d8322090a83832298320c8a60c8a629af20c8a629b093122e8b22a8a2271c22488a2087a1c86a1961a168521284207149fe7ea0e8348a56c8b22c8a82c8b59d6652a0380e0380e0380e0380e0b80e038160080e0380e1580e0380e0b82e0580e0b80e0380e0380e03816004120380e158aa0580e2a80e0383e0f8de05842038161080a1a85a1a8721a84a2c83a1a85e1a8f4368c14a40100401004090040500413014110041301401004010340d0120900405044010f40500409024050440101411004150241513c050244f0141101405044050441117c190b4570e41881c851ac192f4192b4190a294 = true := by decide +kernel
theorem c76 : R 76 4 0x806098060980601806018020180201802018060a8060981d2a80609802098222f80609806238060681a00842018020983e078060082601802018020186a0082600822168222b8e62b8210a876558222e82214529022530240f0241503c090440f04c489440903c0903c0d03c0d0324f024490343d0340f0340f02415124091240902409024090540904409054090440905409124092b42d15c5721235214ab214ad214bd21428a52018060182a1e49a0182601806098020180201802018061e8262f80609806018260681a00806008060082a088be0182a0482a248020a80604806048060082a00836168ae1c8361d8351990a1d8362e836145150524b054130441304413044130f4129224706c1306c131241504415044150445f044410b4570e4528c43b0ec52914530a186 = true := by decide +kernel
theorem c80 : R 80 4 0x153549515414f5394d81a085320952d4a52604521478194681a064c9318192f81a064b20681a0681a2481a0a515448192481a0681a0681a068220650e0a9b6068220650a0a506062be06882168ae2b4710e8761d882208ba2e0fa145b4a04129fa7d024149ea789da749ca709bc089b26b0343d034130326906a67034130341b034130340d0326498c0d0340d0340c93c0d032470340d0340d0340c5740d1042d0ec3b15c388da1b0ec3b1745c1ec28a520080200802028020280202822004c20280200802064be068021e842028021081a0080a0d802028360082a024120080a088192e80a0080a0d80a02836028222085a32872324321d876328ba32882328514040100401004050040500405004050440096c010040c9640d014010041307c0d0040506c01014010140101411032570141b0140506c05044410b4650e46485c3b0ec65174641e46510244 = true := by decide +kernel
theorem c84 : R 84 4 0x2008015980200822028320080a008020982200801484da0280202802028220087a04802028220080a0080a0080a088115880a0880a02822028220c85a2b8720c44a1d8760c8ba0c0fe0c8812c4030f40304c030540304c0eabc0304c0104c1117c0304c030540300c1500c0100c130041100c0104c1100c02a3a6b004030040303c030041300c0100c0100c0104c010449d0449d15c39042230ec6b0445d04428a7a0188e01806018060a805568020180201802018061e88e0651a06802018020188e068060087a0181a24819558020d8060a8020d8060a80201802018021e8022085a398ae3947a398821d876398ba398514040304c0304c0300c0300c0100c0100c0100c0eaa40304c0104c1117c0304c030f4470340d004030040303c0304c0104c03004030040300413004110b41115c730e4108ec3b0ec11174110a258 = true := by decide +kernel
theorem c88 : R 88 4 0x2018261e8be01826078256057e0182600826088be018260182a018060982a00806098020880600822018060153d3a802018020181e0182600826018020180201802098020893a0893a2b8720847e1d876088ba088515440106c010041b0040f04c1101419004050640100400a727301411002bd014010140102415004050440105410aec050440102401024010141100415014110041501411014193e4570e4188ac3b0ec1910419174190a2a88055c8060a8060a80609802088060980208806098060156e018060981e098220080600806098060153538802018020181e0180209806008060081e00826008221d822168ae2b821148761d8225e8221450100400ad40100411014190040104c210140104401002929bc0500405044010f405004090040504401014110041501401014110041501401014110140504405044190b4570e41889c3b0ec1917419104190a28a = true := by decide +kernel
theorem c92 : R 92 4 0x20d5aa0d8a6085a60c8220c8220c8220c8c60884a0d8a6085a16759a32822328220c8c6399220c9160d5960c9160d8a60c8d245836298363e8a60c8360c8360c8c64291e0c8a60c83229832348a675832348d14a4030541500c030540106c0300403004030540311c02a9a7b004030040300c1500c130041103ac90041100c3504c630041100c13024030041500c0100c0100c010540106c2d15c3906c4106a2f0ec3b06c5d06c28a7a0187a018256358a0182a008360182600836018260182a0a80561806008055b8015a806005660180601549514f200806008052980600496018020180201800b0802208ae20882208ad2145a1d8762e8b8408514a40300ac300c130540106c0300403004030540300c03054030f2a09dc0100c0100c0900c01054030041100c150041100c150041100c150040300403004150041b0b4570e41a9041b1043b0ec1b1741b0a280 = true := by decide +kernel
theorem c96 : R 96 4 0x17280e36819718020181a0a80e068560381a0681a0681a0680e038120387e0181a0a81a065b60381a06802068220181a0a81a0681e068020680627802068062781a1885a268662659e2684a2683a2685e2688a26851544030241500c06b840cb7c0d00c3d01c0305c0d00c150340304c0d0043d00c0100c0701c0d0340d0340d01c2b01c0d032d901c0d0340d034050340d0c42d1341d13439132cd134251341d13445134289da0a5ba0a8260882608826088260a8256d5b20d8260d8260882a0882a2f8220a8be0882a0882a088be08862168661c8a61283a0e8a56b8a61438500c0300c1500c1300c0304c0100c0100c0100c030f40304c0300c170340d004030040300c170545b00c150041100c150041504403054090543f00c01054030240302403004150041b0b4330e41b0ec1ab2c850ec1b70c1b0a2c6 = true := by decide +kernel
theorem c100 : R 100 4 0x2038060b80e0182e018060a8060182604806008060080601806038060b80601806018020080e03806015ca0380e018016e80e008060080601802018021980218802198016a8021283a0e80222802144ed00c1305c5b00c1703c130fc5b00c17004130445f00c1700c1500c0304c030040304c01044030042100c0300c6cb840100c0100c0100c13004030040304c0100c0100c0104c0104431044310cc39044250741d0444504428af20182a018260182e0a8b601826008220182600822018260082608806098060a8060182e0a8060080609802088060082201806015c56f802018020181e0182e00826018020180201802098020893a0893a19872085a60e83a0888a088517240304c0304c0300c0300c0100c0100c0100c0305c1516c0304c0eb9c0304c010440304c0111c1100c1300c1711c030340d004030040303c0305c0104c03004030040300413004110b41115c730e410b441d07411114110a2bc = true := by decide +kernel
theorem c104 : R 104 4 0x80e0380e0380e0b83e3780e0b80e0382e0380e055d60380e0382e159fa03856038561580e0380e0581a1e80e0b80e0b80e0380e03816064ae038560f8de0382e068360387e03856038190180e062da03862168b21c8b2128b20e8b20e8b22211a3061901c0710c0701c1701c0701c0701c0702c0301c0701c1701c0701c0700c0701c0701c0701c1701c0701c0700c0300c0b0740b0b40b0cc0b0cc0b0940b2ac0b24c0125a1280e0380e0380e0b80e0383e0382e1f8b60380e0581e0380e0380e1580e1580e0b80e2a80e065d20380e0382e0383e0382e1f8b60380e048112a80e038160486e0a80e0f80e0b816278120882a4c810b580e1b85a2c8661b84a1b9561b8f61b9244592d8b40701c0701c0701c0701c0701c0b02c0701c06ba40701c1f01c0701c0701c0b01c1f02c0707c0701c0b01c0302c0b0840700c1f01c350b4350e435715ff1ac3511434224131da30 = true := by decide +kernel
theorem c108 : R 108 4 0x20380e0380e0382e0f8de0382e0380e0380e055e20380e0382e159fa03856038561580e0380e158160380e0b80e0b80e0380e03816064ba038560f8de0382e068360382e038560f80e0580e063d603862168b21c8b2128b20e8b20e8b22212a3060502c0102c00bbc0b0040506c0b0040101401014010142100c8100c070040100c0104c00bac0100401014310143101439014250746b01445010930142e7820382e0382e0382e0382e0383e0382e0383e0382e05842018260382e0380e0380e0382e0383e03816108060380e035da0380e038160180e0380e03816014b60380e0080e002e20384218842188421c8421283a0e842221223058d02c0b02c0b02c0b0dc0b02c032040302aed02c0b02c0b0dc0b02c030325900c0b0dc0b02c0d02c0302c2b0dc0b02c3700c0d0641f00c0b0ac213f40c5bc0b00c3702c310b47509475074750bc751108f184751da9e = true := by decide +kernel
theorem c112 : R 112 4 0x20387e0387e0380e035f20380e038560380e058da0380e03856155ee038197a80e0380e0380e1580e03816064c60380e0580e0380e1581606836062e6038f6168b2198b2968b20e8b23d8b24995e4b4ed01c1701c1701c1701c1701c1f01c1701c1f01c1702c2101c1701c1701c0701c0701c1701c1f01c0b0840301c0701af301c0701c5502c0701c0701c0702c029840705c0702c07001ef01c210c4210c4210e4210941d0742111099182da80e0380e0080e0380202836038020383e0180e0b8020080a0080a088060081658806058160080600802005e2008020080a1880a1880a1c80a1283a3580a2280a1780a1443901c0701c0701c070ac0701c0701af302cb101c0701c070ac0701c0701c0b0325f01c2b01c0701c2b0ac0b01c0701c2b1540701c2b07cfd02c0d064213f40c7b40702c3701c310b45909459074590bc59114593b897182b2 = true := by decide +kernel
theorem c116 : R 116 4 0x82e0b82e0b6220b83e0b8418782e0b8557b8560f82e1b82e0f8560f82e108793383e1586e15834bb83e1885a418724184a0e83a416184f8c0e130b023090040ac1c010340d0141b00407034170340d01c0b01c0b0340b0340cc140702c070340d0317901c310b44d0744d0e44d0944d1ac4d1144c2744cc09f480200802006020080a0080a0080a108017f802008197a81a02802028020b80a108020b80a0680a0080a108020d80a108020a8362f80a0080a068560289e06856028360280a0d834bb80a0f862168ca1c8ca1283a358ca228c84d8c97e5c901c3f01c06bec0701c0701c070ac0701c0b2c40701c070ac070340701c0701c0702c0701c070ac0701c0b0326501c070ac0b0343d0317501c310b459074590cc59094590bc59114e31824e = true := by decide +kernel
theorem c120 : R 120 4 0x20380e0f80e0380e0380e036360380e0380e0f80e0380e0f80e0382e0280e0380e0380e0380d3780e033e60581a0585a0583a058720584a0583a0588a0585c558c10440b02c2102c0b02c0b0240b02c0b02c0b0840b0140b02c030840702c1702c0b02c069b40b01c0b0ac0b01c0acb18102c0700c2d00c1d00c3900c2500c1d00c442a46100c2e89995651938060382e0380e035c20380d928199180e01642098058f6398d812058060162a0061e0180201962364d4bf862188621883a0e8661c84a1283a3588a2214e1442501b190fb1701c1701c0701c0701c0701c0702b1501c1701c2b0341b01c2b01c0701c2b0ac0701c0b01c0701c0701c0b0326901c0702c070317901c310b459074590e4590945907458c48a118262 = true := by decide +kernel
theorem c124 : R 124 4 0x20380e0b80e0382e0380e0380d9a80e0380e0580e0380e0b80e0380e0380e0580e0380e0382e038020380e034f0c481619816188160e81619816128160e816221663042501c0705c0701c1701c0701c0701c07032e101c0705c0701c0701c0701c0b01c0701c0705c070040701c0701ade61c0b0c40b0c40b0740b71c0b0940b0740b110b11821280e0383e0380e0380e038160380e0380d8880d8080e0380d7c80e0380e0380d994e60380e05660c2816188160e8161c816128160e816178162215e303c101c0710c0701c1701c06cbc0701c0701c0702c0701c0705c0701c0701c06c740701c0701c1701c0101c0701c069c40660c0b0740b0b40b0cc0b0cc0b0940b0740b248ad25a26 = true := by decide +kernel
theorem c128 : R 128 4 0x80e0382e0380e0380e0380e0380e056420380e0380d8c80d8580e0380e0380e0380e0380e056720380d40322058620583a0585e058720584a0583a058885d8c0ff40705c0705c070fc2ac5c0705c08c240705c0701c0701c0701c0701c0acdc0701c070fc3f01c0702c0701c0701c0702c089fc0701c0b01c0863c070dc1d0bc2f0dc390dc250dc1d0dc442e46098a0b82e0b82e0f8860f82e108260b82e1587e0f82e1082e0f82e0f82e108293e87e0b89e1f820c683e3185e198723184a4483a318885b8c0dc40701c1701c0701c0701b1f01c0701c0705c070040701c06bec0701c0701c0701c070ac0b0327a62c0b0b40b0740b0e40b0bc0b0940b0740b110b5181e0 = true := by decide +kernel
theorem c132 : R 132 4 0x1a980e3680207819a880aa480e068560381a0681a0281a0c8020381a06516008060682a0281a0650a0380e06819a780e028020681a0189e0281a2381a06332028621689a1989a12899a689a5589a1789a228986153d00400d2c0100405524050040511c0104c1ad24050040100405064010043d06c05064010140cd1c050040511c011441b26405004050040cd1401014010141b0043d144950c42d1943319424d0c611941d1942f19444aa201806018060182e018260081e008060088e0186a018060182e239fa0182e0681a00842018022383e0186a0182e0182a0a51200806008060088e0189e0a5060487e0187e0082a088be0182e048060487a0189e0082a0a32e0088e0d85a398660d84a0d6820e9560d88a0d181ae45114451144210d44704c47144511442118c3506c3d11cfd1442113b3f11c4f11c510444f0533d14411144b50b5510ccb50933b1841d074b5111cc = true := by decide +kernel
theorem c136 : R 136 4 0x8da038560380e368da036ba038020383e018da098da066b6038da368da008063682658812059623696240802018da0951e00a0a0186a00a9201868d19021890218902199021283a0e902179022219e1450101c06d640701c0701c0707c0705c2b16c0701c0b1b40701c070ac2b01c2b01c0b0dc0701c0701c0702c0ca2c0701c0b01c0707c070ac172540b0840d06c152640c674070c42d16433164251641d1642f1644432460aa20b82e0b82e0f82e0f82e108260b82e158560f82e108561f82e0f82e108294483e0b89e15820cd83e3185a41b2e3184a0e83a31888638c0dc40701b5701c0701c0701c0701c1701c550ac9502d0501c0701c2b01c070ac2b02c3701c0701c0701c0705c071542b2540b0328701c070335501c0b01c0b1440d0f44f254310b4590cc590945911459074590b8c5182a8 = true := by decide +kernel
theorem c140 : R 140 4 0x20380daf80e0380e0380e038163680e0380e1585603856038161b80e0380e0387e0382e158b60380e058194b80e038160380e0f80e1582e4a8161081a0d6a1a4818d480e1885a2c8662c84a2c83a2c85e2c8886b8c15441705c1705c3f05c1f05c2104c1705c2b0ac1f05c210ac3f05c1f05c210529507c1713c2b041a707c630b4330cc630948907463110d5181b880e03b360380e0380e0383e0380e5880e0380e0380e038560580e0380e0f80e035260380e0380e0382e0380e0f80e0382e0580a0088cfa816068161681619816128160e8161781622816171a6304d902c0b6640b02c0b02c0b0840902c0b02c0b00c0b01c0b0ac0b02c0b0829102c0702c2b02c0702c0b02c5100c050044702c030840702c3e6940b01c030b4030cc0309403074030bc03110d1184030ba76 = true := by decide +kernel
theorem c144 : R 144 4 0x20380e0380e0380e0f80e0382e0380e068da0380e0380e0380e0380e0b80e0580e0380e0580e0380e0382d7180e0380e2a8160080628362058620586205ae60584a0583a0585e058886f8c12c40701c0701c0701c0707c0702c0701af901c0701b6901c0b01c0701b6701c0701c1ea740702c0701c1f01c070fc0701c0ad940701c0705c0b01401119af02c3102c3302c2502c1d02c2f02c2f02c4437460a2a0380e0387e0380e0380e0580e0380db180e0380e0380e0382e3680e0380e0580e0380e0b5360380e038aa0580207824d68160e8161681619816128160e8163d816491b64b44d01c0701b6101c0701c0701c0702c6d01c0701b5f01c0701c0701c0707c0701c0b1b40701c0702c0701c0705a9901c0701c5502c0103c126ac0b0c40b0c40b0cc0b0940b0740b0bc0b110d918262 = true := by decide +kernel
theorem c148 : R 148 4 0x20380e0380e0380e0383e0382e1f8b60380e0581e0380e0380e1580e1580e0b80e038160380e0382e0f80e0f80e0b87e2d80e03816045ce0380e0580e0383e0382e058420482a043720386e188b21986e1286e4386e3d86e491ca4b5b501c0701c0701c0701c171b40701afb01c0b01c0701c0701c4301c0707c0701c1701c0701c2b02c0d01c0701c16a9c0701c071540b00403141b702c2d02c3302c2f02c2502c1d02c2f02c4438c609b20380e0380e0380e0580e0380e0380e0380e0b80e0580e0380e0380e038160380e0380e0b54a0380e038aa05802018a0da816198161881619816128160e81617816221c23044d01c0701c070fc070ac0702b6b01c0701c0701b6301c1f01b5f01d9b01c0b6646d01c0701c06d640701c0ab92a301c0702c0701c06d5c0ad4b4a7d9b301c330cc2f0c57d2341d0742f0bc451144b18276 = true := by decide +kernel
theorem c152 : R 152 4 0x2018060b8060182a04856018020a806018063663e0080600806018060081db8802088061a802108060080600806008060a80201802018020a8020d9c2508720d9420d9425294a0d88a0d8512c40700c1701c0305c0300c0f00c0100c030041500c0301c1701c0700c0701c030036f01c0300c030040302c6d00c0300433004310043100433004250741d004450042884a0182e098b601805b68060180600822018020989e018060182e018060981e0987e0180209806018063663a0080600806078060080600806098020180207802098020894a089c219872089425294a08926088514a4010041f00401044090ac010141100455004012c31b014010141100405004050040500405004050041101401014010540500405044050142101419384a10e419284a52941911419284190a258 = true := by decide +kernel
theorem c156 : R 156 4 0x1bc80e0381e0181e0b81e046e6038120181e098020181e098120781636801bb80200806078260780600806008060781218812188661c81212812358123d812498121442501c2b01c0701c0701c170fc0707c0705c3f16c070ac0702c3703c0701c06d740701c1f01b7501c06bbc0701c1f01c0707c0705c3f16c0701c0b022af01c0702c090fc0707c0705c0b13c0905408704070dc310cc390dc250dc6b0dc7b0dc923ac96c320187a018260182a01826076e6018260182a018060180201826008220180209842018063664a0080600806008060080600806098020180201802098020886208862198720884a0e8d60899e0885136414dbc1504c1104c1104c1104c1504b5ac8c1b04c1b04c1105411054110545f04415044150445f044310b4330e4530941d0745333c530a1b8 = true := by decide +kernel
theorem c160 : R 160 4 0x80e0383e038560380e038aa0580e0f80e0380ecd80e0380e0383e038160380e0380e0380e038160056a0380e0380e0b81603808fc80e058420286a1686a1986a1283a0e86a2286a171e2304b102c0b0840b0dc0b02c0b00c0b0840b02c0b6640b02c0b00c0b00c2102c0b02c0b02c05002b300c0b0840b02c0302c0302b7f011c502c030840b04c2d04c3304c250741d04c443bc6104c2e9620380dbf80e0387e0382e158de0382e0383e1580e0380e0581e1f80e0380dbe80e0b80e0365a0380e0580e0382e0382e0380e0380e058115880e0f80e0b8162780e1f80e0f80e0584203810e180e1b85a198661b84a1b83a1b83a1b9247692d7c40300c1701c02de40700c010f40700c0300c030540300c0100c0b00c6d00c0300c00dec0100c0100c0300c010c4010c4010e4010bc010941d1ac01114010a1f4 = true := by decide +kernel
theorem c164 : R 164 4 0x8061e806018060182e1e8de018260081e0a8020d8060088e0d806018060182e0182db26620080600806288060b8060a8295d80201802018020182a0487e0187e0082a088be0182e048060488e018020a80223836188661c83612835c183a35836228347b64101c0705c1701c1701c1705c5b01c0705c0707c0701c0702c02db40701c0701b2f01c1f01c0b0840701c1701c1701c2b01c4301c1f01c5505c9f02c2100c1301c0701c0702c02ae40701c0b01c00724070842d084330842f084250741d084443d460c3205815c08160589e0586e05816058060082627806108160b89e2d81605816058160580a05806108160b816058160580a00822018420582e278b605816018121f806278161f80a08816018420583e1e85a198721e84a1e8d61e9260c92e1e8f57c40705c1716c0701c0705c0705c3f01c0701c0b01c1701c1705c0701c0701c1f01c0ae040701c0701b6301c0701c0b01c0701c0701c0b00ab701c0702c07001c701c210b421074210cc210941d07421110f318294 = true := by decide +kernel
theorem c168 : R 168 4 0x2038560380e0380e0382e1f80e0f80e0b87e2d80e1580e0586e0780e0380e0366a038560382e0380e0580e0380e0383e0382e1f8b60380e058116280e0f80e0589e0380e0f80e0b816108120a810e780e1b862198661b84a1b83a1b85e1b8887f8c18640b02c0b02c0b02c0b02c030041500c2102c1702c0b02b6b02c0b02c030041700c2102c1702c0b02c0b0140106c030840b05c2116c0b02c0502c030840b0ac0506c0b00c2102c1f04c2d04c3904c250741d04c451946104c2eb1a0382e0b8b60382e0382e0b80e0380e0380e0b80e0f80e058420180e0b80e0b80e1f80e1580e0f80e0b8161080e0b80e0380db480e0380e0580e0380e0380e058055e80e0381603800e680e1086210866108661084a0e83a108887d8c1724171bc1705c1707c1716c1f1a4170846304c1705b66ccc1f05c2105c1f05c1f05c11052bb0fc1713c3f041cb07c6345c330e462e141d07463110f9181e0 = true := by decide +kernel
theorem c172 : R 172 3 0x101c1710c5b01c1701c0710c0701c4301c430fc0701c0702c04dc40705c070ac0705c0705c0707c0705c0b13c0705c0701c0710c0701c0702c0701c4301c0701c0b03ac901c0702c0710c0e7540713c2d13c1d0cc3313c2513c1d13c9241496be20182e018260180601806008060080600826018060b8060b8060b806098021f8060b802098222f8060b8060181a0680201802098060080600806008260182600806008061a802098020885a0870e398720884a0e8d60888a088516840701c0701c1701c0702c0701c0701c0705c0701c0705c0702c0701c0701b6101c0701c0705ac701c0b01c0702c027440b0cc0b0bc0b0cc0b0940b0740b0bc0b111011821c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (appendSafe (cs c24) (cs c28))) (appendSafe (cs c32) (appendSafe (cs c36) (cs c40))))) (appendSafe (appendSafe (appendSafe (cs c44) (cs c48)) (appendSafe (cs c52) (appendSafe (cs c56) (cs c60)))) (appendSafe (appendSafe (cs c64) (appendSafe (cs c68) (cs c72))) (appendSafe (cs c76) (appendSafe (cs c80) (cs c84)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c88) (cs c92)) (appendSafe (cs c96) (appendSafe (cs c100) (cs c104)))) (appendSafe (appendSafe (cs c108) (appendSafe (cs c112) (cs c116))) (appendSafe (cs c120) (appendSafe (cs c124) (cs c128))))) (appendSafe (appendSafe (appendSafe (cs c132) (cs c136)) (appendSafe (cs c140) (appendSafe (cs c144) (cs c148)))) (appendSafe (appendSafe (cs c152) (appendSafe (cs c156) (cs c160))) (appendSafe (cs c164) (appendSafe (cs c168) (cs c172)))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 4 0x21510e1587e158de5b10a1f8b61587e1587e1b82a158ce339225bbea1f8b6338ce338ce2c828418563785637856158561586e1e1021591e349d6158de1591e1590a479120d08a0d862168661ca8e12a8e0ea8e0ea8e2201a3058d0687f06c11064110607d0445f06411064630407b06c101e07719075044a71941119483044910641b0645306c7d0641b14c1918c1b1f4521cc181c41b1f41906c1918c1b23c191a4530c42d0cc393b4250746b3b4453b0073b06eb40360d63e0d0330c8310c02f0ba3e0b42c0ac2a0a42809e2909a298f8258a63e09023088210821885a198721284a0e838020041f078d203a0e50c0d8340c8311482f1802d0a02b0b8290950c09824088217c81f1801d2581b0b81943cec05ced434ed5150d0a0150a4ed460130950d0b8114300f2580d1800b0b8094acec0180400ced514ed0bced5100139aa8 = true := by decide +kernel
theorem c4 : R 4 4 0x21e19e1e8de0a19a1e8fa0a1960d82a0d82a0d82a3a9220a8b61e8fa0a1906318a3982a3982a4291e1e8de0d8fa291861e8de0d8a61e1820d8a61e8fa0d8be298361e8361e8363e8361885a198728617e8684a0e83a8688a86851680bc2e8b82d8b42c8b1178ae2b0aa2a0a6290a3298a02789c26c522647c2447c220811484b14c410b4570e0962543b0ec5d170150a1a483e0f83e0f8560f8860f8b6218d20f8b61b8220f83e338ce211260f8863483e488b233856158860f8863483e3786e0d122158de6c86e1591e0c0e21586a3183229946168661c94612a8e35946499463d0224b5290d88f0dc4f0dc4f0dc4f0f4110f46313c5b2208d16459164591644e22c590f463164910dc370dc370641a2243d18c371bc893ac370dc8523c89060470dc3d18c371a47b0b4330e535095351ad352480f25d351ea9e = true := by decide +kernel
theorem c8 : R 8 4 0x83e0f83e0f8860f8860f8863483c728687183e0f8cc708ce0f9224f86a0f96e2183e2183e218d20f8de1a8e4518844983e218d2331be2c8ce320ea2186a418865b86216ae21cae21283a0eae222ae2170423052908421084210d4210d421048dd04c63080db08421160d91643508473240d10d4590d42104c722841318c211bc833ac590808b1641318c5835c641543504c830d4690c42d4dc394dc250741d4dc4407c614dc2ea520b8b60b8b60b82e0b82e0f1aa0f82e108260b8de0b8b6331a60b8b60f922349d60b8b60b82e338ce0f96e0b8e6481a2338ce0f82e088284f8ce0b8b20a106080a60f86216abe19abe19abe1283a55abe2203a4b53d05c1705c6f05c5b05c1716c1f05c1f05c21054172441716c1705c5b19c6707c171646707c6905c6f06c5305c6f0ac6f1a41f05c370f0c10ac170dc2b0684d07c830b4330e483074830954707483110171828a = true := by decide +kernel
theorem c12 : R 12 4 0xa0922098b60a8de091989f27a098b60827629272098b60a26c9a82a098220926608262098222f8c60a8248b1e4718246e8260882a0882a08828568220a8220a820308221886218862198721284a0e8d622888168515441716c1716c1705c1705c1f05c1f05c2104c3e4bc1716c1f1a41716c2120c1716c1716cfd19c6707c170841707c1716c1f05c21050c907c17164670405b07c630c4630cd5f0e4630948721c63110277e280258952523324c92246338d0908b48f2388d8548c22e338ce331d0738cc708ce2c1b2338ce338ce348ce37228898ce338b06314e338ce2c8ce338d23322237bee2c8c487218852103c0b233862168661984a1283a0e85e1788a2204a305c841c5a411030ac6e400ff198fc3e8f83dc2a3d0f319c6f19c5b198f12d8ef19c5a3b0eb19c5b19c67198e839c6719c5919c6719c6719c58310a519c67164661d85719c310b41d074330e4250941d07445110231829e = true := by decide +kernel
theorem c16 : R 16 4 0x20f96e0f83e0f87e2d8d2219a60f86a518220f83c921f6218d20f2a62183e1a83e2183e218d20f8de342a22183e1a8345a8560f86e158863483e3786a31834a78303388651862198725184a0e83a5185e518881a8c154416534171bc171bc1716c1f1a41716c4e52c1716c170594905c1716c3f16c6907c1713c124cc17059223e41f05c203543f05c1f05c4f050b307c1713c3f0406507c63074630b4330cc630941d074632483325a9483e0f28e0f83e348866983e0f8b64f86a082620f83c8d1ee2183e218d20f9221a83e2183e2183e218d20f8de1a834588860f8863483e3786e158303e8861a8c60c8a65185a198725184a0e83a5188a5185c188c14f421081450842118c3528c4f0d4210445f18c21081183d435084130841318c21244350843508419068af04c630846f18ceb0dc210f43704c630d943060630d41318c351a4a70b4330e4a70941d074a71102f184a70baa8 = true := by decide +kernel
theorem c20 : R 20 3 0x4171bc6f05c171bc1f2dc1707c17084144dc170592c4041f05c2105c171bc1716c1f1a43e5741f1a4172545b7ec2118c1456c1f05c1f05c210f0bd07c170dc2b0686d07c830b4330e4830bc830941d074831103b182a882e3782e2d2b0ab82e3783e5b82e2d840aa82e2d82e378de0b82e0f82ca483ca382e102889a82e0b254941fe0f82e1082e0f82e0f82e1019c5d83e0b11c430fc3583e1786617862178661284a0e83a228881c8c14f4171bc1716c1f1a41716c1f1a41716c1114c12334171bc1705c5b1bc1f05c5b07c6905c2118c1305c16498fd07c170841707c1716c1f05c21050cb07c1713c3f0406907c630c4630c4335cc630941d0746311037182a8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0x2c0ad520a026090233a82007d520701a060175501404d440454554d180380c02d520200601003514310b4330e4250941d0744511001181b8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086221013971315327 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127217__k13

open PEqualNP.Outside.V_meta_127217__k13 in
theorem PEqualNP.Outside.V_meta_127217__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086221013971315327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086221013971315327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,h,by change u ≤ 3; omega,run⟩
  · apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
