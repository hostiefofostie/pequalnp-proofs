import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129472__k13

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
def target : Nat := 2517080075593086192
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
def rootClique : List Nat := [12297829382473034410,14757395258967641292,18374966859414961920,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [32, 36, 52, 54, 62, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [32, 36, 52, 54, 62, 63] = 2 := by decide +kernel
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
def book : Codebook := ⟨[], #[0xb,0x7,0x13,0x43,0x83,0x103,0xf,0x203,0x23,0x1b,0x143,0x3492088,0x17,0x283,0x2b,0x33,0x1c30828,0x4b,0x10b,0x53,0xf35c30,0x3edb490,0x1f75c30,0x1f75c10,0x8b,0x3451c30,0x1f75c50,0x935c10,0xf35c10,0x3492084,0x113,0x403,0x93,0x1c53490,0x20b,0x3edb410,0x107,0xf35c50,0x2f,0x19,0xa3,0xb28010,0x3acb084,0x213,0x1e38f14,0x27,0x123,0x5b,0x243,0x47,0x87,0xb28288,0x1975c10,0x4f,0x31,0x1a28288,0x10f,0x29,0x223,0x99,0x3edb450,0x15,0x207,0x1e38f34,0x11b,0x183,0x2babac8,0x153,0x49,0xf39e58,0x1e38f1c,0x831c50,0x63,0xf14184,0x1a28010,0x25,0x91,0x2f97490,0x8f,0x1f,0x9b,0xb3,0xab,0x14b,0x3b,0xf34984,0x12b,0x2f9f410,0x1edb490,0xb28218,0xb28830,0x935c30,0x2084114,0x828218,0x85,0x57,0x3acb0c4,0x1e592c8,0x129,0x95,0x117,0xf349a4,0x2fb7cb0,0x51,0x3ed9c10,0x131,0x125,0x1051c30,0x1edb450,0x251,0x21b,0x228830,0xc3,0x1edb410,0x186090,0x3cb2884,0xd1,0x1a1,0x89,0x249,0x3084114,0x3fd7450,0x1d,0x3adb490,0x28a084,0x3aaab84,0x828288,0x28abac8,0x28a090,0x127,0x186088,0x147,0x73,0x1f55c10,0x133,0x1a28218,0x2088218,0x1e38f10,0x28b,0x1ed9c10,0x1ed9c50,0x1ed9c30,0x15b,0x2a3,0x1a3,0x38eba4,0xa7,0x303,0x45,0x3ed9c30,0x61,0xaf,0x1b75c50,0x1c30888,0x1053490,0x229,0x1e38f18,0x9a6b88,0xb1,0x35,0x24b,0x1f55c50,0x2f97410,0x1c32088,0x115c10,0x3ed9c50,0x119,0x39,0x1a28b84,0xb35c50,0x1acb084,0xf35c14,0x293,0x191,0x12cb084,0x38eba8,0x934f38,0xf34928,0x1e75c30,0x1e75c50,0x1b75c30,0x1155c10,0x2fdb410,0x69,0x59,0xb35c30,0x6b,0x163,0x12cbaa8,0x3fd7410,0xc5,0x3adb410,0x37,0x97,0x28a6b8c,0x3cb28a4,0x3aaa8a4,0x121,0x986ba8,0x12f,0x253,0x22b,0x225,0x3ed7490,0xf75c10,0x3acb410,0x1a28b14,0xf1c388,0x1a28830,0x3ff7cb0,0x2b8f084,0x986088,0x14f,0xb28810,0x231,0x245,0x1e75c10,0x79,0x1f55c30,0xf15c10,0x115,0xb35c10,0xf97490,0x1c17490,0x71,0x1c10028,0x233,0xb7,0x261,0x189,0x2093450,0x151,0x149,0x2a1,0x1f551c4,0xf1c38c,0x2b8a084,0x111,0x2084010,0xc9,0x2884114,0x3fdb410,0xa1,0x109,0x2f9f450,0x31cf38,0x986090,0x28aba4,0xfb7cb0,0x1f51c30,0x9a6ba8,0x1c34984,0x3084010,0x935e38,0xa9,0xe1,0xf15c30,0xcf,0xf31c50,0x928010,0x3aaa884,0xf75c30,0x139,0xf75c50,0x1b75c10,0x3aaa888,0x2888010,0x3cdb450,0x2f9cf14,0x3edb414,0xb9,0x2f35c10,0xf15c50,0x3ad9c10,0xf35c90,0xf34988,0xf97410,0xb29ac8,0x173,0x137,0x13b,0x1b3,0x1c1,0x18b,0xa5,0x3bcb0c4,0x38f084,0x28aab8c,0x20abac8,0x1c14184,0x115c30,0x11c30,0x157,0xb28210,0x11d,0x9f,0x185,0x3f75c10,0x928288,0xcb,0x288a084,0x2ba6888,0x9a6888,0x135,0xbb,0x3eb8f14,0xc7,0x1fd7410,0x105,0x75,0x1f77450,0x1f77490,0x1955c10,0x1b55c50,0x38cb084,0x1c32084,0x3ed9c14,0x1c92088,0x3acb010,0x1977410,0x3aa8f14,0x2b9f410,0xf9f410,0x2f9dc10,0x55,0xf37410,0x937410,0xf37450,0xf37490,0xf97450,0x1c53090,0x1ecb410,0x1ecb450,0x1ecb490,0x2bdb410,0xfdb410,0x2fd9c10,0x1c10088,0x2f95c10,0xb28188,0x1ec9c10,0x1ec9c50,0x1ec9c30,0x987410,0xf87450,0xf87490]⟩
def extraWords : Array Nat := #[0xffffaaaaffffaaaa,0xeeeeeeeeeeeeeeee,0xffffffffff00ff00,0x3333333333333333,0xcc00cc00cc00cc00,0x33ff33ff33ff33ff,0x1111111111111111,0xcccccccccc00cc00,0xff00ff00ff00ff,0x5555555555555555,0xffff0000ff000000,0xffffffffcc00cc00,0xffaaffaaffaaffaa,0xffffffff,0xffffaaaaffaaaaaa,0xffff0000ffff,0xcccccccc00000000,0xffffaaaaff00aa00,0xfffffffff0f0f0f0,0x555500005555,0xfcf0fcf0fcf0fcf0,0xeeeeeeee00000000,0xeeeeeeeeeeaaeeaa,0xffffffffaaaaaaaa,0x3333333333ff33ff,0xffffffffcccccccc,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaffaaff,0xffffaaaa00000000,0x2222222222222222,0xff33ff33ff00ff00,0xff00aa00ff00aa00,0xfefefefef0f0f0f0,0x555500555555,0xf0f0f0f0f0f0f0f,0x555500ff55ff,0xffff000000000000,0x8888888888888888,0xff33ff33ff33ff33,0xff00ff,0xaa00aa00aa00aa00,0xeeeeeeeeee00ee00,0x3333333300000000,0xf0f0f0f000000000,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xfff0fff0ff00ff00,0x33ff33ff00000000,0x30f030f030f030f0,0xffffffffffaaffaa,0xfcfcfcfcf0f0f0f0,0xffffff00ff00ff00,0xffffaaaaffffaa00,0x5555555555005500,0xfff0fff0fff0fff0,0xaaeeaaeeaaeeaaee,0x3333333333003300,0x1111111111551155,0xff00ff0000000000,0xeeeeeeeeeecceecc,0x5500550055005500,0xaaffaaffaaffaaff,0xff55ff00ff55ff,0x22ee22ee22ee22ee,0xffffff00ffffff00,0xffffffffeeeeeeee,0xffffaaaaaaaaaaaa,0xcc00cc00cc00cc,0xff00ff00000000,0x1111111111001100,0xfcfcfcfcfcfcfcfc,0xaaaaaaaa00000000,0xeeeeeeeecccccccc,0xfafafafaf0f0f0f0,0x1155115511551155,0xfcfcfcfcfcf0fcf0,0xdd11dd11dd11dd11,0x5555000055550000,0xeeeeeeeeeeffeeff,0xffffaaaaffffaaff,0xeeeeeeeeaaaaaaaa,0x11ff11ff11ff11ff,0xffffffaaff00ff00,0xdddddddddddddddd,0xaaaaffffaaaaffff,0xffffffffee00ee00,0x22aa22aa22aa22aa,0x1111111155555555,0x1111111111ff11ff,0xff33aa22ff00aa00,0xcc55dd00ff55ff,0x55005500550055,0xff000000ff000000,0xffff8888ffff8888,0xffffffaaffffffaa,0xeeeeaaaaeeeeaaaa,0x3333333322222222,0xfffffafaf0f0f0f0,0xbbbbbbbbbbbbbbbb,0xccccccccffffffff,0xff00ff00ffffffff,0x33333333ffffffff,0xbbbbbbbbaaaaaaaa,0x5511551155115511,0x555500005500,0xfafafafafafafafa,0xa0a0a0a0a0a0a0a0,0xffccffccffccffcc,0xaaaa0000aaaa0000,0xffffffff33333333,0xecececececececec,0xffa0ffa0ffa0ffa0,0xcc88cc88cc88cc88,0xffffaa00ffffaa00,0xeeeecccceeeecccc,0xffaaff00ffaaff00,0xffaaffaaff00ff00,0x3333222233332222,0xff11ff11ff11ff11,0xffffffff11111111,0x3377337733773377,0xfff0aaa0fff0aaa0,0xff11ff11ff00ff00,0xbbffbbffaaaaaaaa,0x1111111111331133,0x4444444444444444,0xaaffaaffaaaaaaaa,0xffffaaeeffffaaee,0xccc0ccc0ccc0ccc0,0xcccc8888cccc8888,0xcccccc00cccccc00,0xccccccccc0c0c0c0,0x1111000011110000,0x333f333f333f333f,0x3333777733337777,0x1111555511115555,0x333333ff333333ff,0x333333333f3f3f3f,0x555555555555,0xff33aa22ff33aa22,0x55555555,0xcccc0000cccc0000,0x3333000033330000,0xffffffffaa00aa00,0xffccffcc00000000,0xfffffffffff0fff0,0xffffff00ffffff,0xffaaaaaaffaaaaaa,0xffccffccff00ff00,0xfafafafaaaaaaaaa,0xff22ff22ff22ff22,0x3333333330303030,0x1111111100000000,0xeeeeeeeee0e0e0e0,0xcccccccccc88cc88,0xccccccccccc0ccc0,0x55555500555555,0x1111111133333333,0x111111111f1f1f1f,0x3030303030f030f0,0x7777777777777777,0x5500550055555555,0x551100005511,0xffeeffeeffeeffee,0xeeee0000eeee0000,0x8800880088008800,0xffaa0000ffaa0000,0xffaaffaa00000000,0x3333ffff3333ffff,0xcccccccc88888888,0xffaaffaaaaaaaaaa,0x3232323232323232,0xaa22aa22aa22aa22,0x1111ffff1111ffff,0x1313131313131313,0x55ffff0055ffff,0xcc008800cc008800,0xcccc888800000000,0xcccccc88cccccc88,0x1111333311113333,0x3333333377777777,0xaa22aa22aa00aa00,0x33ff22aa33ff22aa,0x33ff77ff33ff77ff,0x3333337733333377,0x3333777733007700]
def p9u3d0 := pageBank extraWords 12 1 8 #[0xff]
def p9u3d1 := pageBank extraWords 11 18 14 #[0x63fc1bf17fcdff9bfc2ff3bf8e7e42f89fe277a3ee13f84f62bf8afa,0xffd1ff]
def p9u3d2 := pageBank extraWords 10 110 24 #[0xa0afe1a0afa003dfe4c0afa040afa007efe0054fe1409fd1404fd060afa220afa144eba0a0afa143dfa147efaa80afa,0x80efd0809fd0604f63004f6082bf60204b61a04f64e04f6081ef6c604f60004fd060afe220afe300afa020aba004ebe,0xa23ee1a23ee4c23ee0423ee0604fe2204f63004fe002bfe0204be0a04f61a04fe0027fe4c04f60404f6001efe0063fe,0x44fe003efe1210bd2209de3009de1245de02099e4c09de0409de1244de7c09de12109d0623ee2223ee3023ee0223ae,0x40e7ec80e7e0610be2210be3010be0a10be1a10be4c10be0410be0055be0609de0045fe0209be0a09de1a09de0409fe,0x202bb0405f70007fe060e7e220e7e300e7e020ebe0a0efe0065fe040efe0064fe020e3e0a0e7e1a0e7eca0e7e4c0e7e,0x8f70028fe0066fe008dfe0601bf0211bf0014be0605df0205bf0006fe1a05df005cfe00a1fe0602ff]
def p9u3d3 := pageBank extraWords 9 170 32 #[0x1444fd0c1404fd00142bfd041404b9009c04bd007a04fd004e0afd00fc04f5000007fd00100af2001436fa000036fa0c0a0ada14144eba14143dda00a83dfa,0xc0a0ade040a0aba000a4ebe001406fd340a0ada000a3dde0c040afa080a0af200043dfa000254ba0c1409dd001445fd041409b9009c09bd007a09dd00a809fd,0x3e04d600ce04f60c0204b604082bb6044e04b604081eb2000604fd003004fd000204bd001a04fd000404f500100af6000036fe001466fd0c020aba04220aba,0x340a04d600085cfd000227be0c0404f6040404b200021eba0c080e7d04080ebd08080ef50c0809dd040809bd340809dd080809f5003c09fd007c04fd000006fd,0xc0a23ce040a23ae340a23ce0c0423ee040423aa080a23e6000828fd00088dfd00001fde000067fe0c0204be042204b600022bbe000814bd0c0a04d6040a04b6,0x412449e007009de007009da087c09da007c44de4412109d6012109d248a109d9812109d0812109d2488109df812109d00aa099d001023e60c0223ae042223ae,0xe09fd000244be000038fe000038fa000a3ede00043efa0c12109d1412109d3412109d081210bd00aa09bd00fe09de0422099e0412459e0012149d0404099a,0xc0a109e000c10bd340a109e00b810bd0c0410be080a10b6000a55be001009d600007ffe0c02099e000245be001214bd040a099e0c0409de040409ba080a09d6,0xc0a0e5e040a0ebe000c0efd000265be0c040e7e04040eba080a0ef6000e0efd000264be040a0e3e340a0e5e04ca0e3e04040e3a080a0e7604c80e3e001010b6,0xa14be000606de000206be001a06de000a5cde000428fe0c0202bb000414ba0c0405d7000406f6000607fe000207ba000a07f600100e760c020e3e04220e3e,0x19f600001cfe00001cfa000208b7000228be000266be000614be002214be000a28de0c02059f]
def p9u3d4 := pageBank extraWords 8 121 37 #[0x3604eee010502664008288b72004a809b90020a225c8001c02be4000d809fa0003e0addc020a025c801050aee40089c15720000068fd0000303fe8000081ee4028286db40000a36da,0x601025e80301013d4008080962004100ab2000011b5d0010519ae4000146dbd8040a0a9a0060a036e8010501ae4001380d7a0007a06dd000021b7d6020282b48010280de20080a3dd2,0xa040a5a802020a3d70080809640080814b1c0204071ea020203ac700810133b8080809d54040404d88010f026e4010f809e20000606dd00001035e8000681b74000080dea0043e0496,0x1003804cd07f04842741c024213a0e012109987c09084c8010408e9b00814471d8040423aac040511e30000e013f40007009f20040828bd000010fcf00302052f408810296b8040a0496,0x60704ee80103826e40000471740010038ba00038347c802028fb4804024212b80812109d80a09084a8052a826740028813ba04412149d012450a4e802048526404910293a00470099a,0x206075ee0101038eb010141cac0080c0ef500207075c803030427406818213a014b8109dc0405084b00203042d4001540d7a004100996006090a4e80504852770080813340081214b9,0x6050a4f000030a374018040d3c0000c14bd000020e7d001010a2e80180829740080a28d600602036b000038a3f4018040f740000e14b90060503eb00104038db008141c3c00c0c0e5d,0xa01cba0004f0e7d00000866d80000439740001014b600014145e80002873780001439b40040a289e]
def p9u3d5 := pageBank extraWords 7 46 46 #[0x202020a2c4018080814b1c020202026440000c02069d000030101b54018040404b100001028da68000006c06dd006010501a64018081406d1000021e81b44000046c0999000011b012e4000043e0a9900000009a2e40000c0207b9,0xe01fe4000040e28b90000303852e4018040c0e1d00602030425400020121495006020485264018040e099900000401a2e4000e01214990003804a8e64001403804b90004f0e013c4000043804b9006050205254000083804f1,0xe1a6e400000a04fba000000e11be4000003814b90005002872680013c0a1cd20000102872680001428289d000000e01b74000003806d900001030a2740000c0c149d000020a0a2e4000080c28d5]
def p9u3d6 := pageBank extraWords 6 9 33 #[0x9e69b90050235c850e1a66428702933403806999e1c0368810e01a66813c0962046c0699]
def p9u3d7 := pageBank extraWords 5 1 31 #[0x700c6998]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 26 16 #[0x41fe8efe6dfe01fe01be37fe05fe6cfe29fe0dfe47fe6bfe6afe26fe02fe04fd,0x25fe3bfe03fe2cfe13fe11fe1afe48fe18fe5dfe]
def p10u2d2 := pageBank extraWords 10 169 24 #[0x204fd0204bd008ffd6e04fd0a04fd5204fd1a04fd4e04fd8e04f5d604fdd404fd4c04fd0404fd0404f5081efdc604fd,0x426f60407fd0007fd4a04fd7604fd0604fd5804fd2604fd2204fd3404fd9004fd3004fd082bfddc04fd8204fdda04fd,0x411fe3402fe3002fe8202fe00a5fe0202fa0202be0202ba6e02fe042dfe00a4fe0405fe0405f60429fa1a02fe0426fa,0x626fe3426fe0226bebc26be005ebe6e26fe1a26fe00a6fe4a02fe7602fe0602fe5802fe2602fe0416fe0016fe8402fe,0xa29fe00a8fe0032fe00a7fe020dbe1a71fe0071fe1a05fe1a05de0247be6e47ee0a6bfe0070fe006ffed405fe4a26fe,0x205fe0205be2a05ee0015ee5c05fe002efe0a06fd0006fd0091fe026cbed805f60629fe2229fe3429fe0090fe0072be,0x237be0081fe4a05fe0605fe0605de5805fe2605fe2205f63405fe1805fe000cfe18057e000c7e0a48fe3005fe0a6dfe,0x82fe025dbe8201be028ebe021dbe023bbe0601be022cbe2601be0211be3401be3001be0220bebe01be0282be0092fe,0x49fe30aafe26187e3011fe4a5dbe0094fe0093fd0083fe0060fe0060fa00a9fd0074fe0073fe0225be0601fe0211fe,0x61bfe061bfa063bde002ffe0096fe0084fe06137e0095fe6611ee0033eea211fe0051fe061a7e06487e0075fe004aee,0x34fe0043fe00abfe060bbe000bbe0608fe0608f60008fe0008f6]
def p10u2d3 := pageBank extraWords 9 369 33 #[0x20202788101012d408080962dc0404f5042d027a8214813c4680809ea9c0404f506040f7e801587bf408103d72004e1efd0097027e804b81374000809ea08c604f1,0x411027a9a01013d408080972080a04f504260278a501013d5d80809ea0c0404f55802027a9301013d4105809eb080404f53002027a82020afd7700809eb040404f5,0x90027e8039012f400c809fa041a04bd1a05026e831381374089c097a015a04f91a27026e8123812d5b91c09ca00e004fd006f027a80002b3f40178097a0c0404fd,0x3401025e9800812f40810577bb80204bd0220025edf00812f40004ed7a00028fbd0237025e830281374003009fa0018047d0205025e800a813b400b809fa0c5204fd,0x2618023e83020adf4007c09fa003e04dd0067027e803a013f401cc09ea044a04bd0601027ec100812f40874097a047604bd0601025e8116012f49804097a042204bd,0x61b027e830d813e4000c73fa000039fd002f027e804b013f4000131fa0c26047d00330276830d011f4192008fa00ea04fd004a02768024813d40060c3fa000061fd,0x7803fe802081ff400040ff2000207bd000103dc8000217f400dc0ffa000a07fd000d03fe803b81ff400d009fa008604fd060b025e8005812f4182009ea001004f5,0x5e015d030101ff400580ffa008407fd020203dc801681ff410140fea004a07fd003b03fe800181ff400b00ffa002607fd001103fe800d01ff400600ffa000e99fd,0x840202fb0c01017d860080aec600405f6020202db0101016c8a8080bcc080a06f50002037a83010a7e801c80574080a29f20032017f010680ae80008e3ec340405d6,0x20216dd0001017d80008a5fa0c0405de340202fb000600bf8003004fc040405ba00150177000101bf528080bec0c0405f6060202eb2c01017d898080bec082c05f6,0x23b015d030080ae808b005744c0202ba02020b5d420080ae808082374680202ba0220015d5f0080ae80004c174046e02ba000240fb03010b77800585bfc00ac02fe,0x4d7f0001213d8184c04fc0c04167e00210177001980bb8186804fc000483f60000577e811280ae8180405f5040202ba0601015f000085af8c0040574043a02ba,0x23723d7003581bf401c00bbc00de05f6000057fe803501bf400d005fc008602fa060b015f000580af8000c55fc00002afe0602047b0001023d8180837f4005e02fe,0x60514ef001481bf4000137ec0000b0fd003200df0006817780034f3fa000271be00003cfe800681bf400c80bbc301a055e020d02cf0d0a8173868140dba001a06dd,0x3036e801601bf4004c0dfa003406fd0048037e800c01bf4001861fa000c307d006d037e800081bf400040d7a000c31ed00062bfe8000a46f809b00b6c001029f6,0x21502d70000856b818b80bbc045c05ba000525fe80008bae8000097fa0c0a06dd000c037e8006019f408140d7a002a06ed000518f6801701bf400940dfa000606fd,0x60102ef010e816f818040b7c0c02059e022c02df1300816f808440b6c680205be180102df0006006f860040a7c0018013e300102df0110016780005637c0c2a05ce,0x6050ded001781778184c0abc00a205f6061a02af000181778000011ec0c18055e000c043b03029217801d40bbc009405ee004902fb003a0177801cc0bec044a05be,0x159df0300a0af80005657c000287bd00004e7b0049006f80000f57c000281be0000437e801a01778010c0bfc001605be060b02cf00058167818200bac0c0a1bde,0x6010ddd0300874f81804773c00022fbe0001425f0309804f80874227c000295be023308d700008ceb809442374000251ba061a009f000e882f81804413c00023fbd,0x44fe8000223f4018111f20000b4fd003400df0000823d800010ffa000283be005300df0031006b8000c257c000012be0601045f0300822d80004117c000208b6,0x31e7f000406fc818d437740c781bfa0000457e8019947b80044b1fa000058fd000325370001925f800013dfa0030b5fd00432edf0012a52f800013bfa004a93bd,0x307df000003ef8002c117c000617fe00030cfe8005822d8185c11ec0c1019f500002677000005ff8000033fa009808e60017047b0004067d4002037ec000635be,0x8bfd]
def p10u2d4 := pageBank extraWords 8 425 42 #[0x20216812c418085204f1007201012c400c80404f5020d01012c4189c0404d5022701012c4000c561e7d00000f87bf400003e1edd06010207ae40004561eb900031387b7400044e1eb9000301013d400040404b1,0x300101012c408740404b1023b01012c418040404b1022c01012c498040404b102020b012c610040404b10202020aec770040404b1022001012c6f8040404b1023701012c418085a04d5001616813d401580404f5,0x6020d813c4000c0439f50000010e7d400bc0404f5061301011d418082c04750021010139400000461f50602020add4007c0404f5001f01013540008ce04f1022501012c418040404f1820101012c418040404b5,0x61a01011d418040404b9020208812c4d0040404b10602028135400300404f5000c01011d408080a04b10015010139401780404b1003401013d4010c0404f1060b01012d4002c0404b5000315013d400005404f5,0x10f8127400744004bd06011001274000c0276bd0000101daf40000f404bd0601028127400300204bd000c00810f400042a04ad000117012e400c80204bd0601138127400011804bd0237238129400cc0404e5,0x6200812b4000c2404bd000009012f418041004b5000104012d418043604b90003008e6f400000239bd06010e810f400045e04bd061300810f400046604ad061a00810f400000261bd0601020acf400043e04bd,0x7812f4002c1004b500030b813d400009804e500000b813d4000c6a04bd00031e013d418d43604b9063c0d813c400001039f5000001a61f4000c94046d000324811d4007d6c04d9003400812f4014c0204bd,0x780081ee400044007b9005f0081ee400000285b900011b81ee4000c0a07dd00000601ff4000018077d00010281ee400002a07ed000000137f400006407fd00010681ee4000cee07dd00013b81ee4000c1e04bd,0x3d81ff40000f607dd00033c01df400044a07b900030081fe401040207b900030081ef400600207b900010e81ee400047607b900030081ee400045807b900130081ee400042207b9001a0081ee400040e99b9,0x160281fd408080a07b1000001137d400006807fd00002181fe4000c1607bd00000581ef4000c1007f500000401fd4000c3607f900000191bf400000046fd00001781ff4000c26077d00001981fb4000c34077d,0x1103d418080a29d200021481bc400c80202ba0000011e7d400c80405d6000d0101b54000c2c077d00001081fb418040407b900010b01ee401080207b900031681f740000ac07fd00011681ee418080a07d5,0x150101b9400080a31e5000002903d400940406f500030101bd4000c0406d5002c0101bd4004c0406f500020b01bd401080406f500180101bd400080c30f50002030c1d400040406b500010101ac400080c31e5,0x613010155818082c055600210101798000c0405d6060c01015581804040596300101016c81804040592022c01016c898040405b202020b016ca10040405b20615010171818080a06d5000c0101bd40030040675,0x601010166800300202ba000c00808e800042a02aa00030101b7400680406f500010101ae400000040fd00340101758010c0405f2000b01016d8182c040596000b0101658000c5405d606020286f4800bc0405d6,0x11980aa8186802023a001d1000ae8180440029a0001010fee400000288b900003d00ae800000486f500030b0b5781804042d9a00010b0b6e801580202ba00000101bd4000c0452dd00000b14bf400040452b9,0x1227d400d00202ba00530080ae801880202aa00030900ae800002402ba0003008aae80000022aba060101022c800040408b206010e808e800045e02ba000000a6ae8184c02023a060101058e800044202aa,0x10681a7400340c31cd00003801b740000de06f500030780ae800001e02ba0000058aaf800000659fd000000167f4002c0408b6000301067d400000419f500031a80ae80000009ffd00000122bd4000c42026e,0x3030c734000060316d0001030c6b4000c0c57dd00001815df400040c57b900031481b740000029bb600000681b7400000279bd0032008167800301a065d000d0a81b3400340a31cd00001901b7400340c305d,0x7c030c1f40000e806dd00003981bd400044a06bd00030081b7400043a06bd00030081af4000c02069d00011601af4004c0206bd001a0081af400600206bd0001030c2f400040c303d00011001a74000002b7bd,0x581af4000c16069d00000581a74000c1006d500030d81b74000c3606d900001781b74000c26065d00030d01974000c90065d00003a81b7400009406ed00002481bd400000606dd00003e01bf4000c0c305d,0x30292f7400040a4bb900000092ee4002c0a069d0003060197418040a069d000c0081af4003002063d00030a81b3400042a06ad0003028c73400040a31ad00031701b7400045c06b900001a01b7400008606fd,0x901678180410059606010286e6800045e059e06130081478000c02059e000000822d8183002051e000c00820d8007440059e0001028fe74000002b8bd000b0a8163818042a058e000b170167818045c059a,0x7816f8000c1e059e00000781678002c10059600030b81758000c6a059e00031e0175818d40a1b9a063c0286f48003016051e00032501538000c92055600340081678014c02059e000009016f8000c24059e,0x10406ec8000c023cba00010e820d80000028abd000119946a800042258b9000000962e4000440089600030e8807800003a3fbd0003008fe74000002b9bd000300a1ef40000029cb6000000a1af400000a8bfd,0x30216e400000289bd000001892f400000024bd000009022f8000c0217ba000300866f400002408b606010b822c818041019b5000000932b800000217ba000000866f400049808a600010b822c800041019b5,0xb04066d4000c2e19f50000000ebf40000103af500002606794000010a0e500000b867d400006a08b60000019f7f400d4101bb200031a8f2e8000c367df9000019963b40000069e7d00002ea2ef400004a9dbd,0x622bd00000008af400001e08be00000585ef80000063afd000005866f400001e08b6000b0b822d8000c103af5]
def p10u2d5 := pageBank extraWords 7 251 46 #[0x3a2001012c7008800404910007a01012c4018585a0455c02021681244008585a04b10ac0101012c4190040404b1c02270101244002300404b10060115878e4000043e1eb9000010f87a64018044e1e99000004607ae4018040404b1,0xc4010101284018480404b10001201012c4018045404b10000115012c4018040439b100001010e6c7008740404310022f01012c709804040431c02020b010c4008840404a10000101186c700808082b310021f01012c40087c040491,0x1f2d012740000c40769d0023301012870d004040431c02020281244060040404b10180101010c4008540404a10060f01012c40003c0404b10000b15012d4018d40404b100000150e7d4018840404650680101012c4298040404b1,0x10a81ea400000064ddd0000000936e4000c80207b9006013b81e640003c1004b50000b0b812d4018d47804b1000000b8e7d4000481004b5006010b812c4000049804a5000010b812c4018047804b100001040e6d400000b404bd,0x10401ec40000c0246b9000000091ae4018043a0739000011781ee40184c020739000011981ea401868020739000013d81ee400004f60799006780081ce4000744007b9006011001e64018040a07990000c0081ee400030020739,0x210281f97008080a0791002160281ec40000c044dd50000101136c40000c1e07b9000000781ee40002c1007b5000031a81ee4000001046f5000340081ee40014c0207b9000620081ea40000c2407b9000000901ee4018041007b1,0x22c0101ac4098040406b1002020b01ac4210040406b100602030c71400008603165000030110354000040440b1006021481b44000c80406d5000031081db4018042c0739000011081ea4018045a0799000560081ee4018580a0755,0xb0101ad40182c0406950000b0101a540000c5406d5006020d81b44000bc0406d5006130101954018082c0655000210101b940000c0406d5000023e01bc4018080c30550047c030c1c401804040695030010101ac401804040691,0xb1501658018840405460180b0101458000480405920022f010164b09804040512c02020b01448008840405a2016150101618058080a06950060c0101954018540406c500602028c7140000c0a40d5000340101b540010c0406f1,0x300966e4000000259b90001201022c8018040419b10000101066c400000029fb90060110808a800074043fb900601010fe640000c2c525d006010114a64000042c52b9006010101a64000000640dd0000000902e40003c040592,0x30081a74018040c301d0001d1001a74018040c318d00001180c4b4018040c5799000011815ce4000c802069d000030108ae4000000422b90000005966f40003c0408b20000b01066d40000c0424b90000001092e400000242aba,0x30b81b540000c6a069d000031e01b54018d43606990063c0d81b440000c94064d000032481954000d002069d000530081a74000002406bd000030901a740000024069d006010401a5401804360699000011781a740184c02061d,0xf17016680002c0a4b9d006010292e640003c0a069d0000c0581874000480a069d0060c00818740002c2a068d006010a81a34018040a318d0000b1701a74018045c0699000000781af40000c1e069d000000781a740002c100695,0x30e8fc740000002babd000000288af40000c0a229d000000288a740003c1005960000b0b81658000301e051e0000002892f40000c0a249d000000289274000481005960000c0901478000740a3f9d0000f0a81638000482a058e,0x3008eae4000002419bd0000004092d4000482e08b200601040eac4000481019b5006010b866c400000023ab900001040eac4000049819a5000010428294000042e19b100003009f6e4000046658a90001d100205800004103f95,0x1022bd000000785ee800000163abd0000007866f4000001022b50000f0b822c80002c103ab50000f04066d40002c2e19b5000031a9f6e4000001024bd]
def p10u2d6 := pageBank extraWords 6 74 46 #[0x60101136440003c1007b1000120401ec4000041046b10000300936640003c2e04b1000010b8e6c400000085bbc0001f0216e70000485404b100001150e6c7008840404210005a01012c40f968040491000002d07ae40007cb41e99,0x180b0101854058540406850000b02902540003c0406910000b1501a5401884040645000120101a44008bc040691c26010101847008082c0611002210101a8401804044091006011081ca4018840a0745c02160281c44008840a07a1,0xf0401a540002c2e06950000003092f00000c0c249c000120401a54000480c301d000020408ac40003c0419b10000015092e4000002459b90000204092c4000480419b1000030090264000080a229100002028924700884040502,0xc0288874000200a24950000c0289074000540a228d000150289234000b80a22990000f0292e64000140c229c0000c0781874000140c249c0000c09018740003c2a068d000120a81a340003c5c0699000000308af00000c0c229c,0xb88ae4000001e3ab9000170408ac40003c103ab10000f0b866c40005c1024b100012040eac4000482e19b10001d040fc54000200a2295]
def p10u2d7 := pageBank extraWords 5 13 46 #[0x300c221c0000c0309070000540c228c000150309230000b80c2298000080308a50000200c2494c02210101807008840a0701000020216ec00f808085b90000000f16ee00007c3c5b98]
namespace Cp9u3d7
def R := chunk book p9u3d7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0x21b00b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk book p9u3d6 p9u3d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem c0 : R 0 8 0x43d0170d80001680002e1380002d0061381680202c00000 = true := by decide +kernel
theorem c8 : R 8 1 0x21b00b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk book p9u3d5 p9u3d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem c0 : R 0 8 0x20080080408600c0080208600c0480300a00c008010042c40080500a00c028010060105881700204408059002004008010020040809b006004008010201bc088090221e82c = true := by decide +kernel
theorem c8 : R 8 8 0x2024088080860240380808600c0480309c1640180509c10c0180309c10c0880902010d218553f205800a0010a0040000100600037 = true := by decide +kernel
theorem c16 : R 16 8 0x4008010020040080810a0040080100601037811012004008030202140b8000062202c802006008218170020440805902005c018090060082c = true := by decide +kernel
theorem c24 : R 24 8 0x1012004010430121cc088080b2024038090e41640086c05a0000b811022044048010060404d8090120202180301200821 = true := by decide +kernel
theorem c32 : R 32 8 0x200c1500b48a058028541364b40200b008164020050060002c8010060140200900801c0080018e00c368020081640886c05a4b40380700c1640086d0060002c = true := by decide +kernel
theorem c40 : R 40 6 0x80500a0100680402200c010b109e2680882916c0380109b00403c0b8020b201402802016004038030042c42782a01a91c0b0090a826c0184f0562145a81600e44858 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 8 0x100e02c0100700e0040180502e004940002120140280300601402805002014028010080140280100e004018050086e40080100200400831002004008010020040080b00201001801002004008050147ec0180300200c0180100800c0081102600402805006014018030060040180b0160140380300494c0380b00e01c0180200205c010c70220440300100e0440381100e0440580b00e0440385102201c1181100e02c058c702201c0580700e01c038070a214176803002004398931822e44683b1a24a87980300600c018010061cc0083b002304009dd0024e40083b2567c8d1 = true := by decide +kernel
theorem c8 : R 8 8 0x10220040081d00200c008110260040281001200c0381900a004008030022243f80b0060440080100a044008025820140181900a00c028050160cc01805020024018050020140280500a0140280500a014448044a60140180500a0140180500a0140080100a0140080700a01c0280434600c4480701202c0580b01602c0580301602c0180b00601c0580b00e02c031e500a0140080500a0140280100a0c4018050060440080300a0040580500a0140e1fb00600c00803006004028310020440980100a0140180500600c0180100602c0380b016004002530020000380502e0145e93901601c4c89700e0289a80500600c0080300a00c0080400a004088130020140280300a00c0180300200c0380700e01929 = true := by decide +kernel
theorem c16 : R 16 8 0x1006000088010020400780401a1b06e00f0060140181900202c0480500e0040180300602c0380100a02c0f80101602c0280100a02c188064fe0140180500616c0080300600c0280300a0040281103e0040580500202c048090220140223d0060040080b06200c0580300602c0080a01600c018110020040080100a004011fb00600c018930f21fc898592720b06e80100600c3f8ab2961642c00d05c3700680300600c0580b00600c0180b01402c0380101602c0580b01600c011cf00600c04803006024008930023cc009130021640000b0160c8c6 = true := by decide +kernel
theorem c24 : R 24 8 0x40380b00601c038010060140b80002a2208480701600c03807004054010b10220440301500e0440381100e0440580b00e0440386502201c2881100e02c0581100e1440580700e01c038070a214176801002004008010020240285500a1540283300a3c40582100a0e0d18030020040180100004c088050aa0142a804012014fc007042014141b900a00c02805006014028050020140280100a0440f80100e0140180500a144021fb0060080980100624ca589502c0441d92a212000098553ee1547881601e0e063 = true := by decide +kernel
theorem c32 : R 32 8 0x100406c0380901602c0080b01602c0180b01600c058030ca02c0380b01602c0580700e02c058764d200c6780701202c0580b01600c0580b00600c0580701602c0580b00e01c051e50060040580100601c0280b00202c0180d01602c0580a2c20040180d00600401801002004008010060040280100a0480c80402e004001e403200c028030320040580700200c0180301601c0080501607c0080b0161dc0280100e02c288044d20040180300602c01803006004008050160040080629405c0180300602c0587700600c0180b01601c0080b01602c0380a34600c01803006044008fd002904008210022ec0182100e0e0bb = true := by decide +kernel
theorem c40 : R 40 8 0x1180100202c1881102202c038050160040080b062024058010620140080501202c0580100494c0001f01600400806042028588110120400f93a03806c598210703740401d01201c0480701201c0480701202c058070123840580b01602404809012024048091c23840480901a024048e05da024018010060240181700a4ec01899008424038030064ec0480701201c0480300201c0381100e02c0880700e01c0380700e01c0322700602c01803006014008100360046701821200c0580300600c0001b00005863 = true := by decide +kernel
theorem c48 : R 48 8 0x4028010f635c1588f1665842c82e1ba0140502502e014058071780840380b1322588f80100600c0280100600c0102900200c0080102e00c008030020340180300200c5e0271322592980102202c0b80403e0040389804a0140510900200400801022014378050960141480506e01c108040085dc058010120240280b0020401180403a1e88480100a0040080100200400801046004008011c2014008050020240180239e0140281702c08c8782102e0e063 = true := by decide +kernel
theorem c56 : R 56 8 0x80500a0240181119a0401581116e02c108110660141c16100200400813002004008010020040080100a01c0280100a008c680100a0440280100a0440280b00202c0580102201c038070020340880700e01c0881e44e0140280500a0440281100a0440280500a0440281100a0440280b016044028130220140880700e0140e811020b040280501601c0f805022044088050160288480500a014048010224d40888f0222dc059fb0223c4028382ee0143d8b705623c878371e20e0638110120243d8b713623c5b8b31660e079 = true := by decide +kernel
theorem c64 : R 64 8 0x100a02c0480b022044028110020140080b0163cc0580b0205dc008030020040e8030060040081d00202c0280300a00c0181100600c0180a3ca00c0180300600c0180300600c0180300600c0180300600402802346004008010020040081d002004008010020c40281100a0040180234601402801022004028050020140280100a0040080300a000bb8010020040080100201404805002004008010020140580500202c0080500203405801062014008310160295581100a0440080502202c0080500e0140380605a0140180700e01c0285039e00c0280100600c088cd0200b4088b70160840883300a0e0bb = true := by decide +kernel
theorem c72 : R 72 8 0x80301600c018010000c4000b10040c40380901602c0580501602c0180b01602cfe80300602c0380b01602c058070161440380a4d200c008010020440284300a12c0282900a0dc05821008008bb80100200404805086014258050520141b80b0420101716100600c008030060040202f0020440980100a0140180500600c0180100602c0580b01489c0180300600c0280100224c008f300235c008330020cc0591231a0140280500a07c088050220140880500a0140f81100a0440281100a02c0581100a0440281100e01c0281d0220416b80b00202c0080b00a0104d = true := by decide +kernel
theorem c80 : R 80 8 0x20044288511e2281b94b05c2c01b8010020040080101602c0480500202c0580b01202c0580a31a0040180100616c0180300600c018010020040080503a00c05801002004018090208440280500a0140481119a0401a81116e02c108110660141c1770020440880a06a0040880103a0440880502201c28801022044038110220401981100200c082530220040880b0a2024008110161440880b0167fc0380500202c0884100a004038010160040180a4d200c04809052330198b606006c1c0dd0000cc0480900202c0580101602cff80101602c0480b0160240180b01202c7080b0160291e = true := by decide +kernel
theorem c88 : R 88 8 0x390060440180b0221b40180700a0107980700600c3689b1563344d8ab2760e0798050da0ac4282b02e6345582e18e6340086d0160083780700600c5580900e00c0380900e01c028070221cc0581100e01c0380700e01c0380644e0040280100a0140280500a0040280100a0440281103e0401b80500a000e7805002004008010020140280102202c02805012000a580500a004028050160440080100200405805002010a5 = true := by decide +kernel
theorem c96 : R 96 8 0x8030061382098c06e5841000d05c3740003d01605c0080607e004050c70220240887a07a2a81d0311660841c0f30100ec0480701201c0480701201c0480b0167f40380901602c0580901202404809012024708e1012024708090121017680500a1ec0b8171162cc1085905c3740180300600c0080312600c6680326a00c0b8030aa0141c17700a1b40282b1560ac0b0393ee0e06e80500204c008050020140280500a01400039022004c680500a0040080500a010fd = true := by decide +kernel
theorem c104 : R 104 8 0x86c09a2ac4702208a1541c0b100a004018030060440c80100411c008050220002080500a00c0280c096010241fb006014270460701141b82001e0e06e0450020440081d00a004008010160240280b02202c4880501602c9e81100a024058e102200401811010a540180900600c0182b10a0b45a03e042448848090da0440889a0860a45b03c03e0e079809012024360431540cc4703a03a0e0798010da0040182b10a35c0b0410fe0b879 = true := by decide +kernel
theorem c112 : R 112 8 0x8020b20082882b10a0b45a05604e4487980300600c0080900205c008ff002084009fb006084058382ee00c008010060040004f022014158040aa0141480516c094108050a86e40280500a014048030060444981006a0444780b1fe0442a80507068c018030220440181100a0082681100a00c088040860440481104e004008110220402a8110220441327f00013c008030562146b816096344950f300600c018000a600828801056004428011ae0040b8000924ac1d1a30da0002782a09a2dc0b0470aa0e06e = true := by decide +kernel
theorem c120 : R 120 1 0x1002004008000a41640282b00816c0282900a2d81482100a150c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (cs c120)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 8 0x201c0380800e0240380900e0240380902601c0680901e0240380900e0240385d0280140481300e0340480f01e05c0380902a03c0481301e03404809012024048130120340483d07a0240481502a0240a814a2600c0180300600c018030060340080300600c0180300600c0081300200c01803006014018030060340080301602c0983b0263040987f0262e41298508e0b9ef80500200c018010060140680102204c0080102204c0000300a00c0280300200c008030e63b40580702224c088c10221fc088b911a234088470220a9d980300600c018030060340180300200c0680300600c018030060040980100600c0100100601401803006004018731da04c1d81318204c3f8133ba4e49c82b058fd40180301a00c018030040080080300600c01803006004018730020ec0083b002304008b90022340083b1a20b96080100200400801026004008010160140080100204c05811012014008051f2014c38051720144680507603c238010f0bb40280b00600c058650160040580101600c0180500600c0180b0320ec7c80f18203c5c80f11a03c1d80f08e03c192d700602c0580b01600c018013b63e407a3b01e1fc078b901e44c0793901e760f2 = true := by decide +kernel
theorem c8 : R 8 8 0x20440080100a004088050060040281002e0140381f00a0440281107a00c088030220040881302201cbd80100a00c0080100a0040880501e03c0780f0220140981102005408805026044088269760240780301200009801012014018010020400780502e0145e88d0da2f44c89600e1c91381102200c018010020140080100a0400680500e07c0281100a04408801022004088050200440080100a004088050120240480900a00c088050260440883b0220140981102209a3180700e0200780900e024108070b60240380801a01c0e80f01e0240380902a01c2d8091c21040481500e0740480f01e05c0385d01e01c0481501c02c0486301218c0480901209c048230120540481502a0840481502801404814b2e0140280500a0140c80503202c0281100a0440f8050260140280502e0140c80b00a0440281108201409805032014328110160440281103e0141880b10602c418110b60142080902a3840588301620c0881f0221029f8030060040280101e0940880500600c0780501e0440280f01e05c0180100203c0280f2f600c018050020440280f01e03c9c80f0061240080f0460040080f01e44c0781100a04c0780f1892940280500a00c018010060140283d00a0140180100802c008110260040280500a03c0281104e00c0280d00a0400480300a0340280500a0140180501a0140897b00600c0180100603c0780f01d2ec038070121b40480701201c0481900e0340480701203c0480701201c0a80903201c2d80900e0240780901e03c2480701a0240a80f01202404819012034048090120540a80904e08c0480902a05268 = true := by decide +kernel
theorem c16 : R 16 8 0x100602c0580300602c0102101600c0580b1f624c078f301e1fc0791301e0ec0793901e0b11e81102201c9480702201c0880702202c0580702201c288e100e0440380b0160c40880b02201c0380700e77d1e815348064198151e205457815040e74088030b60440181102203c1980302200c2d80102204c0880603e0040180d0220040881100201c0e80100a00408813022044008050200740280703e0140080100a0044487f19e26408805022014084e70060440881100200c2d80100a004018190020140801b00a01c0f8050220140880102200402811002004028010220140480901202408809022014098110220ec08805026044088268f20140280507a0100e80500a0440281100a0400d8050620141e80507a0140280f00a0442081f0220f40282500a0640283d01e0cc02849022174028190220140880502209c0282501e0380c81002e03c0a81107a0441355500a0640281f00a0140280500e0140880502207c0281300a0640281f00a0cc0281900e18c0281f02216c0281f00a014088110220140881f00a04c0780f0220140881f00a0c40883d0820440f8070ba0440f81103d4fc088110220440381100e074088070320440985d14201c0881102201c08807022174038190220f40381100e0440381100e0640881300e0440780f0fe01c2e80f01a01cbd80f02204c0980703a074038070b616a948031320040080901600c0780101e04c0080f01c0640480f00603c0080f04a0040180d01e00c0780309203c0080101203c0780f01e0140980900218c0780f01e0240480f01e76231 = true := by decide +kernel
theorem c24 : R 24 8 0x8050040cc01802062000128732562aca589502c0b8a50310020140080b06202c038010120040080100202c028010160c40580b00a02c038510aa5740785501e0cc078f101e05c0702d01e0e1ad80100200400801026004008010020140080100204c0580900a0140080b012014218050660142980502e0101580f0760043c31805e00c0080100a004088030b60140180101e0381680501c0ac0781100a00c0180301e004078e701e038148010120040080100a0040880f1220140780f01c08c0780f1a603c0880101203c0a81101e0f40880f07a02407814b0200c018030060040180300600c0580301601c008e70021e4008e70027840088d00239c0790a4a60140580300602c3280b00202c008030140840180500600c0180b03200c0182b08603c3c80f12a03c0b80e05203c1d80f064c640380b006028138030040943f8ab0f21fc2c85911a0b8b002500602c0080b016004018010160281080b01602c058071f624c0787901e1fc0785901e1640702301e0b955 = true := by decide +kernel
theorem c32 : R 32 8 0x80700e0201f80900e024108070b60240380907201c0e80f01e0240380902a01c2d80902a01c0e80901e03c0b8070ba0240780902a03c1c8090c602431809012024138090460240a80902a0501d80902a054578090295540080100600c008030020040180301e00401801002004008250060040680100a08c0180101a0040081700600402801006004068030060040180f01e03c073df00e01c0403d01201c0480d00e0340480701201c0480f01201c0480d00e034048070ba0501d80900e0240780f01a01c0680902a03c0481501e0240680901a024048090120240a815012054048149a20140180300200c018010080e4008110260040280300a00c028030060040180b01602c058111260443c8110660444a80f040c640280300606401801006014068030020101b80102204c0003300a00c0280300600c0080312c09c0580700600c088930221e40801f022250098210220ec0882a7ea00c08801002014008110060040281006a0140381f00a04402811022004088010220140080100a004088071220140480901202408803022044138110020640881102a044028128c60040081d002004008010140e4008010080dc0080100200400801002004008000624a40285500a15402855008074028f001e084028386b60140080500a00402801002014008050020140e80700a0040085b02224c088550220cc088f1012084080350220e16b = true := by decide +kernel
theorem c40 : R 40 8 0x80300600c018030060340180300200c0180d00600c018030041040080100600c0180d0060140680300600c0080100e01c098fd02622c098210262ec1088d0460ba0580300600c0180300600c0180300600c0180500e004008fd00222c008210022ec018210060840482e4fe00c0185b00600c0180300616c0180300e16c0180300600c0180300200c01889002084008170023fc008210022ec0182007e0e19780100200c0180100600c008030001040080300e004018051fa0147f8050420145d8010420241c801040a540180300600c0186500600c0180300600c2d80300600c018010160047e8011fe004108010420045d80304203c1c2d70220440388900e0440381100e0440580b00e0440381100e02c0380b00e02c2880700e01c038e91fa0551f8210420545d81515e0541035b002004118010020040080104a00c0080d00202411801002014118030020340080100200c0180101a0140080502600c0180207e0040180100205c0180100600406803006004018bc07a2644b4bb002004008010020040080104600c0080d00201411803002034008030060040280100600c0180700200c0080300200c0180300200c0380700e019ce = true := by decide +kernel
theorem c48 : R 48 8 0x20240180327602c0480101604c0080902600c0480b00600400807010154048070020040480901e01c00801012024048090120140980900203404809012024048088160140181900a00c0280500a0f40080301a0140181900a01401819002014098050020140080100a04c0880502207c0080500a0040005300a0040080100a0047605100a014098053ca22402805008122738020a60040081100a0240580f01e03c0080f00a03c0780301e03c0783300200c2480301e03c0184900a03c148010020440280901e03c0780e09e03c0282101203c0a80f01c1340780901e0240881501e038235290060140080100a004018050020040780500200c0280500a0f40080303201401819002014098050020040080500203c0780500a04c0280f01e0140280500a0102240b0041440080101202c0180f0020040780e09e0240780301e0040781300200c0c80f0061240780f006124078010020240780f01e03c028130120040680f01e0240780e0960240780e08523c019e500a0040480b00603c0780e09a0140080f0260240780301e03c0180f006124078050060640080f0260140080901e03c0780f01e03c0480901e03cf180900a04c0780504918c018030020140980100a044028030060040780f0220140780f06600c048110220040780501e0cc0180300a0040880501e03c698010060340780f01c12c078050460440783d01e03cf180e94a0040080100012400801002034008050020140981913e0040680101a004008010020040280e08e0140980101a004068010020040680d01e0002280504604c0080100a0040281307a2a40080d01e0382180502604c0781501e0f2cb = true := by decide +kernel
theorem c56 : R 56 8 0x8010020040080b0020140180100a00c0180b00a05c0288b00a0cc0291100a0840788d00242929801002014008050020040080f00a0040280100a0141980100a00c0280100a04c008030020040280100a0040780f00a0140980100a08c0780f01e014028050260140282486e0040080100200418801002004008010160040281d0020040080100202c0286f00a12c0283900a0a40283701e0840200a60601c0580300e01c0105b0041749d88a0a22cc1088d05c5840881100c16c0381100e0440381101602c0381100e194088070a20440380b0160440385101601c0380700e01c288500aa19c0a05809e0cc0a8b302a0840a8387ea0440880711201c0880702201c0880b01601c0880702201c0580b02201c0585100e01c0380700e144288e90ce054f404d0660541b815042054d239d00a0142080300a00c028030320040281300a00c0c80500a04420801006034028010020002b805002014029a70020140080502601402801002014008013ce4ec02801002034c588900a0140281300939c0480300415c0580900200c1080101208c0180902202c3780500609c048010120140480702e0040480501e01c00801022014048090120240405501201411809002084048091d202404809012044138090220e294 = true := by decide +kernel
theorem c64 : R 64 8 0x40180300600c0180301a00c0180100600c0680300600c018030020003380300600c0680300a034018030060040180700e04c3381306a04c168130a608c100110b102c028030060040180100a0140280300600c0380300e0443781106a0441681112a024108110560441d27f00e02c0180700e004018040c20002d8880d01583205321c038c68030060040180300600c0180300600c2d80300600c2880100601c0082100018c008210022ec01821006084048385ae014028030060140080500a0040206700a00403801006014028110de044258110520441b80904204006805070b04050650160240506301208c0580901612c048270160240580f01c17c0481501603c0588301e12c0780f0160c40583101602c058510161040580b01620c058831041640584101620c058831067a4058830160c43280b0a202c4159700200409801002004008050260040180100a0040206100200c0189700a05c029a700a22c028b300a0840b88d0020b97606100600c0586500a02c0380300a02c0880100600c0586500e02c0186500200c0580b02e05c0705f01e0cc0791101e0840781701e0e1ad = true := by decide +kernel
theorem c72 : R 72 8 0x80100204c0080100200400801002004008050081c83780300a35c029ed00a23c028b300a1a44a8b90020b95507300a0440280b08202c0380500a0140580501602c63807016014188110160140e83720203c4780f16e03c8880f06e03c7880f070d140080100200405801002004058050060148080511e0146b805222014f580f3c20048522700e02c0080b00e000388000de2d41588f16a2cc5985905c5dc0881100c1c40381100e0440381101602c0383102201c2881100e0440581101631c0880b02201c0380700e0dc9a81511e2dc5b81516605459815070ec8378010160140580b18e0040280b016014028050160ac8080f11e03c6b80f22203cb080f0b203c1727f00600c028010020140980300a0440f80100200c008000d2014008050020141280500a05c008050020140980100600400805002014009e60ba014028130020141198b112010368040d60140281300a0141251300a00400803006014008010060040080900a0040280100a0040280100a0040080100a0040280101202402805026004028230120240080300a0140980500a089fa = true := by decide +kernel
theorem c80 : R 80 8 0x1002004008010020040081d00204c0280b00a004008010020040081d00204c0280f00a0040082504a03c00805002014078050021240282701e3ac028270021240e98101e0022680100200409801026004008010020140580500200409801026004008010020140780500203c488010260140f8010260041282501e004128050020140707700a0f40084901e002318110220440880702201c0881f00e07c0881f00e0440881100e0440381d02201c0f81103e01c0880f01e0440981f00e044038091e601c138080f62403c80902209c0380703a01c4880712207c504d100e01c0480701204c288a900e07c0489100e0240380900e0240380903a01c0f80900e0240380900e03c7580702603c070770123cc0780900e0240a809026024138270120240a80901123c0680d01a0340680d0c616c0981d01a0340c80d03216c0981d0320342484904e0341380d046051348010020040080100204c0280100a00400801002004028040ea014008010020440080500202c058050020340280103e3940f88f03e2d41e96112a2e40982e7be0140281f00a0140507500a0140881f00a0440280500a01402811022010390710222dc0882b02223c088b721e2ec088f100a0e19781100a0440880500a04402807022014028510220140281d00e4d40388f00e37c048bb00e0dc038f10220e155 = true := by decide +kernel
theorem c88 : R 88 8 0x2014008050220040281108200c0080501600c008110020440808100e3340308300e2dc0782100e0cc088390220a16b8030020140080300a0442080500a040408030020140080b00602c0580300a0440281100e57c0307b00e35c0782100e0cc038330220b9ad8010020040080100201400805002004008010020140207f00a0040080100a0040280101602c0280101a0140881f3de0783c81f16a0f4108330fe04c173c90020040580b02204c0080500a0140080b05a7bc0707701e2d40783301e0cc0787f01e0b11e8050020140181102200c018010020440395f00e3cc038d701e0840397b00e0cc0883244e0040080102604c0080100a014028010020040081300204c098a90020040280500a00400801022004098050020040e80104a0140f80503e0140f80102601404805002034088008c600409801026004098010260144880503e0140f8010260040081d0020040081d03a014028050020040080100201402805002004008110020140080500e0140085b0220021b80500a07c0280503e0141880502207c0e81100a0140280500a01c0881103e0140981100a0140280700a0440f805026044028110120440f8040fa0440281300e0140881f00a07231 = true := by decide +kernel
theorem c96 : R 96 8 0x8050260140f80500a0140281100a0440281100a0140980503e0141e8050260440f8270222440281300a014088050220140880501e03c0881f00a0440281103e01c0f80700a0740881091e0004880500a02c0580101e0140781f00a0040980f01c23c0080f0020940780f0020140280b01e03c0881f0160140981100a0440880f01603c4180b01e03c7980f01e03c0544d0020340081d002004008010020040380100a074008190020340081d0002340080d00a09c0080d00e18c0081d0020040280100a0440281d0020640280101e03c0281d0021940281d00216c0281d00e1727e80300600c0680300600c0180300600c0180300600c00811002004af8000fa00c6f80304200845803066044172c100600c0180300600c0180303200c0180300600c3280100a004f880011200c6f80304200c148030660441c2ab0020040080300a00c0080300200c008010060040180519a010438011be004108010660441c8010509fc0e81c1120741181c10e1441381d0460741181d04e1741381d04a0904208304a09c1282702a08c2684d02a0516080300600c0180300600c0180101200c018030ca00c0186500602c0580300600c0180101602c0180b006194148cd048214248b70920cc248330520e1d9 = true := by decide +kernel
theorem c104 : R 104 8 0x20084f8050020240580301e03c0709d00a0040480f00603c0780f06600c0780309203c028030320040781300a0040480f0220440780f01e0240781501e03c0480f01e0ec0480502603c028129760140280100a0140080506200c0280300a0040180500202c0280500826c0884302212c088290220dc0782102005c0283860600c0180100600c00805062004008041360140280300a00c0080300200c0580701602c088430220d40883302225407821020024080146b600c0180300600c018030060040180300600c018030060040009900600c0180d006014018030060040180b01604c2181306a04c168130a609410097074f240280b00200c0080301602c0081100600c0509500a00c028033e624c078f301e35c0783301e0cc0784701e0c96080300602c018030160084a80700202c0280d0020041689301e3cc0782d01e2d40783b01c12c079124fe0140980503e0140f83c1260140980703e08c5480503e0440f81f02207c488a300a04c0280503e0140281f0222440281103e0140f81100a0140281100a0440281100a4a04881103e0140880502201c0380503a0440855500a0140281f00a0140980503e0f45181100a044028310220140280500a04c0281f07a28c0880502207c0281100a03c0708f022244028130220140782501e1740281302604448805026044078f301e0104681102207aaa = true := by decide +kernel
theorem c112 : R 112 8 0x805006044068030020040180100a0140180300200c0380300e0444981106a0441681112a024108110560441d2c100a00c0c8050060140280a15200c028030320140280100a0140281100a014020a300a0441481119a0405381116c14c1081003a0141c35b00a00c0280500a00c028010020140280100e0140380500a044668110960441481106e024108100360141c2ab022174080a70220440381100e0440384b022104038110220740885d01c2940882500e08c0885d00e0540885d00e0440381100e1440883d00e0440780e14201c2580f10601c078070a201c2e80703a16c0385d00e172aa8050060140584101200c0280b0060140584100a02c0593d0220040180b00a0c4008030160a46680e14a03c5b80f06603c1980f06603c1c37100602c0180b0060005180105a328488b413c1443f82e2c20085180701202c0580101602c0580301602c0180b0164f40180701602c0380b00e02c2882919a0385080f16e0384e80e09cc640080b01202c0593d00a02c028050020140180100602c0509505a32c0708f01e35c0783301e0cc0787f01e0b960 = true := by decide +kernel
theorem c120 : R 120 8 0x100200400801002004008010020040080100a0005780300a2140288500a23c0288b0082d4a58c10020b94a8050082d40280500a04c0281100a0440f81d1520140981100a0140980500a0140981301e0105981108207c088050260140281100a0440f85d2120140981100a03c070ad02207c0f81100a03c4180f0ba03c020ab02207c0881eb2e004008010020040080100202c0280300a30c020b100a23c0288b0082cc078790024291380500a0140280500a0440281103e0140981100a014028041620140381f0460140281303a0440280500a0440281103e0140981100a03c0781103e0141881100a01c2e81f00e0140e81103e0440f4d101600405809016004000af10a2104888f11622c3c82e2c02bc0080b00a0040280b0160140580500a02c058351860384780f11e03c4580e15a03c3c80f05c9a40180300600c0181900600c0180300600c0180303202c00803012014008c30002340088f00222c000ab00211c078785da004008010020040081300a004028010020040080100a010548050020040081300a0040280101602c0280100a0440f8cb03c24c0f8b507a0841987f0260b9ef = true := by decide +kernel
theorem c128 : R 128 8 0x10020040280500a0040280100a004098010020140080500201c0286f00a12c0282900a0dc028390120840285458200c0180300600c0180300200c0180303200c0193f00a00c0180301a0040281102600c6180319a00c8080302e00c218032ba0ac1c34500600c018030060040180300200c0180318600c4980320200c0b8032be00c7380121489c0280300a0140180300a00c028050060040380100a0446181119a044668112020240b8112ba0141c27f00600c01803006034018030c600c0480300600c018030064fc0180100e00c0180300602404809012004048651263346686526a194338650ce0e41c3b300600c0193f00600c018030060040180100600c0280318600c6580320200c0b8033ea00c4982b05c9fc088030060140c80500a0040880300200c0280900a00c088c30225e4089010221bc058fd0225740283852a004008010020040081300a004028010020040080102200402801002004098050020140080b016014008110020640f88503c24c0f88f07a3fc3c8c10260b9ef = true := by decide +kernel
theorem c136 : R 136 8 0x10020040980100200400801002000618010042ec018010060040c80100a0ac0288500a7b4029a70083045583b0020b9760c300600c0280b00a1b40080100a0142582906e0585f8542ee0140180300a0106080500a0040181900a00c0280502207c0080301a0005f805002014008010020040280500a0140883d0020140881f002014000b900a014028010020340481100a0040280502601402812a26004008010020040080100a0040080100201c008050020440286f00a12c0283900a0a40283700e05c02854556024018010060085e800176004158851960ac5593b1560b8bb8070060085e80900e0240380300e004038070221b40581100e01c0380700e01c0484b0520a4048370102dc040545ac2ec0086d01600c1a82d0560585c8fa1e60240180315602c0480301200c0480501607c0080902601c040b700a0040480702e0240280101e01c028010120240881101202404809012024048090120140980900a04a1b = true := by decide +kernel
theorem c144 : R 144 8 0x801006138680ba15c1b8630ce0483706780300600c0580b0ee00c0180301602c0380101602c058070142e4fa80e15a03c1980f2c203c1080e04603c172d700e02c03807006008650c70043345588a13e2cc1085905c5dc0881100c32c0381100e0440381101602c0381100e144088070460440380b01631c0880701601c0380700e01c2885016e19c0a0c813a0cc0a8b302a0840a8387e831c0580100a02c058c700a02c0581100602c0280501602c0580b02e05c0788b01e0cc0791101e0840785901e0b96b80300600c0180300600c010c500a00c0180300600c018030020040180301a00c0180500200c01801002034028010322140c8cb0323940c9051260ec0982e7be01402827006014018050043140280500606402805002014020c300a014000bd0020140882b0222ac088cd0220a82b817022154028386b600c0180300600c0180300600c138030060140180300618c0280500624c019f10064d4018210061bc018930220e16b = true := by decide +kernel
theorem c152 : R 152 8 0x1be014088050161040280500a02c0581100a02c2080b0164f40480b00a0c40880900600c258c301c2940788f01c17c070d901e154078386e20040180d00600401801002004008010060040280100a0486d80419e004008041ba0106080416a014348050400bc1d80105cc606d80300a00c0c80101601c0080300600c058070020140581f00202c0587700a0040380b0a20105f84301c3640783301e0dc0782101c0b40783873a0040180300602c01803006004008050160040080700a57c020b300a0cc029eb00a084078e70024293f80100200c058010020040580500600c01803016004028930082c4028d700a0cc0283301e39c0090a4fe0006a80b0003440080700c35c1588505a2d06605d0fe0b8bb811012024270d417834851070194168798081a60240380900e0240380900e0240580b00e02c9e80701602c048090120240480901202406809012384258921402144188f1043244105902a0e1d9 = true := by decide +kernel
theorem c160 : R 160 8 0x80300600c018030060340180300204c0180300600c01803006004000f100600c010e300601401803006004018721de04c1581310a04c168131681ac1082b074fd4008010020040480418a010748041520103a80a1da0101c17700a00c0180500a00c0080300a014008050603840080300a0006a80500e0140e80500a01075811056040738110520445b0690420442a805070e1c0280300a014018050020140280100a0440f80100e0140180500a074028110de044258110520441b8090420401a811070c0c0280500a0287480500a0441380500a0442080500a014028050220106f8041a600c018101ce0445581014e044470651fe0442a805070d6c028110220140880502201408827012044028051c20440280300601c4980611201c4780a0c601c258070aa0441c2d70020040180300200c018021c2004008010003440180101a00c010e500038c0282b00a214028d700a05c020dd2560ec0082e632004270e0184378390601b40c063 = true := by decide +kernel
theorem c168 : R 168 2 0x200c0180300600c018030060040c80300600c018030060087680100600c01803006014018030060040980301602c099050263fc098210265841098504a0b9ef8050020140180100a04c0180100201418801002010750e500a00c0280300200c0080301601c390d70220ac088850220b4089a00da084088470220a9d9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (appendSafe (cs c112) (cs c120)))) (appendSafe (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))) (appendSafe (cs c152) (appendSafe (cs c160) (cs c168))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 8 0x10120240501d0160240582101218c058310120ec058410120540501b01209c0583f0160240587d01218c058310121840d019016104930170121840587501209c0583f07e05c0486101606c1f88d07c0540486101606c1f013016194058650160c405831016104058310161440584101606c0d82101606c0d88d01606c0d01101606c0d82101606c0d88d01606c0d83b01606c0d00f01606c0d84734200c0680d09a00c0680301a00c0680301a1200680301a0140600a01200c0680300600c0680d00600c068030060340080301a00c0180300600c018010260040180300401c0180500600c018010061cc7681307604c1d81318204c3f8131722344684705d8c40180300600c018030060340c80100600c0180300600c0180303200c0680103a014018030060340180303200c0681100600c0180303200c0681909a00401809012004098050460741d81d1820743f81d1720c44681d07611c1759702604c0981303a04c2881303e04c0981200a04c2e81303e04c0e83103e1040f81310620c0f8311463e43f87f1462e44688d24211c528786e200c0180300401c018030060340180303200c0684913a0040180301a00c0180300600c018190060340000501e00c068030060340680e00600c018030060640180d0922740080301e3140780f07a03c0a83b1f21146084530e1145c84511a1141d84705d8c40280500a014028050220140881900a0440980501a0f44e80500a0140281100a0442e80502204c0282500a0140700300a014068190220140880502204c0280d01e0380081107a03c3183b1f21d4608750fe1d45c83b11a1d42387507570c038070121cc0480701201c0480701204c0380d01203c0480701201c0488300e0240980703a0240780f18a01c0780701e0f40380d0120240480901204c0480d01208c1183b07606c608db30e06c5c81b30a06c1781b0755ac038070123b4048070120340380d01201c0480701203c048070120344186b00e0340480701220c0385d01203c0784907a60c0380d01e01c0700100e0240680901a02404809012024118232b63e40d8c10fe1fc0d8b90362340d88d03611aec = true := by decide +kernel
theorem c8 : R 8 8 0x7e0140880501e0f40180300200c0281100a00c0780e07a0040703b01e0140280501e00c0703701e0381a8030220140783d00600c0080301e03c0703101e03c6280f01e0240a80f00a0940781107a03c0481505610c1f87907e0cc1f89507e05c1f038c6200c0180301a00c0680300600c018030060040180301a00c0680300600c01803006004098010060340180d0061240180d00a0341e8030060081b80300a0340180d00600c0080301e03c098930261e4098590261fc0985911a2342b82eb860140280500a0140281100a0440c80502204c0280d07a2740280500a014088050220141e8110260141280500a0381a80502216c0280d0220140880502204c0280d01e0381781107a03c3180501a034158930ea1e43a0230ea2500a8170ea0ec3a82cc3601c0380912e0240380900e0240c80701a0240380901e0240380900e0240c80703a0545280910601c0480f01e01c0481501e034078070120240481901203404809012054048150120540a8eb1f206c608ef31206c5c81b04206c1d81b08d764038070100cc048070120340380d01201c0480701203c048070120340380d01201c0488300e1740480f01e0340380d01c0c40380e05e01c0480d012034048090120240481502a0240a80902a3ec4981b0f21fc3f81b0b206c2c81b11a06c175ef00e01c0487301201c0480701201c0481300e0340480f01201c0480701201c0a80902601c0e80901e03c6280701203c0783d00e0340480901202404813012034048150120540481502a0bc2181b06a36c1681b0d20680881b07606c175c300e01c048ed01201c0480d00e0340480701201c0480f01201c0480d1061ac0380d01201c048070ba0501680901e03c2483d30601c0680f00e0240a80f0120340480d012024048090120540a80902a0240a95b0ce06c3c02106606c2981b08e06c1081b07591c088110221d40802b0220440381100e0740881300e07c0881300c0a40883d0221f4088750220440381100e074088570e809c0381f0c00940885700e1d40885702216c0887507e0cc0887d00e1d43190302204c3a87f00e1d43002302204c2d8c900e0440381d02204c0381f02204c0385102215c1f8ef07e1fc1f8db07c0840301f07e06c0385103e21c038750ea0ec0387503e0b4038510ea21cd0 = true := by decide +kernel
theorem c16 : R 16 8 0x4038070123b40480701201c0480701204c0380d01203c0480701201c2e8140aa0240380902601c0681509a0240780902a03c0480f01209c0780d02a13404809012024048130120340482304656c7e81b1160841081b17606c4681b08e06c105ef00e01c0487301201c0480d00e0340480701201c0480f01201c0480d00e16c0480702a0240380901e0242480f01a0240780902a03c0480d012034048090120240482304605c3781b11636c1081b21e0680881b30a06c1756b04608c1805306208c18821046134200510820bc1184d062114188230621c41184d0821802784110208c2683108a1140b82315a0682684114e114178310d60c4358410621042f8310d606c1081a09606c2381b05d4fc0280504e0140280500a0382480500a0441380300a0340281008e00c0280d00a014028050060440c80300200c0280d006004020430020440980007e0140180500600c01801006258198731da044158111560443c8100560444a01d04170c0281100600c00803022014018050201040080703a0140281100a044018110060440281104e00c018010060240480901200c0881900a0140a80102204c0280504601c498070f201c1980712a02c1080608944c0180d0060340180d0060340180d006034018630060340280d02600c0180300600c0180d00600c0280d0060340180300600c0180300204c0080300600c0180500600c0180100601c0381307604c1d81318204cc48131720ec1082705d70c0e81d04810c1181c0820741381d04a0941181d02a074139750be08c1203d0ba0f40e82704609c118150280b42a95d10e1501383310e3c00c82110e0e1e481302604c0981d0261440981f02604c0903b0261440981f0260741881f08207c0988310607c1882714a5d45186604a0cc5185202e0849083b14a1e1d9 = true := by decide +kernel
theorem c24 : R 24 8 0x2014208050320140c8040e60141e80508201409819042014098410be0442480533e0440f85d0ce014098190be0140280500a014098050260440407102207c028130221040282300a0140281700a04c058050221040281302215c0282300a04c028130220140881f00a04c0884100a0c4059cb0141bc0884103e17c02831026084058eb0160bc0881b00a0c40884103e17c0884103e0bcaf80500a0140c8040da014028050260140981100a0440f8050260442080504a0140c8050ae014028050260140981107c1ac0881f00a04c0884100a1140281900a15c028570ae0cc028130323241f87d0081a4088570b6324028130ae0b40281300a04c0880502207c028130221040284507e7241f06702215c0f82100a0c42b8a707c1941f8ef02206c1f0630221040f8a702215c2b0612be00c0680d09a00c0680301a00c0680301a18c2680301a0140682709a00c0680300600c0680d00600c0680303200c0081300600c0180300600c0105b00200c0180300600c0280301a00c018010063b43981304204c0b81311604c108131760844605305d8c40180d0060340180d0060340180d006034028270060340180300600c0180301a00c0681900200c0180300600c018030b60040180300600c0180500600c0180100601c0381302e04c8281311604c1081317618c1005105d5ac008010020040980100204c0080100a0340c801002004008010001640280500a04c0080d0020040080102206400805026004068120be0040081100a0140980101a024048050260002e81f1fa07c4581f04207c5d82111a1041781304170c2d85b09016c3185b0c61682c85b0921243185b02a16c318490c61240a0570c618c118630281540a8171fa29c7f82104229c5d90704013c1c38700600c0180d0060340180300600c0180300200c0180d0060340180300600c018030920040180301a00c0680504e00c0680300600c0681900a00c068030060040180f01e04c0b81311604c1081304204c8887d1181341756b00600c0180d0060340180301a00c018030060040180301a0344e80301a00c0680300600c018020ae0040080301a00c0680301a18c4e80301a00c0680300600c0680501a04c018030020040780f0264140988b026084098210262ec1088d08a0bb02 = true := by decide +kernel
theorem c32 : R 32 8 0x40380701022c048070102240385b01201c0408700e0740780f01201c0481500e16c0481500e0740480f01c2040385d01203c0481501c1ec0486301218c0480901209c04823012054048150281dc048150281d4048140e21bc0d0840d60cc0d90f03406318801002004000830020040080d0020341289d00a00402813002004098010020040080d0020340280e10201400801026004078000fe0140f80101a0040680101a0944e8050020140080f02a03c2480101a0340780f1aa05c8285711615c1985722215c1081711a114176890020040180300200c0080100600c07801006004008010020940180101a00402823006004068010001fc0180100a0040180101a00c0180100603c0780f01e014338051160103e8040d20145983f11939c018030060340180d00600c0680300600c0180100600c0680d13a00c0680301a00c0180300600c008000f600c0680301a00c0684900a0341389d0060340180d00600c0680301a0140180d00600c0080301e03c098670260d40982f0260b40985308a0800983acba01c0380917a0240380900e0240c80701a0240380901e0240380900e0540481900e16c0a92501201c0480f01203c0481501e0340480f0120240481901203404809012054048150120540a9cb20a06c7f9c904206c5d81b04206c1081b08d764038070101e4048070120340380d01201c0480701203c048070120340380d01201c2e8140ee0240380901e03c0680701a0240a80f0120540780901a024068090120240480902a0540481501205037867036228338330362cc0d8210362340d82ec0a01c038091320240380900e0240380902601c0680901e0240380900e0240385d0281d40481300e0340a84d01203c078070120540780904603c0681509a024048090120240980901a0240a80902a0240a8151d619c0d8780ca0cc0d8530360840d88d03611b2380700e0244b80900e0240380903201c0680900e0240780900e0240380903201c0e80900e0540480f01e3540380907a03c0680901e02404809032024068090120240a8150120540481505e1bc0d8351de0b40d90f0360840d82f0360eae1 = true := by decide +kernel
theorem c40 : R 40 8 0x20040080100027c008130020040e8010260945080500201400801026004008010020740081300a0384e8050020040981301e0004d80500204c0780e12a0140080f02a03c1e80503e0042481309a014008691ca15c478571ae15c888570d22545c84505d8c40080100204c008130020040080100a0040280100204c008130020040080100a0141e805002004128010260140f8010260004d80102204c0f80500203c078050020140081f20207ce681f16a07c5a8b32221d42c81305d5ac038070121ec0480701201c0481f00e04c0480701203c0480701201c0a80903e01c0f8151460240380f00e0240780902a03c0980f00e0241e83d0120240480901207c0481f46a3940d88f26e37c0d8bb0362e40d86903611ac080700e0204c80902601c0980900e0240380900e0240780902601c0980900e0240385d02825c0480701e04c0381301c2540380902a03c0780701207c048130120f41e8090120240482b26a06c478b51ae06c5981b16606c2c81b05d6b4008010460040080100200412803002034008090460040080504600c0080d00200400803006004068050020140980300600845801006004000830060040180101a00c018010062f03c89912e010498040e6014458040da0145901d11970c0180300600c0180300600c008190020340180300600c0180d006034018021120040080300600c0680301a00c0180501a00c0180d0060340684d00600c02801006064018150020340680901204c1081311604c108131760641082111a0c4175ef002004008010020040080104600c0080d00201411803002034008030060040280100600c0180700200c0080300200c0180300200c0380700e01c0209100a67c0288b00a0cc0290f0120ea52801002004008130020040980101a00406805002004008010020040080500821c028130020340080100204c008110020140980101a0484780100201400805026004068090120040680d00a04c0808d03e19c0f83503e0b40f8530820800d8590260bb0d = true := by decide +kernel
theorem c48 : R 48 8 0x100600c018030060340180d00600c0180300202c018030060340180d00600c018030921206080101e00c0680301a00c018030060040780f03e00c0680309212407803092004070b905a48c220ad0fa35c3e8330fa0cc3e87f05a0bad680500a0140280500a0440281100a04c0881300a04c0280500a0140881017e0440c80502204c0281303e284028050220140881900a0440980502603c0780501a04c0880616e0440e80617a0785d8911962405589116a1d4108330fe07c1781f059814088110220440381100e0341389f02204c0381f02201c0881102201c0880701a0441e8070221740381100e0440381902204c0381100e044079cf0220340780e1720185b80f00e0740e82d2be180548613420cc108600461841987505970c548a816a2a4ba0b216228c848a90be2a4ba8a9212434848a815c2b055881212204430a910e17853977158aac008130262a40081300204c120a500204c088131222a40081300a07c00813002004008130260040081300a07c0080503e00400801002004028041460140080013e0040880100a0043d09900a0040280103e2d40f82b03e23c0f8b51662ec4a8b90260bb18801002004008010260740280100a004008010020040081d00204c02810142014008010260040081d00204c0380100a0040480900a0040281f0220540281f0020640984d00a004138e504e23c138df0822ec1385312a2e40e82eb2e0040980102600409801026004118010260140f801026004008010020040081102607c0281f002004008010020140281f00a004008010220040280100e01c0280100a0040f82b03e3940f88f03e37c878bb1222e40982ead607c0f83c1442840f89103e2440f83d07a0540f89103c2742e89107a1740f81502825c48827122244159012ee23c5b8df21e2ecbb8f110e0e1c3 = true := by decide +kernel
theorem c56 : R 56 8 0x801002004008130020040080100a004028130020340080d00200400801002014020dd00a04c0080d0262740080d0020040980101a0440081300203406801002014008050260040680f01e014098101b60486c81f08607c1a81f05a07c2985704007c1d81305d9740280500a014028050220140881903a27c0280d02204c0280500a0140281100a0440c80504a0440283d00a014070d700a0441381f02207c0280d0220140881300a0340880501e3140280d01e0386a82d1261d47987505a1d4d00630421d42387507586c0f90d03c34c0f81f04e07c4881f1220d40f8a112207c0f8a903e4342b0d103e204308a703c33c4897703e2041381f12207c488a303e2044881f3a4334488350ae8dc4881f122484308f30c20986589121a2448653f00600c01803006034068030060040080300600c0180301a00c0680300431c0080100600c0180d0060340689f00600c0080100600c0280301a00c0c80309200409801026004038131960485a8191be0641081905a0cc3f81d05d65c0180d0060340180d0060340180d0060340081f00204c0180300600c0c80300600c0c8190020040180300600c018030320040080300600c0180100200c018050060040881d3460749181c16616c6f83304216cc481305d5ac008010020040980100204c0086300201409819002004008010020006280500a0140980101a004008010020440280502600406801002044008050260040680500e0140980019207c6581e1620746f81d0420cc3f81f05e04c165970320640c81818e0642d81818a1040c8190920642e83d0b60642d81903a0f4248481802fc2481d0ba0a4bc8ac18640c6f83304240c19829070e1c0180300600c0180300600c018190060340080b00600c0180300600c2480303200c0c8493060040780300600c0180303200c0680101e00c2484901e00c0080f002074079cf3a25e4220af0fa37c3e8210fa6243e8331b611ac0 = true := by decide +kernel
theorem c64 : R 64 8 0x4050f70160240581301204c058090160240580901603c0781301204c070f501202c4180f01e0240581301604c0580b01602c0580b01607c058130160f41e80b01602c4180b1060d4610cc15a49c4792711649c459270f206c175970320640c8190b60642d8190a20640c8181e60640e8190a20642d86503a0640e8410620644188314a308650a714a23c4588b14a11c908786e20040980d13e0040980101a004098010260907880101a0440985b13e0040980502604c008010020040980100204c0281f0020140980102600400801002014020ed00a0040080100a0040280119c394028130020140881f05a07c6581e1a607c5a06d0400ac3f81305da2400801002034008130020040980100204c0285b00200400801002004008050083ac028130020340080100200408801002034098010020140080502600406809012014098010c6014098101de07c6581f06a07c1681f0a6104100290b204c175ef00a0140283d0083b402805022014088050203ac0283100a0f40283d00a014078050220f40282500a0640283d01c39c0284902216c0283d0220140880502209c0282501e038718101ba03c0a81104e0441e82919a1d07487516c1ac1087404d7bc0080100200400813002004068010260945080500201400865002004008010020340081300a03873805026004008010020340081304a2840280100a04c0080f01c3840281f0020340784901e0f40080d01a014070d705a32c2b0d10ae35c2b8330ae0cc1998708a0bb4480100200406801026004008010020140080500200406801026004008010020140283d00a0040080d00204c008250020340281303a004008050020140080f01e0140980100a04c0881303e48c0f0cf03e0b40f8b40d20843a87f0260bae18021ca0040080901600c0780100203c070e301203c0180f00203c098010060340780e1c200c0780309203c0080101203c078050260240080d00a0140780901e0540480f01c354168cb07c3341f8b507c37c1f06707e1fab5 = true := by decide +kernel
theorem c72 : R 72 8 0x80300600c0180303200c0680300600c018630c841c0580300600c0180d00618c0110500600c32803002024018190061940180300600c0580b01607c058130060640c8010160040584918632c9184926a124338490ce1244982b05d6b4008010020040081d0020340080100a010818050020040080101a04c4f801026004098010220040280101a0040e8010ca004008050020140080d02216c0081301602c028130320140081f18607c9181f1ca07c3383d1fa24c1d81305d70c0081300204c008130484040081302204c2885f00204c0281303e2840081300204c0980100204c008010260140f80100a004008010003fc0081100201400801002014008050022587b8050020440081903e2140f88503c34c0f88f11622c3c8c10260bb18801002004008010260740280100a0040080100204c0080103a00409807002014008010020040e8010260742f8050020140080b0160140080503e0444180503e0040980700216c139d504c2d41388f07a22c138350f23040e82eb2e0040980102600409801026004188010260140f8010260040080100204c0080102204c0f80500200400801002044008050020040080500201400809012014008110020640f88503e2140f0b303e23c4588b0a23040982ead6004000ff002004008130020040e80102609450805002014008010260040081302603c000fb00a004098010020040e801026094508050020140080f01c3d40280101e20c0783d00a07c0081d01e000798351861586885711e15c458561fa1e46084505d8c40081300204c008010020040080100a0040280100204c008130020940081300a07c00813002004000fb0020440981f00a0040080100a0040280101e03c028010220040c81f1860787c81e19e07ce688b1161d43c81305d5ac05897016024058090160240581f01204c0580901603c0780901603c0588301e04c0780901602c0580b01607c0581301602c0583d07a02c0580b01620c0585101620c0f85f3a230ce90af24e23c938ff24e3049387903611ac0 = true := by decide +kernel
theorem c80 : R 80 8 0x200c0180301a0340180d0060340180301a00c0180d00204c0180301a00c0680300600c01803006004001190060340180d00618c0180d00a09c0180d00600c0180300a00c0180300200c0380702619c098350260bc0982d02614c118170560eaf78090060088b80b012004058130020240980301200c0480100201c0411501201c0080022602407807002004048090120140980900203402805012024048090160d41682d0160ac051110141bc058fa9ce00c018030060340180301a00c0c8190060640180d00200c0180300600c01819006034018030020008780300600c0c80d13e00c0680301a00c028030060640180d00600c0080300a09c0180d012024098670260d40982d02614c0982f0620841583ac360640c8190321940c8510320640c10d0c616c0c81c21216c3285b032144208650c841c2810303a144928c319a5e4929010de3f49295d0560e1c380301a00c0180300600c0180d0060340180221a0140180301a00c0180d01a00c0110b00204c0080300600c0680301a0344f803006014008030044140080102600c32803032004098010320744f801002064618191960647281920a064218431f20ac176310060640180d00600c0180300600c018030320140180303200c0680301a00c3180103a00409803006008858030060640c80100200c01803006014008030060040080100216c6185b12616c9185b20219c0b85b12604c1756b00204c0080d0020040080100200402804212014008010260040680101a004098110b60040980100200400811002014098190020040280100a004068090120140080d00a04c0081f18607c6581f19607c7284102e24c1d81305d65c0180300600c0180300600c3280303200c0c86517e02c0180300600c0180300600c3280301a0040480300600c0180303200c0680b01600c0c81900202c0080b00204c0581f09230d1c979092394249050923e4249d71d611ac0 = true := by decide +kernel
theorem c88 : R 88 8 0x40881100c4cc0381100e0440381101602c0381100e194088070a20440380b0160440587702201c0380700c450838142603886081412e050948140ecec8978030160040580b0ee0040180101602c058010004488280e1ea0387080e12a0389380e25a0381827f00e01c0412b01201c0480701201c0481300e0340480f01201c0480701201c2e8142520240980701a0240780e24e01c0481501e0240980f01a024048090120240980901a0241e83d0120240a8150120540a1110ce06c450df06606c5981b04206c2c81b05d91c0081302617c0080d00204c0080d00204c0612500204c088130b627c0081300a04c09801002004008010020140212300a0040080100047c0081100201409801026004008050020140080d19c45c0280101a0140980103e0ac0f88503e32c0f82a0e605c5583b0260bb4480300600c0180300600c0680301a00c0112100a00c018030060340180301a00c068030060040080300600c0680301a0342f803006014008030060040c80103200c0c8030ca0040c81300a0040c9d503232c0c8e50320840c8671260ec0e82ebde0040980101a004068010260040980101a004068010260140981d002004008010020040280504e014008010020040081100201400801002014008050020340480900a0040281302204c0f82b03e2140f92303e394cf9050a20ec0982eb86014138050320140c8042460142080504e0409080504e0442d80504e0140280500a0240281104e0140e8050084740281100a0441e8042320440281100a044138050460240411502209c0210f02209c088270a212c148290a20a8388170a2152f780100600c0080023e00400801006034008010060340080102600c008010020008e8010060040080100200402825006004008010260040111300200c0080d0120140080502600c0081900200c0283500a0b40286900a05c0211b0560eae1 = true := by decide +kernel
theorem c96 : R 96 8 0x107851c2082628a09c288270a209c2083c27e0542883d0ba0f4288410a210428841106208988511061445f8bf096308740c3242238428ff2421544383879200c0180d00600c0180300600c0180300600c001410044bc0014300047c000ff00027c000830004f01f0065545040080500202c1880b00e0040080100202c028010160c40580b0ee01c058010c84708680e27e0387380e13a0384080e2760381e3450020040080027a0040080101a0040280100a04c0c89f0020340080d002004008010020140713b00a04c0080d002034008010020340680f0004e402823026004008050020140983d1520040680f01c4b40281302603c0a80f07846c218561fa15c198570d215c10039076114176cb00600c0180301600c0180300602c008002160007d80026e0004d8000fe0009c80e06c89c00801002004008010020040280100a04c0080d002004008010020040280507a0140980101a0040080026e004088130b60040080d032004008050020140980101a03c078050260043181107a04c0f89303c3e40f82d03e2d03e8210ea1640982ec0a01c038090e60240380900e0240380902601c0680901e0240380900e0240381501204c4185f00e0740480f01e01c0480f01e3140380d0120240480901204c0480d012024128250120540a80902a054759d70361e46d8330361a40d8210360ec0d846c3601c0580301601c011330044b89a1161ec3904c12a0f00c8bb = true := by decide +kernel
theorem c104 : R 104 6 0x80300600c0180300600c0180d00200c0180300600c01803002000a680300600c0180500600c0180d00200c0580b024494091010243c4090a50485482400c7be0040080101a0340080100204c008010260142d80100203406801002004008010020140214b00a04c0080d0262740080100050c008110020040680d0020040280100a04c0080d19c4d40281300218c0984d00a04c0815102453c0f82b03e2140f82d03e2d0498210560ec0982ed960040080100200400801002034098050020140981900200400801002004028042920140980101a004008010260040880100a04c0080d0020040280100a04c0f8a90020340480900a04c0c81104e0040c81f0ce07c1a81f05a07c298410401141d81d05d8c400801002004008010260040081103216c0080101a064008010020040080100a0141380502600406801002004008110020140980101a004008050020140980101a02404805026004318110320640f82b03e2140f9a303e0a8488170a20ec0982ec0a0040081d002004008010145340080100a074008010020040080100a000a013300852c0212300851c020ed0082884505b0081099780500201402801002014008050020140e80700a004008510204840814502031c080a10102240814902010155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 8 0x110026c5085e13217c5109714617c5088012a29c9009321a204528a1146284518a012023c51881242290468351841e834a3311e22c45879182474173b302604c0988102422c0981303a04c0f81303c2240989d0261c40988102604c0e81303e1584381f10204c3881313e04c4084410a04c388752060484181d02607c0981f0be04c388da1020783f84520e07c438740fa0b4659c40f67145a03d0400443f61b13e27c4f89e0f227cc00760ea2844f89f0e227cc08c80e62044084d13e6044f8a91001c03706d0e22b03582d2468c034a2f1be0cc108330fe0b4173b31522a4400660ca2a4840632122a44088115a2a48490c0c24245405f15a5d82e90d1501682c9090be424ba82b1ca8b4478b51be2cc5d895172474173b304608c1805706208c18055046134200530801441184d062114188230621c41184d0821802784110208c2683108a1102682315a0682584114e110248310d60c4358410621042f8310d60682381a08a0682181a0800fc339591140f41995916403c4661b09a1343803b0d61345f03806e134388710d61345f90206a2042686b0e2418198860622fc3585f0d40b81681720a474458210424745d8211180ac173b304e09c2b029082098138270a22fc130250a217c138a50ae15c208270ea09c288bf04e2b4430230a217c9002104e2b42085603e184288870ac0743a01b04e2b4288410a22fc2086b0a217c2086b0340640d0170340540d01305624c8f8780220cc8f89401e0832e84d09a1c00686b09802c2685f14a1c43886b09a3242685e0122b43587000e408028ad17e1ac2f86a0040041d8f923a3043f87f23a2e44688d08e0b9d9 = true := by decide +kernel
theorem c8 : R 8 8 0x10060340180d0060340180d0060340180d00618c0180d00600c0180300600c068030060140681300600c0180300600c0080103a00c01803006014018030060040180700e0486a81216a0484b8120ee048310520720981256b03a074120d30460706881d04e074128250460740a81d0460906585d04e0941382304e08c0a81417c2c85488619c218398860c01381a886044e1c018030060086680300600c068030060640180d092274008030060340180300600c0180303200c0680101c32c0180d00600c0680d01e0086380300600c0c80301a1244e80100603c070bd01e0540782416029c220950882142205f088134220c803c01b1880300600c0680301a00c0180300600c0180100600c0680301a00c0180300600c018010020940180d006034018490060340180300431c0180501a04c0180300200c0780f0242940909302431409083024170250330ac072b580700e0243980900e0240380900e0240980701a0240780900e0240380900e0540481300e0740a8a501203c0780701203c0481501e03404809012024048130120340482504a3a85081a1223683881a0b60682381a0320686158100e01c040c101201c0480d00e0340480701201c0480f01201c0480d00e0340480701201c2e81417e0240780f01a01c0680e17a01c0481501e0240680901a024048090120241282415827c0d08e1001bc0d0590342ec0d04503405ad68130be04c4f81313e0485c81314204c2f81c16e04c2f81f24a0485a81302604c0981d02607c130b303e17c0984d026048588130a204c0f8810242bc0e81303e04c0f85f0261ac750ad03e17c090ab03e21c0e8bf1460d41682d1460a81f8170560eb0d89f13e27c4f84d13e4945f0a914627c4f89e14e1ac920a515028c2689d24a60c518a014027c5109d14a294e38c319648ce38e50ce414498f90560b9d9 = true := by decide +kernel
theorem c16 : R 16 2 0x10060340684d0060340180d0060340180d09036c0180d00a0341384d00603401803006034068030060340180301a0040980300600c0180300600c008001a600c0180219a00c0280300600c008030e4304090d90242e40909b02422c090660ac0e81400cc6200c0180300600c0180301a0640080300600c0180300600c01819006034008041a200c0180301a00c018190060340880300600c018190060340c84d00200c0480900204c028150382dc0e0990381e40e0650601540e0d604c02acb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x84d09a1c01186b0980842685e03e1c43886b09a3242685f1580743587003640c4301917e1ac2f86a02c050090112380380600b23802003004004001d9 = true := by decide +kernel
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
theorem c0 : R 0 8 0x43601600200c0802d0020001600000000000 = true := by decide +kernel
theorem c8 : R 8 5 0x4360170d805c360170d805800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 8 0x2000058000008110040b0030170040101600202c0000b = true := by decide +kernel
theorem c8 : R 8 8 0x40180205a0000b80002e0000b8010000b00000000c00816 = true := by decide +kernel
theorem c16 : R 16 8 0x100600c018060b20080502c0160101680202e0440800808601402008086004000080840200b = true := by decide +kernel
theorem c24 : R 24 8 0x20042702d00213c3d0430021ec3d8020b200c0180100200c3d08500405c0100b00c10c018030020040187a10a0080b = true := by decide +kernel
theorem c32 : R 32 8 0x86c02e1e80b80002c004010170020043686d2581bc008010da1b49606f0060a42583601002842 = true := by decide +kernel
theorem c40 : R 40 8 0x40284e01c10c0184e05a1b00b00d0d80b40280201810c0001700005800 = true := by decide +kernel
theorem c48 : R 48 8 0x4270180580580992c0861380b02d09c0501680509c048218020200b43601601e1b016 = true := by decide +kernel
theorem c56 : R 56 8 0x86c0300b40000c05a1b00b02d0d80501686c0240b4000100580000c0152580402c = true := by decide +kernel
theorem c64 : R 64 8 0x21b00b87a02c004000170000580080500a014000590d803816 = true := by decide +kernel
theorem c72 : R 72 2 0x86c02e1e80b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72)))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 8 0x1006044048020b20240181102204408085000058018110d810c0800100a1b408811022044080c702204404043012014088110220404281101204021 = true := by decide +kernel
theorem c8 : R 8 8 0x8070200b40480700410c088110220402c8050060040105900200c0004300200c040430120401681101204021 = true := by decide +kernel
theorem c16 : R 16 8 0x20440802d022044018030101bc038030000202c81001201c08807006044088030220440810900600c088110220404280202c01c01810086044030050060440b81102204063 = true := by decide +kernel
theorem c24 : R 24 8 0x101200c0280300a014028041600340802d02201c01811002044018110203180600a05a01c01809006024048090202c40800a05a00c0180302200c088110220406380700e02021 = true := by decide +kernel
theorem c32 : R 32 8 0x40880902010c0880700604400811022044080c7006024018020b20440481008600805803004164038030040240106f0220401681100604021 = true := by decide +kernel
theorem c40 : R 40 8 0x205c00004000038378090060040105902200c01811022014088101620240102d0020001680802e0240480301202404808136024048030120240480501202063 = true := by decide +kernel
theorem c48 : R 48 8 0x100404c01043006014028010060444409b0220200904300600c0180300600c0180816201c04803012024048101360440481008600c018050020080980813605c0000600404037 = true := by decide +kernel
theorem c56 : R 56 8 0x2024048090020240480901202063805008058210170020440480900202404801012024081090220240887a0b2044088010121e83780300a0140080202a0204d80202a0082181101204021 = true := by decide +kernel
theorem c64 : R 64 8 0x10f6024088160b20440883b0220040b811022040638110224c8218070220002180100e02021801002004040160de0200b809012024008090120204d = true := by decide +kernel
theorem c72 : R 72 8 0x1002024008110020240480901031c080190f410c088110220043d80102e044088101ba004038090101640880902c10c088110225182c81102204400809022044080b101202016 = true := by decide +kernel
theorem c80 : R 80 8 0x8110120443d059004064028020b2044048010f4164088090021e82c80900a00402801012014020b00360443d043022044088010f60040b8110220406e01a0321e821 = true := by decide +kernel
theorem c88 : R 88 8 0x250000802180100200011aa403c210118090000802c8010000782101f006024088090060240180901218c048090104d40801d0221e82c8110220440087b00205c088110203740101d00a0082c = true := by decide +kernel
theorem c96 : R 96 8 0x100600c2704300600c2704300e018130250041bc038060440982c81004e01c08807022000108110020440810900a0143d04301005c028040440902c = true := by decide +kernel
theorem c104 : R 104 8 0x6005c018030200b82c02d0100a8218031100b4008010121e82c8010023d40080101201c000b10040a016029006024088090060240181100602079 = true := by decide +kernel
theorem c112 : R 112 8 0x680ac0804300600c2704300405c0086d0120002c8070040b40184f00410c2780302010c2780206600c278030120040402e05a1b40487a0521e8b0 = true := by decide +kernel
theorem c120 : R 120 8 0x40184f0041081b8030061382c80300600c068010060081c80100670c3610806e00c0184e0b200c0184e08600c0103008600c018030100b8378020580d021 = true := by decide +kernel
theorem c128 : R 128 8 0x200c278f710a1a40b03d3382c40003f00a1b01e80407600c360c607e00c0084e0b00f40084f0f4164028010f41081d8010f61ec0106f00600c2704301200816 = true := by decide +kernel
theorem c136 : R 136 8 0x8030562142981606e1604d800082ab555aa80480d42c0b100613c58a2b0d20581f95016200c0184f09e005538000860041b80102e1b01913500619c2582906e0581809b00600c0182907212c1c94605c31c0104105212c1b02344c0b05804108612c148360400a84d = true := by decide +kernel
theorem c144 : R 144 8 0x10120040304300600c000430060081680202e00c01809010118378030001182104700602408809006024018030120440410900600c2784f00219c00045002524008170d80e09a = true := by decide +kernel
theorem c152 : R 152 8 0x9a0240887a0b201c00809012004048110102c40189a0960a41b01a0902682480902010c0180300600c08811012024040c70020040080100a0040081100a0406e810082acd5882955c098040b100e00016 = true := by decide +kernel
theorem c160 : R 160 8 0x101014c0486c0b201c048050da0002280300c2c40481605a00c4d0530520d80e05013600828802084138258090d81640380900a1b4000430060185884f13413c148360980304d = true := by decide +kernel
theorem c168 : R 168 8 0x1006014270420aa024368080b200c018020860040487a086004048010023d0378010121382180900200c0005900613816 = true := by decide +kernel
theorem c176 : R 176 8 0x40280309c10c0280509e0402d06e0ae00c0284e0b01bc018020aa00c018010060081980300200084057006014270590060142704300a00c020300b200c018090100b837 = true := by decide +kernel
theorem c184 : R 184 8 0x1740184e08600c0284e08600c0184e08600c0284e08600c0184e086004008010020040180900a024008001e60040080100200c048050020006380500613821 = true := by decide +kernel
theorem c192 : R 192 8 0xce0142704300a1e8160650040b40180109c10c0280509e0403106f00417c0284e0c01bc018030020040180207200c008001ba0040180100a004028120be0040205d0020008f = true := by decide +kernel
theorem c200 : R 200 8 0x8030cc1d4a407302c1904d0730000b4008000581bc0206900a1b4020650001c0638010020040006f0080fc0080018c1ac1c06700a1b4028030001b06306b00601427059002004028000d20040003d0020106e = true := by decide +kernel
theorem c208 : R 208 8 0x4028050da0002d06e0fa014360580b20140207a0ee0040204300200c0106c1e600c1507d06e0582b85413613c5807b06e058359541360140280500a0003784f1ec1e4a48160d21504d84f1ec1dc1b8160ce1504d = true := by decide +kernel
theorem c216 : R 216 8 0x100a0140408300a0040281100a014030f300213c0804300a014368000c41b84086c0c010c028040fc1e4008040881d4018020e03cc2782a1025240b05f0a826c0184f056214298160ba1605884f1601fca48160de5504d = true := by decide +kernel
theorem c224 : R 224 8 0x201c04809012004048090120206380300600c0180300600c0080818e014028050120040108500e00c048030120240480901031c088090221e82c801002004008100de00400801006014498041060141b8093860142a13500a0104180500a0140281100a0206e = true := by decide +kernel
theorem c232 : R 232 8 0x4088090221e82c80302e010248100de0140180500a0440107d00a010448030044240189a1120a41b086108268430190f410c0180502e0040180410a2205808501004821807012024008090220204d = true := by decide +kernel
theorem c240 : R 240 8 0x8170081440805900a014028110082040280411e00c010f309e2684782906c2304509b0042340b8020b200c0281700200c0208b1102c40108b00410c088090221e82c8030081f4028040960184d = true := by decide +kernel
theorem c248 : R 248 3 0x2010408050081484908509e2684982906c2400a09a12205816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (cs c120))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c128) (cs c136)) (appendSafe (cs c144) (cs c152))) (appendSafe (appendSafe (cs c160) (cs c168)) (appendSafe (cs c176) (cs c184)))) (appendSafe (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (cs c216))) (appendSafe (appendSafe (cs c224) (cs c232)) (appendSafe (cs c240) (cs c248))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 8 0x40300900601c0380325a01c008021ba01c008030120440880600e0040180701a4b40380700601c0680700200c0380700e019138070160440380900e220058160080007900b00e0040880702201c0881700c0240300700e01c038070220440380700e018fd80700e00c000050042140880800a0440500301602c0580701602c058070160440580b016028dc80701600c03807004004010b10220440300100e0440381100e0440580b00e0440386502201c2881100e02c0581100e1440580700e01c038070a214176 = true := by decide +kernel
theorem c8 : R 8 8 0x1602a0180980b00601c0580b00202c0080b00a1940380b01602c058070a2028fd80701601c0184e0de0440880709e01c0880702201c0880b01601c0880702201c2881100e02c0581100e1440580700e01c038070a21416b80701600c038020220084d8100220440580b00602c0380b00602c3281101601c2880b00602c0580b016028fd80700e00c0100f0042140880801e0440500d01602c0180b00e02c0580b0ca01c0880b00e02c051cf0020000580100200042 = true := by decide +kernel
theorem c16 : R 16 8 0x2500e0240880300201c0381100e0181180604201c0380700e01c0381039e0440880701201c0881100e0840881100600c08811022040bb01e03a01c0880b01602c0180b01602c7a80b01602c0580702201c0880b00e1440880b0148f40880900e02c0180b0ca044058070a202c0580b00602c0580b01468c088090220280d80b01600c0580b02202c0385101602c0380b01602c051cf00a00c0101802c1b80c80202a00c0180300602c010c701600c0380700404842 = true := by decide +kernel
theorem c24 : R 24 8 0x20440880602201c0880300e1440881100c09c0881102200c03803022044088103f60440803102201c0801f0060440304100e0140803f00e04403811022044081e501602c0381100601c0380702201c0880702201c0314a07a0401d80900e0201c80a06e0401a8060660201880b0140b01502403a00c2701709c03c448884d20440380900e0440180700c0bc0380700e01c0380700c5840881101602401807042044088070a20440802d02201c0880700a00c088110220440881047a0181580902201c0480300e0440301500e02c0380300e01c0302900e01c038103f60440880b02201c0881100c09c0881100e00c08811022040bb = true := by decide +kernel
theorem c32 : R 32 8 0x4010250020002c80300c08c0180300e01c0080300c37403803012034018090060040880604205c0180700e00c0080700e01c031cf00e00c0481100e01c0380301a0140080700c47c0880709e00c0880608601c0281108201c088070220440881031a04408809016044278021360440480b0221440580701600c0581101601c2880b01602c0180b01602c051e500e02c0180602201c0180b0062206e = true := by decide +kernel
theorem c40 : R 40 8 0x201c0580300e008248021360182380300e0081a80213600c0180301a00c01803022018198030060340180700e01c0180300e01c0180700c8440180605e00c0180700e0085880700e00c018030140b40180218e024018020540602208500c1140480300601c0680701200c0181100c0a40180300e01c0180300e01c0380700c89c0180300600c0880604e00c0380700e00c0380300e018b0 = true := by decide +kernel
theorem c48 : R 48 8 0x100200c0580300602c0505101600c0080b01600c0180b02202c0580b01473c0180300600c0180300600c0081100600c0180300600c0381100600c0180300e19401803006004038070ca1416080300e00c0180700c10c010b1022044018070220442880700601c0681102201c01811022040c604b00601c0380209e0084d8070060240680300600c0880609a00c0280d00601c0380700600c0380700e018fd04b01411c010390060084d80300600c018030160281b80300602c0580300602c0180d01602c03803016028fd = true := by decide +kernel
theorem c56 : R 56 8 0x4058030020082c80210a01c0580b02201c0405907015c1c8881e601c0181100601c0880700e02c0380700e0182d80700e01c088103460440880b02201c088070220440305902201c08811006044088110206e40280100a0002b86c10a0040180300600c050541360040180b01600c0180b01414c0180301602c0180301602c0580a34415c0305501414c1c80901602c0380b01602c008010160141880b00e02c0505101602c0580b0160293f = true := by decide +kernel
theorem c64 : R 64 8 0x101600c1c80101602c0180b00202c0180b00200c0180500202c0580a0a602c05a8501489c058033760040580b01600c0580101602c0580b01602c0180b00202c0580a0a202c05a8301494c0580307200c0580701600c0580301602c0580b00600c0080301602c0385101601c2880a47a01c0580300e0040b8000222206380700e00c0280300a02c0b00e008374058030060140080702201c0380702202c018010160040180700a01c0380700c034038060060193480300600c0180300600c3280300600c01803002028a580300600c018030220182d80300601c038030060440380700e018d1 = true := by decide +kernel
theorem c72 : R 72 8 0x100e00c0180500017c0381100e0440b80300e01c0080300e0140380700e0181080700c01c0325301200c008070060140b80003e2b86e80b002024018050041740580a03a2b87980701601c038010081740084f1103702e80501602c008010160240180700201c1880300a02c018f500200c058043ca00c0180500201c0180700e0040580300e0040180300a0040380700c06c038072de0191380500a0140580a0ae005430b101600c0280100600c1c8000aa2206e = true := by decide +kernel
theorem c80 : R 80 8 0x40480101202c01805016000188ae1ba01c0580300e0040b80005e3b06380700e00c0380301602ca38010060101688823e01c0180300e16c028030720040380300e0040580300e0040380300e0040380700c16c038072de0193f80b0060040280b000164440b100e00c0380500200c0380102e01c0080736e00c0280100e0181380100601c0385100889c01803016010128020142683080b00601c0380102e00c0280004402084 = true := by decide +kernel
theorem c88 : R 88 8 0x202c01803022014008110060440880102200c0880101600c088010220440803f022044a78104a41b40180700e0040180502e0001e8881e601c0180300a0040380300e01c0380102e0140b80300e0040383900600c0280100e01c0303b00e01cb78065541b40506300200c02817002008358881e602401803016194028030720040580700602c0080b00602c008030060283480500201c0580a0ce0040180b0162bc052ed00e02c0180700200c02817000194440f300c18c018070060140b80006a2206e80700600c0280100e00c0380102e0140b80300e0040383900600c0280100e01c0303300200c038070a201955 = true := by decide +kernel
theorem c96 : R 96 8 0x40380b00601c0107100426c0080300200c0180101a0140080501a00c018020c60040180100204c0180100600406803006004068010060183780300602c4b32f0020040080100602c018010020040180301600c0180a2c2004008030020040080300600c05801006004009330060040180101a0040180100602c0580b0149a400801002004058030020040080100600c0080101452c0080300600401801006004038010060040180100600c0080100601c0380700c7ec0380b00601c0081700010cb60c700e02c0180700e0040b8000822b86e = true := by decide +kernel
theorem c104 : R 104 8 0x201c0180300a0040380300e0040b80502e00c0380100e6dc0180300a0040380700c134038072de0193f80100200c0180101a0140080502600c018020ea0040180100204c018010060040680300600406801006018398030062644b3180e602c018060de0083580216200c0180300600c018030060140c80300600c0180d00600c0106900a00c0180d00600c0180500200c0180501a00c0580a60600c0180300602c0506700600c0380b00600c0580700602c0518d00e02c0180700e0040180502e0002488821201c0580300e01c010650060086380701600c038010060140b8000e222079 = true := by decide +kernel
theorem c112 : R 112 8 0x850161ec030830142040580b01601c0580900202c0083100a02c058070160283f80b01602c0507a4fe0040180b0160283f80100602c0580b00200c0580b00200c0580b01602c0580a3f41f40180300a00c0580d00602c0580a0f60140180b03200c0580501602c0180301602c0180701601c0180b014b040380b00e00c0107902e008588100f20440580b0160040380b01602c6381100201c0580b01631c0080b016028fd80700e0140107702c214088080ee0440583b01602c0580100e02c0580b18e0440380b02202c0380b0147ec0307500601c038010060140b80009e22084 = true := by decide +kernel
theorem c120 : R 120 8 0x20440880701201c08807022040458070220440381100205c088103442204380702202c0580b01602c0080b01602c0583101601c0880b00e4fc0880702202c0523d0220240380b01602c6381100201c1180b01602c0580101602c051a3002004008010020040280100a00400801002004038110020040480100a0040280700a004038910449fc0880902202c1d80b01602c0080b01631c0880701602c0380b01602c051cf00a0140280b0042140207c16202c028010060040108213602c0580100602c0508100200c0580b00200c0080301602c0580b016028e7 = true := by decide +kernel
theorem c128 : R 128 8 0x10220404c81100e040448110020185480700a0405380702201c0887b022040f280b01601c0880700202c0381100e0440381100e018a50a502028c048070102840509f0202740309b0102640580a128240450870f60043d08502c1dc949284fe0440380700e0440380100c25c0b80700e01c0380700c5840881101602408807512044008070a20440809502201c0880700a044008170220440881047a01c0880700e01c0880501601c0580700e01c0309300e01c038070b46e4088110160440381100e0404881102201c088110021ec0881031a01c0880700e0140381102e01c0308f00c2340280700e01c0380700e4f8e7 = true := by decide +kernel
theorem c136 : R 136 8 0x80300c23c0580700e00c0b8070020087980700200c0380d0120440308d00200c0b80700e00c0080300a0140380700e018fd80700e00045933004214088110f60440080615601c0281108201c088070221ec0881031a044088090160443d8010f42c4088090160442880b00e02c0580b18e0440080704602c0580b0160040580b0147ec0380b00c1e4038010160040b8001ba044088060f201c0881100e044008070220440880102204400817022040e7 = true := by decide +kernel
theorem c144 : R 144 8 0x10160040180b01427c0080301602c008030160040180500a02c0580b01473c0380b00e00c010af02e0085880615a01c0109d02e0084d80700200c0380d0220184d80100605c0281700e0040180701a0040180500a01c0380700c8f40180612e02c0380100605c010c700e01c0380212a51c0180016201c008030220184980100602c0380100601c0080300a0140380700e018e780b006004010910160084d = true := by decide +kernel
theorem c152 : R 152 8 0x1820005d80b0082f8420bc17605c0583928a0040580b00e02c0580101602c008310160141880b01602c0580b01602c050b64fc2e40080b01602c050b700202c0080b0160c40580b01602c058010006e40180701601c0080215605c010c702204400811022044288070220140081100e0040b8110205d85880700e00c010b502e0085880700200c0380d0220185980100605c0281700e0040180701a0040180500a01c0380700c8f05880a15a00c010a102e00858 = true := by decide +kernel
theorem c160 : R 160 8 0x8061960240380700202409803022018638050042fc0380100601c0280300a0140380700e0192980701604405807010324a20c417a0e44410900c324048070120440381100e0040380a17601c0380700c31c0080700e0440880700c89c088110160440381102201c0881102204400817022040b0811022008628170042140580700200c010c2108314030c307202c0380b0160040280b00a0440580701602c058c700e02c0580b01484402805008304680bc1721b058 = true := by decide +kernel
theorem c168 : R 168 8 0xd300602c0580a1a202c0180b00602c0580700602c0380a2ee0040184f05a65c1a85307433c3f0dc19e00c0180301602c3b80300600c0380101602c058070145dc0880901213c1489b0960a41b0780203cc0180b0161dc0180700e02c058070143cc0080309e6d4159430a6058668581b83340180300602c0587700600c0180700202c0580b00e028bb809010320608021960084d = true := by decide +kernel
theorem c176 : R 176 8 0x780db0143b82c803130360210cd00601c010e20dc3a40086c1da01c000ea13600c0180327e00c0180300600c008001d2004000d500200402801004398e70e50060287180300601c0180300602c0580b0ee01c0080b01602c0580b00e02c2880a44e13c0480b09c3806f0dc1b43643693f01202c3280b01602c0580b01653c0580b0ca02c0580b0ca02c2883101602c058c7016028688c66b435c008070003540080b01631c0080101602c0380500a02c05807016028e7 = true := by decide +kernel
theorem c184 : R 184 8 0x8480100602c0580b0161dc0580101602c0580b01602c0580b01602c6380b0147e88380100e02c0280b01631c0080501602c0880500a02c0580a3184140580101602c0580b18e02c0580b01600c0580b01631c0580b01602c0280b0188440180309c40c051001083fc0580b00e00c270ce1343f4010fb0043e4010f619a02c000f30043c40680a1d2138720e01ac34c1086c3f60086f0f408600c018061e437037 = true := by decide +kernel
theorem c192 : R 192 8 0x45c3384b0520dc1c8161bc2c4018030204541c8430960a41c8161b83c88980822210c2582906c2ec1c0da1ba00c4d8670960a41b8161b02c08780309e5a47b9310d20588499c1b8434028002160bc3610820c4140186c1e43b40080221600c1784e13442c0080b05e00c0580b0161dc0580301602c0580b01602c0580b016028e7 = true := by decide +kernel
theorem c200 : R 200 8 0x4008010004548d91723245ca30f31f43cc0011223a0b41a852182898788581b84708884306a0cc290be1de1606380100613c1682b06a14c0b0ed0b03708d80309e46c589190d2058859501ba004278010520ac2583702c394680dd09e00c4d89b0960a41b8161c431c2780223200c278030104508984f01213c368290da26c3684b0720d85e8170d838108 = true := by decide +kernel
theorem c208 : R 208 8 0x80300213c3382d06a14c0b1030b0374048030ce1641a82d0a6058800c700613c0086710a0b4298161fe1606e11f00200c2782d056214298161fa160798010060040611b0060009010f0020143380510a0142980502c4307d8050b07908f80309e0b4158350a60587c8581ba0040184f05a0ac1a85302c3dc3f0dd0060008b86706a0b4298161ea1606e = true := by decide +kernel
theorem c216 : R 216 8 0x4018030120a44d84b06c2102b1261ba0244d89b0960a41b0820a82c404809006024049bd08602c2580b06602c1b80a1020282917701202401809012024049bb08602ca980b2e602c1b80a0fe028281a300600c018010160289312500431c0180100602c0384e10849c0584f00e00c1c80901602c0580b00e02c0180301602c0186500e0040580b00e02c2880b0160289180b014b009280100600c0580b01448c008030160340180b00602c0580100600c0580100602c0580100e02c0380501603160 = true := by decide +kernel
theorem c224 : R 224 8 0x2014008030060b41a8531544b00c8581e60040084f05226c258361884a80b0dd002024df9570520dc1c12802831c0480913626c2582906c308090c61da00c0180301602c3b80300600c0580b00e0040580b01601c051a30060089612b0001b896800252004008010042689512900e0240580101601c0580301600c0580300e0040380b01602c0580701614108 = true := by decide +kernel
theorem c232 : R 232 8 0x81102200c0880902201c2180709602c1480706e018498060b4634048030120a4de84b0520d8480581ba01c088030ce0e41413106c2200f0dd01200c0380905226c2512f06c2180e0f22604bc0381101602c0580101602c0580b01602c0580b0160c40580b00e01c0380700e01c058504d20040080100200400805002014008010020040680100e0440680504604c008010160040280100a01c0280100e01c282ed0220240384300e12c0582900e0dc0383b00c0689a80300602c0587700600c058070060040580b00e028a5 = true := by decide +kernel
theorem c240 : R 240 8 0x9d80909e0a44d84b0520d8501381ba00c048030060440480907210c0584b0160a40583701427c0513634601c018070120251284b1560a41b0980604240880822e19c258290520d84b02e1ba00c0180300600c0180300604408801086004258010520042980026a01c101e50220440111537a8a549829450250160f300e00089133522a3c14a8c192a28150f30204cc0381102200c081110060440384300e12c1482900e0dc030c700c0a0f2 = true := by decide +kernel
theorem c248 : R 248 8 0x40180300602c0587700602c0380301602c0380a26a0440484f0ce0a42582906c2a8210dd02200c0484f0ce0a42582906c2a0200f301200c0280300a02408a950220dc0884b0160a4080a70200f8c614027613c1489a28a0a41b0a4078374088070060440084f0044640386700c50c1482900e0dc030a300c0e8dc14101213c1489b2ae0a41b13e0703740380301200c048090120441c9bf01655c058290160dc0513d0140d8dc = true := by decide +kernel
theorem c256 : R 256 8 0x80500200c0580a27a0040180b016004018010060140280100e02c0080b014794011490060041588505a148581470b03c8a380b00602c038022720085880300600c018030160289b80300602c0380300602c0580b00e028d18110120242782913612c1483615c1207980500a01402805002044018010084d40080300a0140080300e01400811006014008070020092980300600c088072e200c0380b0060040380700c4d4038022660088ea9b5320b54b0ca08a16084 = true := by decide +kernel
theorem c264 : R 264 8 0x2a200c0180300e00c0180300e0040580b0161dc0280100e02c281a300a004028010260040580100201402805016014028062c20040180300602c01803006004008010020140980b0020040318d00200c0180301600c018030020040080100a04c05801002018c68110105242782913453c148361681387981100e00c0880109e008908070ce018a682905201c1b806166018261b90060240111f00600c1588505a148a504b0b0478a580b01601c0113f02e00858 = true := by decide +kernel
theorem c272 : R 272 8 0x100200c0180301600c018030020040280b0020040314b0060140080b00e004018070020140080b0161dc0280100e02c2880437200427a01056884a48162a21506380100200401801016004018010020140280b002004051610020040180100202c008010020040280100a02c008050145dc008010020040080b0020040280b00a00c0011f00200c0680300200c0080100200c028042a2010668010005dc0180300600c018010020140080102600c00801002000b0 = true := by decide +kernel
theorem c280 : R 280 8 0x20140081300a0040280500a0440280100a04402811382010ac0d700a010e78010020040080100055c0880100a004008010020040980500a704028010020006a80500a0140080501201400811020bb0ac80b00e000ab80501601c0280100202c0380500a02c058c70220140380b0a20410880100202c021550003b04d80100054c00803002034008010160040180100200c0080100200c00809002010fd15501601c0015301202c0380b00202c0080700a02c0380b0a202c0580b01602c3b2110060040887219e000428010020240284300a12c0282900a0dc0582100a150a5 = true := by decide +kernel
theorem c288 : R 288 8 0x100858c0280500037c0309b01602c05807000584028041ba0406e80300a02c0380509e0404d15101601c0080500838c080b02ba00c0115f00e1b40080616200c0080300600c01803002000ae80100055c018030064fc0080100200400153004840ad80300600c0080b01602c0080300600c0180100202c0080b006194028010160110880b00a0040580900e01c0080500201c0394f00a004038070a2010d1 = true := by decide +kernel
theorem c296 : R 296 8 0x2014048021ce014018081360040180300602c0080300600c0080100201405801002018bb80100600c01809016004018030060040080100a02c0080100c634028722e202c0280100a13c080c700600c008050021384280b006010ad16f0160140080509e0407916d01602c0380500a13c440b02d6008b48022ce008b21510160040516100602c058042ba0e40515824c390708050005511e = true := by decide +kernel
theorem c304 : R 304 8 0x801002004008010060040580100a04c058050160040016100a0140280500a00c05805002010ba8110160040217300a004021a300200c0080301a00c0580300600c008010020040280b002004031a3002000ba8030020040181900600c0580100600c018030020040080100a1440180b002004038044d2004001730060040181900602c018030060040080100201405801002018e780100603401801006004008010020040180100a004028122be0107680100079400811002044050eb002014020c700a0040980500a0040280500a010ae805002014089c10020007480500a0140080b0220111e = true := by decide +kernel
theorem c312 : R 312 8 0x10060040080300201409803006000c380100600c0080100600c01801002004008050260087f80100201c022ab0060040080030200c0080301a0040080100200c00805002014091850083f40080042200c018030060340180d00600c018010260040180300600c018023060040080300600c01801026004018021f60140681300222197801000604008010020040280d00200c0080500201409167002010bf8010007940180500a040b217c1ec5e85880100603401801006004008010060040280100a048bc8042ee004001b90020040180100a04c0180101858c018030020040080100a0487a80100073c0080301a0040180d00200c00803002004008010060040580100a5c400161002004020f300200134 = true := by decide +kernel
theorem c320 : R 320 8 0x801000644008010020040080100a0040080100a0040281300063c008042120040221031e02c028030320040580b0160040580b01602c0580b01602c0f80b0161dc0580b01602d4e8044d2004008130020040080100a004008010020140018c20e00c0018c31a02c038050161040580700a0140280b02202c058c700e02c0283101602c181fa316004008043103b0421890160040180d00602c0580b00602c0580b01602c058010160c40180b0161dc0580b0a202c052690020040180100a04c0080301a00c01801002000b880100840c00800372014058010020040180420204063 = true := by decide +kernel
theorem c328 : R 328 8 0x674028023360003719b0160140080b06202c0580101202c0580b0160140080b06202c0580b016140fd8010020040080100202c00805002004188010020040580100a08c0080100202c058050020140080500202c058505ae00400803002000cb80100a04c0180300066400803006004001910020140980221a0040281300462c0292855600400197002004008010020040280d0020040080b0020140919300842c008003f465402193070638c686d008625500dc2be02c021930060e40080509e2206e1930160e40181901602c0080b00602c0580b0160140584100202c0587700a0040580b53e01129 = true := by decide +kernel
theorem c336 : R 336 8 0x200400801012014218051b20141980506e02c0b8052a858400801002004008030de0e0d283702c56c2a11e34a0140280b0820040580b00a02c0580b00a02c208050160141881100202c0283102200402253016014018190020240380701201c0580300a01c0f80100e01ca780700e01c0385100889c01803006008d110f0023dc008850021a4008170006451183a318684279731ee54c1b81631e1506319f00219c4286833a058c585818e00c2782913612c1b19b02c62063 = true := by decide +kernel
theorem c344 : R 344 8 0x1002000d38010006840180023200c0286f0086ac0283700a058ca16900a150f21a909e0a41584b06e058b385418e0042782905655c1b8162ca1506380022e1bc2582906e058b185418e0040080822a46c8b91922e518b08541e60042782905612c1b8162be150638010020040080900a10c0284b00a0a402837016084028542ec69c2791b1624641b81632655063 = true := by decide +kernel
theorem c352 : R 352 8 0x20040184f05a0ac1a85302c5dc3f0dd006008d8802236004588014560043480102e000cb9170745dc0180300600c048030120048d80123200434801266000ba80b0b068c01803006024018012360048c8010d2004998002e602ca817700213c378290960dc0b1710a831c0084f0de0a42583702c5bc2a0c7002004278030dc6bc1483702c5b42a0f2352004278290546b41b8162d61506e = true := by decide +kernel
theorem c360 : R 360 8 0x40080109e00c371bb0520dc0b1870a83cc001b509e0a4151b906e058c28541ba004001b034600c0012033e0143780436e014a480502c660c18050a86e40180300600c0180036a00c011b30020ac008850021a4008170006046883a3c86cc0184f05a0ac1a85302c5fc2c0dd00213c1482b0960dc0b17d0a831c0080309e0b4158350a6058bd8581ba0042782905612c1b8162f215063 = true := by decide +kernel
theorem c368 : R 368 8 0x2004008083860040180100201c0282900a2ac021bf00a0dc0482100a150e78050086fc028110020440080500a0140280500a0440080434a00402810262008fd80500a0140280a38201402805022014021bf00a0140880500a014028050204bc052110060140080b00601c0080300e0040180500202c0587700a0040380b0a2010f2807016018de80100a0042788818e004008010020240284300a12c0282900a0dc0582100a150bb80300a00c1c80101601c0080300601c0080300a0140580101602c3b80500201c058510088f4028050160142c80100a00858 = true := by decide +kernel
theorem c376 : R 376 8 0x4008010020040480537e014ab8050520141b80b0420142a1770220240484f05226cab82906c718320f3002000e180100200403805096014498050520141b8095460142a1a300e00c028050060040180700202c0580100601c0280700201c0397100a004038070a20111e80300600c0181100210c0084b0020a400837000714038202ee0140880500a0040280100a0040280100871403801002168bb801122004008010020040281100a004008010020040381100a08c0080100202c6380100a0040280700a004038070a0bb400800386004008010020240284300a12c021c100a0dc059c300a150dc = true := by decide +kernel
theorem c384 : R 384 8 0x1d901213c1489b0960a41b1d63a4370ea80a0c600c0281700200c021d31103cc00801002004008010020240284300a54c0297300a0dc0506900a150dc80701200c048090120441c84301612c058290160dc051d1014198d180900600c028050060040580b00601c0080b00601c008030060140581f00202c0580a26e01400807016144052c10020040080100200404805086014a98052e60141b80a39a0142a1a300e024048030120240483908602c2580b05202c1b80a39e028e41a301200c0180b02e0140183900202c0580301600405803016004018030147340280a3960040580b0147240580b15e02976 = true := by decide +kernel
theorem c392 : R 392 8 0x1002004008010020040280100a004008010020040880100a0040080100a01402813002024048010ca08c08827024b5c0180500202c0180700200c038010060140080b0161dc0280100e02c288043ca014028043c076c0280502209c028050221040280500a0140880435a010a28030048440280500a0141381100a0440281100a014021ae356014088050220140880502201408805012020a181101204408819030c0c008003520040013b0220a8f082906c1b0ee85426a0440480909e0a44d84b0520d8ef06a1e47740580301601c0180502e004021391104240080100200400805002004001a90007640282b00876c0282900a0d8ea82100a15108 = true := by decide +kernel
theorem c400 : R 400 8 0x100e02c03807006008e381700431c0080100200404805086014258050520141b80b0420142a1770220240484f05226c2582906c788380f300e02c0380300478c0b80216201401801006004021c500200c0280500200c0180100601400807006008e78010020040080b002004998010020040180b00600c0016100a0140180100a00c02811002004048030060089a8050060140280500a0140880100a00c02807006008a5 = true := by decide +kernel
theorem c408 : R 408 8 0x1002004018030020340280100a04c0180300479c008030020040b80300200c0080d00600c0080d002014098031787944c896630794058030141bc011d30042c400803016028e880100602c038010060040180500a0040380b016028dc80b00200c0580a39e0040180b0160040180b00200c0280501602c0580a39e00c0180300600c018030060140c80300600c0180d00600c011cd00a00c0180d00600c0180500200c0180501a04c0580a606004008010020040081300a004028010020040080100a010e5805002004008110020140080b0160040680d00a0416b80300600c01803016028e480300602c0580300602c0580b016028d1801002004008010020240284300a12c0282900a0dc0582100a150d1 = true := by decide +kernel
theorem c416 : R 416 8 0x40280500a0141381100a0440281100a014021ba36e014088050220140880502201408805012020a68110120440c8185da000da801000520f982a3ea0a41b0743de1508f8023e6008d9803056214168523e01cc2c1083e202c03807006008ef81700431c0180100600c00805002014018030047bc008030020040b80300200c01803006004028130062f0a380100201c4b2d70020040080100a000da8003d6014158043da0141480506c79c108050a873c011eb0046cc1588505a148f41e50b03c8f480a15a00c011d702e00858 = true := by decide +kernel
theorem c424 : R 424 1 0x2014028043e87b40280502209c028050221040280500a014028110086e40214f00600913 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))))) (appendSafe (appendSafe (appendSafe (cs c104) (appendSafe (cs c112) (cs c120))) (appendSafe (appendSafe (cs c128) (cs c136)) (appendSafe (cs c144) (cs c152)))) (appendSafe (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))) (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (cs c208)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c216) (appendSafe (cs c224) (cs c232))) (appendSafe (cs c240) (appendSafe (cs c248) (cs c256)))) (appendSafe (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))) (appendSafe (appendSafe (cs c288) (cs c296)) (appendSafe (cs c304) (cs c312))))) (appendSafe (appendSafe (appendSafe (cs c320) (appendSafe (cs c328) (cs c336))) (appendSafe (appendSafe (cs c344) (cs c352)) (appendSafe (cs c360) (cs c368)))) (appendSafe (appendSafe (cs c376) (appendSafe (cs c384) (cs c392))) (appendSafe (appendSafe (cs c400) (cs c408)) (appendSafe (cs c416) (cs c424)))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 8 0x40480f00e0240480b0120047601100802c0081600e0044b0030086880880900201c0280101204c038070100240480700a0040481302e0240400f0100340280101204c048090120140080901201c038090120240480904e0140481300a0241143700e01c0400b01201c0482100e05c0400900e2bc0480701e03c048070120540385d0120540385d01203c0781700e1740481501c0140480f02a0240a80902a0240a80902a0240480902a050004bb00e0280380100601c0781501e0240780f01c0140080301e0340480f01e03c0780902a03c0480f00e03c0780100603c0680f00200c0780f01e039ce80100200400803006004018010020040080300603c008030020040080104a00c0080d0020241280100201411803002034008010020040b8030020340080900200402823006004068030060040180f01e03c07529002004008010020040080d0020340280100a04c0080d002004008010020340085b00a01c0a8050260042d8010020040b80101a0240a80100a08c0080d0020340080d00a004028130020340481501205404815012052aa80700e0200180900e0240680701a0240380900e0240780900e0240680701a0240385d0280040480701203c0780d00e0340481501e0240a80f0120340480d012024048090120540a80902a0240a4d100e01c0486d01201c0480701201c0480701203c0480701201c048070ba0240380901e03c0380902a03c0481501e024048090120240480902a0542680904e089fa = true := by decide +kernel
theorem c8 : R 8 8 0x40881102011c0885100c1140381100e0440381101e5340780702201c2481513a0440385d0221740381501c10c038150221740386502a0442e80702a0442e80701e03c088070ba03c0380700e01c0385d0b944c03807010104048070120840385b0120540303f01201c0780f01201c0484900e16c0481500e0240780f09201c2e80902a0380b80902a03c0486301218c04815012054048090120540a80902a054578090294481e8500740e01b0340640c01702c0540a40a85d02a0842e81543a1740a02603e1740a9440260540a81502a054578205da01c0580300601c0781501e00c0180f01c09c0180f01a00c0380d01e0240a80f01e0240a80f01e0240180301e03c0180301e03c0780f01cdc0120230060201080500600c0480f01e0380f80501e0140680f01e03c0884900600c0480f01e03c0780902a03c0780902a03c0780e68a01c0380803a0240380901a01c0480701201c0780f01201c0480701201c2e8140360240380901e03c0380d01205407809012024048090120240a815012054048148160180c80300601c0780300603c0701701203c0180f09200c0380d01e0240a80f00603c2480300e0140780f00600c0780f01e039978070140540180300e03c0a80f01200c0080f01c04c0480f01e03c2480f0120540780900200c0380d01e03c078090060040780f01e039ad = true := by decide +kernel
theorem c16 : R 16 8 0x100e0240180b01a00c0480700600c0380806e0202c8030060240480300600c0480d00602406809012024048090120240430300e01c0780b0060241080300e0340480700e0240a80700c15c0380900600c0380d00e024088030060440303500600c0380700600c0380d00e01c0380700e019fa8080aa02c0380901a02405803002024038070100c81180301203c048090060040480901014c04809012024048070120218180700e03c0380900e01c0405100e01c0480d00600c0880606200c0180700e00c0180700e01c0326900e01c0401901201c0180902a00c0380d00e0202880700e00c0480d00601c048030060440303f00600c0380700600c0380700e019a204f0120040581300a01c0180100a01c0402f01201c028010120240404d01012c00805012024048090120240281300e0140680901202404808090e740380701202c0480700e0241080900e0040180700600c0181100c0b40180300e01c0180300e01c0380652a01c058030060240780301e0340180701a03c0481501e03c0481501e0240480300603c0704300600c0780f00600c0780f01e03997 = true := by decide +kernel
theorem c24 : R 24 8 0x80300200c03803002024038070101ec0080301203c0480900600404809010204048090120240480700e024042c100e01c0780701201c0080904600c0380d00e0240a80700e0203f8070020240680300e01c018030220183c80300601c0380300601c0380700ce1c038070101f40480701201c0407b00c1e40483900e87c0780f01201c0481500e0240a8070ba0240a8070ba0240780f00e038388070ba0240a80f0720240480902a0240a80902a0240a80902a054574e60ee004008080ea0383982f0160140080101203c0780e0e203c078050020040281301e03c0781107a03c0080101203c0706f01e03c0780f01e0242480f01e03c0780f01e34a2680300600c0180300600c018030060040380300600c0180300600c018490901b40480700600c018030061240180909200c0180300600c008090121240a80904a0520580700e01c0180901a00c04803006044030470101ac0481100e1740180901a00c0380d0120440306901201c0180300e01c0180300e01c0380670e03c078030060240380300601c0403b00600c0480901201c0180901a00c0380d01201c0480700600c048090120216b06700c1940580901418c0706100601c0605f0120500c05d01016c0580f01c15c0105501a00c0704f006008220400720081280d0040742301500600c4c8ed1321b205 = true := by decide +kernel
theorem c32 : R 32 8 0x20040180300200c0080100600407801006004008230020040180101a00402823006004008170020140180100200c0780f01e0399780300600c018030c600c2d80300616c0180301200c0180300618c32a6500616c0180301218c0180309216c928030b600c0108300600c0480f00618c0186301218c11803006024318030c60240a8089ce00c018030060340180300600c0180300a00c0180d00600c0180301a00c018021060140180301a0344e80300600c0280d0060340180d01a00c0180300a0040180300a0340980f01d1e40080100600c008030020040180301e00401801002004008250060040680900200402823006004068010020040b8030120040180101a00c0180100603c0780f01d02c00801002004008010020340080d01200402801002004008010020340080d00a01c0a8050020040080101a00406809002014118010020340080d00a024028130020243180902a01409813012054044e7002004008010020040e8010020140080502600406801002004008010020240381500a04c0080d00200400801012004028230020340080101a02400805026004068090120540080d01a0240a80904d39c038070121cc048070123140385b01201c0499900e0740780f01201c0481500e16c0480702a0240a80703a0240780f18a01c2e80901e0240a80f1ea024318090c60240480904e0241180902a0240a8140da0240a81515e0240a59701203c0080f00e0240480b0001fc1707d0001dc178990061b0c6 = true := by decide +kernel
theorem c40 : R 40 8 0x1002004008010020040080104600c0080d00202411801002014118030020340080100600c0080d0020140080505e00c0180300e00401801006004018030060040180700e01c0346300e01c0487301201c048c500e16c048070120e40381d01e03c048070120540385b01201c0a80902a01c0e80901e03c628070ba0240780902a03cdc8090c602431809012024138090460240a80902a0500d80902a054b680902965c0080104600400801002004128030020340080504600c0080d00200c0180500200c018021120040180100205c0180100600406803006004018bc0322644b3df00c2240180300a0040380f01e03c0180f0020240780f01e05c018070ba03c0481500203c1c80f01e05c0180f01203c0080f36e00c0180500203c0780e02e03c0796d01d0dc00801002004008030020040080f00200c008010020040980100a04c018010020040080301e03c028030020340780e5da004008230020041180100200c0080d0020040080502600c0080100200c0180101a0140080502600c0080300021c008030020040b801006004008030d80500389681601c0508700600c0280100e0384280f01e03c0780f01e0240780f01e05c0780902a03c0480f00601c2e80f01e0241e80301e0140780f01e0380980f01c014073f5002004008010020040080d0020340280100a04c0080d002004008010020340080d00a01c0a805026004068010020041280101a0240081500a0940080d0020340080d00a004028130020340481501205404815012052aa = true := by decide +kernel
theorem c48 : R 48 8 0x201c058030060140080701c2540780f01e00c0780101e03c0b80300e16c0480f01e0240a80101e0e40780901e00c0780100600c0708300a03c1e80101e03c0702701e03c5780e8c600400813002004008010260040080100a04c01801002004008170020040280100a45c0180100024c00803002004008010063383b8030020346892876600400801002004008010020940180101a0240080100a04c0180101a00400801002004008010020340180101a0140080100a0bc0180101a00c0109100200c0080300200c0180300200c5e07513225a73801002004008010020041280101a03c0080505e004068010020040080101a0040680501c23c02813002034008010020940080d01e004028250020340080d0020340280100a04c0080d01e34c0707301e38c078d4a7c24c078170102440708f07202c0780f01e0240780f01e0140780507a03c0781107a03c0780f01203c0708d01e03c0780f01c1c40480f01c22c0780f07203c078af01d08400801002004008010020940080d00a00402a11002034008010020940080101a0040680501c23402813002034008250020041280104a03c0080504a0042480104a0040680f0020141280101a03c6980e0de03cbf80f1a95ac0080101e00c178010020040180301e038458050020040080f01e0240780f0020040180300a0040780104a03c0481501e0240a80f0020340780f09203c0780f01e34a1080901e00c0480900a00c008050221cc0b80403a2f400899002258d1 = true := by decide +kernel
theorem c56 : R 56 8 0x100e01c0780701201c0480700e0241c0a700e01c0486300e0040381d00e00c0380102e00c0380100600c0280100e01c0307900e01c578066e201c0380811202403807012054018070b601c040a500201c0e80700e00c0180700a0140080700601c0081700601c008030060140080700e0181f80700e5bc033f41460240080304201c0380304e0240380900e02403817002024028081420204f809012024048090120240480805e01c0385b01202004809012021ce80700e0240580900e01c0482100e0240a80700e01c018070b601c0182700e00c0380101600c0380100600c0280100e01c0302d00e01c5780670c2704d80900e00c0180500203c0780f01e00c0784901e0384b80101e03c0781700603c0780101e0e40480701e0241080f00e1740480701e0240a80f00e0e40180300a0040780f01c0ac0780f15e03a7380701600c018050020240780f01e05c018070b603c0481500203c1280f01e03c0180f00203c0180f00200c0180500203c0780e05203c078af01ce74038070102640480701201c048070120e40381d01c25c0780900e024418070b60240780f00e0240780902a03c1280901218c0480901209c048230120240a81543a01c0e85b0120540a8af0120f26880500a0140280500a0440281100a0441c80503a0141e80500a0140488300e0140280f00a0440281104e014128110120440281104e014118090120540381d0b6044138410220f231 = true := by decide +kernel
theorem c64 : R 64 8 0x201c0080701603c0180700e0040080300a1cc398030020040180300a0040b80008a1191380701600c0180500203c0381501e0240780f01e05c018070b60240480f01e0240a80101e0940780f01e00c0780101e00c0780100600c0280101e03c0704301e03cb680e86e01c030af00e00c0482100601c0280100e0704e80700601c008081820240880617e00c0482100601c2d80900e0140483900201c0e81700601c008030060140080700e0181e80700e2bc034a501e03c0180300a0040480701200c0480101e00c0480101201c0180909200c0385d01201c0280904e00403a1f00600c028010120240403b012024578087902f4030bb016024050b901c2dc018070b42d4048141102cc040b100202c1c0af01e0385580300429c0b80f00828c1c800136084010990020584981700611c0008707200c018050022f03e040072260058af0714a40380900600c0280101201c04803012004040ad02e00c0480100600c028010060243180301218c0480900a0241380101208c048090100dc048093be021e480700e03c05807012084018070b601c0481500e01c0481500201c0e80615601c0480300601c2d80700a0241c80102201c0180700205c0180700200c018070b601c0280703e0040380700c0d4038072de01a8980900e024318110060e40380900e0240380900e03c0180901e0240280901202404808152024048090120203d8090120240a80700e0740480915e021d9 = true := by decide +kernel
theorem c72 : R 72 8 0x80100208c00803002024008030020040080100200c0080d0020141180300200c0180700200c0080300200c018030020340080100a04c0180700e01c033c900a00c028030320040280500200c0680100828c0280100a0149980100a0040281300a0140280500a0040092c09e0040280c0222240235b0020040080100200c018010060040082300200400803000284008030020040080104a00c0080d0020241280100201411803002034008010020040b80300203404801002014098030020340180100200c3604c01e25aaa8010020040080100208c0080d0020340280100a04c0080d0020c4008010020040680103a0140309f00a04c0085b00200400817002034040c50020141180101a0040680104601400805026004318090420202580801a0241758101200c038010020140880700601c00807012044038170060240080900a00c04801002044048090120540080701a02404808092024028230120240a80901209c0440b0020040180300200c0080100200c0180f00200c008010020041280300203404801002014118030020340080102e00c04801006004068030060040180f01e03c0740b002004008010020040080d0020340480100a004008010020040080d002034028070a2054028130020040080109200406809002014118010020340080d00a0240280101218c0481500a04c0980902a0227e80100e00c018050021cc0380300e004040c30120440385d0060242480300e16c0480700a0241c80100e0740b80300e0040180300a0040380700c11c0380708e01a05 = true := by decide +kernel
theorem c80 : R 80 8 0x801002004008010020040680101a08c268050020140981905e004068010020040080101a0040680500c2a402813002034008010020940080d01200402823002034008230020340280100a08c0080d0125f4040810123a4048d4b2e004008250020040080101a00c00801006004068010020040780100a04c0180214e0040180100205c0180100600406803006004018bc0fe2644b39d00a0140180500a0140080300603c02805002014029330060040280500201409803006004020c900a0040780f006004020c701e03c02805026001ce8010020040180300200c0080100600c07801006004008010020940180101a00404823002004028230060040680100205c018010120040180101a00c0180100603c0780f01d13400801002000648010020040680101a0140082300a04c0080d002004008010020340080d01201c0a805026004068010020040b80101a0240080504600406801046004068090020141180101a0240a80902a0240a8090295ac00801002000638010020040680101a01403805026004008010020040080d0020340480702a014008010020040680101a0240a80100a08c0080101a00406809002014008090c60240a80502604c0481501144c008010020040080100200c0080d00200c0080500200c0180700200c008010060040680300200c0380300601c022d700200400801002004118010020340480100a04c0080d002004008010020040680500c294028130020340080100205c008090020141180101a08c858010020340280100a04c0080d0120202880101a034048150120baaa = true := by decide +kernel
theorem c88 : R 88 8 0x80901e00c0080900a00c028050202d06a81700a2f02f8bc1a62644b89912c7940080104600400801002004128030020340080504600c0080d00200400803006004068050020140980300600868801006004008170060040180101a00c018010062f06789912d18c008010460040080100200066803002034008090460040080100200c0180101a0140080502600c018021660040180100205c0180100600406803006004018bc0ba00c0189912d18c00801002004008010460040680101a01400805026004068010020040080101a0040680500c2c4028130020340080100205c098170020340480100a08c0080d0460bc0080d0020340280100a04c0080d0125f40405b0020340680902a024175ef0020040080100600c008030020041180100600856801006004008010020940180101a0240080100a08c0180101a0040080102e00c008030020340180300200d340593b625a2680100200400803006004008030020040180301200401801002004018010060040080100208c0180101a004028230060040680300600400803012024048087be0040080100032c00801002004068050020140980101a004008010020040080d00a01c0a805026004068010020040b801012004028230020340080101a01400805026004068090120540080d01a0240a8090294a40080104600400823002004008030020340080100201411803002004008030020340780100832c0180100600855801006004009470060040180101a00c0180101a0040080502600c5e05713299a68 = true := by decide +kernel
theorem c96 : R 96 8 0x8061d20040180701e03c070e700200c0480f01e03c0b80700a0240980301e0340780f02e01c0280500603c068010060140280f01e03c0737100e0287280100601c0781501e0240780e1c60040180901e03c0781700e03c0481501e0240780701e03c078090260040180500a03c0780f01ce1c008010020040180300200c00801046004008010020041280300203404801002014118030020340080100600861801006004008170060040180101a00c018010061b03584712d18c0080100e01c0180300e0140080100e01c0a809002004008070120540180101a01c0282300201c0e80900600c0380700a0040b80300e0040180300a0040380700c1a40380708e01a3c801002004000dd0060040680101208c0080100a08c0180101a0040080100600c0080d00a0040281300600c010e100200c0080102e00c008030020340180300200c5e06713225a318010020040080100208c0080d0020340280100a04c0080d002004008010020340080d00a0186f805026004068010020040b81302e004068090020141180101a08c1780101a004068050020140980101a024be8080ca0247480905d6b4008001ba0040080100203c12801002010668030020340080100200c0180101a0140080502600c018021720040180100205c0180100600406803006004068010062f06d8030062644b48f002004008010020040080d0020341289d00a004028130320bc0080d002004008010020340080d00a0385b805026004068010020041280101a03c0080504a0040680101a004068241b2014008050260040680f02a0386b80101a0340784701e35302 = true := by decide +kernel
theorem c104 : R 104 8 0x100e01c0480b01201c0480701201c0311b01201c0380701204c088061fe0040181700e004018010060140280700e01c0330300e02c0080301203c0780f02e01c0780902a03c0080902600c0780d0120240780e22a0040180f01e004018010060140280f01e03c0735b022044081190221440311700e0440381100e044079b901e01c088070ba054088070620442e80702a0388a80702a0442e80702a0442e8070620507c8110ba01c0780f3720440380f00e01c0380700e1742e51300e01c0411301201c04807012054031110120e40381d01e03c048070120540380907a01c0e80901e03c0b807012054070e701209c07839012024048150120540482701208c0481502a0240a80902a054048150294f88785021842884106208408800fe1f83ec0a85d02a9ac2e8141f21740a0f61de05c2e8141c60540a81502a054d28205da00400801002004008010020440080502600406801026004008010020740080500a0c41e0f900200400801022004028130020340080100a014028130020340480900218c0981107a04a478070160040180701e0540780f01c3dc0080301e03c0b80701e0240a80f0020240980301e0340780901e03c0080301e0040180500a03c0780f01ce707a80f02e0207980e1e20040180501e03c0480f01e038778010060140780507a03c0780102204c0180f01e0240780e1da0040180f01e0f40780f01e03c0483d01e03c070eb01e03a3c = true := by decide +kernel
theorem c112 : R 112 8 0x40780f00200c0480700e0208680100603c048010060240380900e0240380101204c0180701a0040180500a02404809010c089a80626602c0480a2620389780625a0240a0e8256020948030160340780e2484840780100446c0611622442c0080302c3d40b83b0020087280d00200c028051da2f44b89689a01c048010060240680900e01c0410900200c0412702e0240080300200c048090120240080902600c0480d00a014048090120219780700e03c0580701258c0380900e0140481500601c0680624a01c0480700e004048130060440880620e0040181700e0040180700e004038130060140280700e01c0342100e0240080301201c0380820a0040180f01203c048010060240480901048c0080302201404809012024048090460240430300e01c0780701201c0380902a01c0080902600c0380c24201c0380900200c0380d0220188180100605c038010060040180700e01c0380700ce1c038070103a40480700e0241180700a0240980300e034038070120140180701a0440311100200c0b80700200c0080300e01c0380700e019b880900e024098070104040880101201c0b8090120040411f01047408801012024088110120240480902e024048090120e981 = true := by decide +kernel
theorem c120 : R 120 8 0x200c0180300600c018030060040880300600c0180300601c0880300600c0180b0ca00c0180300201ccc84304a83c12a0b04a6641283b0281b1c380901e01c07809012028a8846298518a082f1321b0a58082a202c0480900202c0980701201c038082960140180901c4fc048090060240480829e014018090120240480700e034028050120240480870e01c0380f00e0240380701204c0380700601c0681100c5240080302e01c0080300200c0280500e01c0380655601c0380829a02403808296018a480900e0241c80728a03c0780900e0240a8070ba0240a8070120540385d01203c0714300e1740713d00e0240a80f0720240a80902a0240480902a0240a80902a054574fc28e020a282f0060440480f01e038a18010060440781101e03c0080702603c0480f00200c0780f02e0240780902a03c0780f01a0140280f01e03c073b22804fc0b80f05e11c0280f01e03c0713d01e03c0280f01e0141e80f01e03c0883d01e03c0780f01e03c0280501e0389d80f01e349a280700e01c0080300e0340481100c464008030104e40481100e17404807012044031370020240980300e0340b80700200c0080300a0140380700e019d9 = true := by decide +kernel
theorem c128 : R 128 8 0x5e40580e2ec5d0b91702de030b680e2d45a0b380b01e1240780f01e03c0780f01e530b216301e03c0784901e03c0780d092038ad80e2a603c0a82501e03c0780f01c5840780e2be0840781501e34a7380701602c0184e2ba0b4cb83505a14c1d01d0fc4d40881100e13c0381100e0440381101602c0381100e0440385102201c0580b02202c3b81100e01c0380707210c0a84b1a60a40a83702a0ec0a01a7385740180b00202c0587700200c0080b002004cb84301e0d40783301e14c0783b01c56c0787e4a601c05803016008ac8022aa0b41583505a148740190b05840815902202c0580301601c058030161940880b0161dc0880301602c0587707210c0784b01e0a40782901e0dc070e701c0598c80301602c3b80301601c0080105610c0783501e0cc0785301e05c0715701e160fd15500602c0080b0161dc0080300202c0080105610c0794301e0cc0785301e05c0715301e16129 = true := by decide +kernel
theorem c136 : R 136 8 0x8003120ac3383506614c0b16d0b0370cc80300065c0184f0560ac1a8330d2058c185826865c0180b01602c0587701600c0580b01602c0580b16210c078d901e0cc0786901e05c0718101e5413f15500200c011930560ac1a83312a058b58fa23c6540080b01464c008070020040080b01602c3b80b01602c058070160ac2180f09603c1980f06e03c0b80e2ca03c232ed09e0240584e320638c618a31202c278770161940580b01602c0580b29e02c0586501602c0586501602c0580b0ee0e4218d309634c1483906c4f40b8d22c4f78c380301602c0580b0161dc0580301602c0580b01602c7b84301e4c40783301e1a40781701c5fc0799c5286140080e306038c082f0060bc0580f01e03c0780f1a603c0780f00203c0780f01e03c1e80f01e038bf80f01c5f40780f01c5ec0780f09203c0780f01e349ef = true := by decide +kernel
theorem c144 : R 144 8 0x200c0180b00600c0580a37202c0180301602c0180301602c0580b1ee10c0793101e0cc0786901c3b40706f01e6716b1b7002004071b501200c1780b0060040080f01e03c071b301203c0180100200c0680f01e00c2480f01e0240080100203c0780901e0540780f01c6c40780f09203c0780901e03c69479006004271af0146b43383505e0b4298162f21609a1ab01602c0184e2ba0b41583505a14c0b1770b04d0d480034e000d2800344550cf80233a030cb80b09c650c81870020b41682b0560d41a82f0a45040b1842ea3442c2d7004638d086706a0b42982b02c5cc2c0f30020040319e31a0bc218350660bc0b1710b0478ce18b01466c218350661489f82e2de16084 = true := by decide +kernel
theorem c152 : R 152 8 0x1cc396018e480b00601c0580b00202c0080b00201c0580b0161dc0383908603c2580f06603c1b80e286038e080e03cbb0cc8030160040580b0ee0040180101602c058010020ac2180f06a03c1980f0a603c0b80e38e03c2c27e38870c0080901600c0080101e038e080901e00c0080f0060340780301e03c048010020040480f01e03c0980500a03c0480f02a0240780f1a4e1c0080300200c051bf0020b4158350d03d03b1b70b052c0080300202c2782b0ce0d41986902c6d42c11f00600c05801006008de82b0560d4198681e41d42c14b00600c0580b00600c0580a37600c0180b01600c0180b0162c42180f1b203c1980f0d20387880e0e603ca82aa37e02c2780637a028dd80b01602c0580701600c0180b0061940580b00e02c051b907210c0784b01e0cc0783701c3bc0707101c6c9a2 = true := by decide +kernel
theorem c160 : R 160 8 0x1da3b201c0880b01602c0180b01602c0580b01602c3280702201c0880b00e53c0883908603c2580f052038eb80f06e0387e80e054d140880900e02c0180b0ca0440580b0ee0440580b00602c0583908603c1480f09603c1480f06e0387d80e050aac0180300600c0180300600c0080300600c0180d00601c0880d00600c0180301600c0180300201c038070a20e4218250960941482506e090ea815040ecc08809022028e980b01600c0580b02202c0587702202c0380b0160e42180f09603c1c80f05203c1b80e1ee038132d700602c0580b0ee0040180b01600c058010020ac2180f06a03c1980f0a603c0b80e3a203c2c25300a008e71cc3320b4158350a4518e20250b0478e780239600c0180301600c0184306a0cc2982e38408c2c17701600c058070047241582b06a0cc291440421609a = true := by decide +kernel
theorem c168 : R 168 8 0x202c0580702200c0380b00e0440381100e0440484301212c078290120e4048370104340403a4a47dc081f501201c041f30147c4081ef0147b4081eb016028f21e23b87640184e39a138df1910520a41c89b09612c148290720d8a610a0f80e1c381100e0240381100601c031e831e01c0380700e024338090960a41480906e0241c8082120201b26902204405809006018f381102201cb881102079408807022044028030206340881100e0e40384300e12c1482900e0e40310700c0d1a28063c60240880700e00c0381100c72c0380a31600c0380700c7840380701210c0484b0520a40483701052c048390100c98181102202c0880702204408807006040c480713601c338070960a41480706e018a48060608f40381100e0040380702202c0380b00e01c038063be0242180909603c1480906e020828080f60241c27f0220440581100e044038103ba0440381100e00c0884f00e26c0386700e12c1482900e0dc0310300c1e14a = true := by decide +kernel
theorem c176 : R 176 8 0x200400801002004008010020440080502600406801002004098010020041180500a0c41e80502607c008010020040880100a04c0080d0020040280500a04c0080d01202402813002034088270320040c4fd02201c27803022018fe80700a0442080702201c0884f00e19c0384b00e0e41482900e0dc0311900c1194a8110220240580b09e00c2796515659cb39650a445822161022024058110a202c0380b00602c0880b0161dc0880b01600c0580b07210c0782901e12c0782901e0dc0711501c10976807016004058062b20040580032a0a41584b0520d88904108c634008010020040180100200400801002004008010020740080500e014018010a201c0284300a12c0282900a0dc028390120840284668a044088062b201c0880300e1440881100e0440881100601c0181032601c4d80713601c2582905201c1b8062220181f2ed022040f581100e018ed803022018fd80700a040fc80702201c0884f00e19c0384b00e0e41482900e0dc0310f00c0f176 = true := by decide +kernel
theorem c184 : R 184 8 0x801002004018030020340080100600c018003ce00c0180100200c0180101a01c0080300e0140080100a10c0283500a0cc028530088140482100a161d980300e00c088072e200c0380700601c008090860241a80f2c6025038092c6021018090b08f403807006000f280233e00c588e31b20b4711240ae3e8b0809004788e719c4029bd3682d0a4544550550b04d40320101200c0180701a01c03801006044031e1006008cd80700200c038010020242180906a0b4198090a6020a78080a60242c32f00600c03803006044031df00600c0580700600c038010020242180906a03c198090a6020918081020242c2ab016004018023ba00c058b1162364168682401fca814b0060040180b0161dc0180b01600c0080105610c0783501e0cc0785301e05c071ff01e1611e = true := by decide +kernel
theorem c192 : R 192 8 0x4260090680700485c011a905a0ac4282d0a44d0338582c201c0180901a00c018030220190a80300a034011ab00069c03803006004008090ce0244282d05a02429808266020328090b0c610980b016008f980234a00c0182d0560d41685242018c2c17700600c0080300602c051f100600c0580b00600c0580301a01c0580501a02c0080105610c0783501e0cc0785301c83c0706101e161a220d01600c058023de008cc82d0560d41685226082c2c16100600c0580300602c051ed00600c0580b00600c058010020ac2180f06a03c1980f0a60389780e41203c2c2ab00e02c0180b00481c011a305a0ac1a82d0a44b02f87e2c200c031e900600c058070046843383505a0b4291260b2160bb = true := by decide +kernel
theorem c200 : R 200 8 0x200400801002004008010620040280100202c0284300a54c029bb00a5cc0283701c20c028544a6014018050020141280500616c0080301e0140080504a0140080300600c028050020110d8050020040280502207c0080f00a0040221900a0040481100a014098010020621b80300600c0180b00600c0180300600c0580700210c009430020cc00a7100205c0021b01e0e92980300600c0180b00600c0180300600c0580700210c008350020cc0085300205c0021901e0e92980100200400801002004008090020140980101a004008010020040080500e054028130020340080100205c008090020140980101a0040680100a02402813002034048150120040680d01204c048149ce0040080100200c0080303200c0180100203c0080300200c2480100600c01801002004008010020140a803002034008050020140980301e00400809008f240180700600c058063fa008d786705a0d4168522701ac2c177022044018070220442880700601c0681100201c011ad00e19c0385900e0d41682d00e14c0313700c1a14a = true := by decide +kernel
theorem c208 : R 208 8 0x801002004008010020040680100a00402813002034008010020040080100a03916805026004068010020040080d01e004028230020340080100a004028130020340780e2ae0140981301e0540783c9ce0040080100200c0080303200c0080100200407801006004008010060040680100a0540080100200c0080d00203c008050020140980301e0040080f008f240180301a00c0180300600c01800456008aa80136a00415801286004b580102e001118d107494c0180300602c0180300600c0580b00210c008d90020cc0096b00205c0022901e3990822b00202c008070020040080b01602c3b8070160ac2180f44203c1980f29203c0b80e43e03c2326900600c0180300602c0180300602c0580108600539801066004b580102e0011380f1cc89c008010020040022900200c858030020040080f00200c008010020040283d002004002270020111280301e0040281301e03c0780e68a0040080100088c008010020340080500201110801002034008010020040080501c87c02801002034008010020340680502a0940080100a0040221d00203c0715300a04c0980f02a03a47 = true := by decide +kernel
theorem c216 : R 216 8 0x2014018962ba00c0192b05652c348164660ec6813446600c008050020440185b00a03c0780501e03c6281100a00c0180300203c0480100a0040880f1220140780e2b603c0080f04a0440080901e0540880900a08c0880f0790dc0180300600c0180300600c0080300600c0180300600c0080046200c01803006014018030060040180b01604c2181306a04c168130a609410847074ecc0081300200400801002004008050020140980101a0040081300204c0080100208c0280507a0140981f00200400813002044008050260040680100201400805026004068090120141180101a0441380103144c0080103a0040080100202918801002004008004545640282900a0ac0284b00a0a4028361120840285452a00c0180300602c0180300600c0580100210c009430020cc0096b00205c0022f01e3991380100200c0080300200407801006004008010060040680100a08c00803002014008030020340080301e0040080f008bb40080500202c0380100202c0080500202c0587700e02c0086505610c0784b01e0cc0783701e05c0722d01e15160 = true := by decide +kernel
theorem c224 : R 224 8 0x100a00c0280100a00c2d80100602c0780500200c0180300a014008044ba014008050020140881f00203c0280100896c0280101204402805026004008187920040025901495c018050060640080f01e3140080100203c0080700a0940080f04a00c0784901e03c0780f01e02c0780501e0f40080f04a00c0180301e01c0080501e07c0080f01e5340280100e03c2e804a249540580e4a49412724d01e0812580e49091c1c24507202c1880e48603c0780f01e03c0724101e0940784901e03c0782109203c0721f01e0541280f01e03c0780f04c8ec5180f04a03c071b22c858c0783904203c0a2352da03c1e5ad00a0140280447e0141e8050220140893d0388f4028130220140281300a0140281101c8ec0881f00a04c0880500a0140981301e0110e81104e07c0881f00a03c0716102207c0f81100a03c0a80f0ba0440751247203c0480046e02c0280101e03c0723501203c0280101e0940080f00203c0780900a0140080e45e0240781501e0140080f01e03c0780501e038e380f01e0f1fa801002004008010020040080100a004028010020440284300a12c0283900a0a40283700e084028544fe0040080100202c058054260150b80502e0141480542a03c108054e86e40280300200c02805002004028f50060140280100602c0580302210c088790220cc0889501e0840883b02211960 = true := by decide +kernel
theorem c232 : R 232 8 0x40027d0189ec0080101a004002790020313b27500088c02825026004008010009c40080d0009bc0226d0020140926105e00400801002004022564a2014008010020140080447e004671b62ea01409812472222948010020040180100a04c018030020012780100600c008010009cc018030020040080100a04c018010020140080100a04c018010185cc00801012011d9801002004008250020040082500203c0080100a1dc0180101a004008004e2004008030020040080502600c0180049a0040180300600c008010020040080100a04c011710020040380491e004008010060040680100203c0080100a04c008004de004008010020141180300492c0080300600c0180100200400805026008da80100201c0239d00a01136803002014028030b60040180f00a0040282500a004018030060040280500201135805002014008044d20140889100203c0280100899c0280101204402805026004008188f2004008010020011180100200400825002004028770060040680100200c00805002014098030049240080300600c0180100200400805026008b580100201c023f500a00c018050089840280500200c0c8050060140080301a00123805002014008050020040280500a014008044ca0140893d0020140016900a014028050260040481100898a2680303200c0180300600c0180248a0040980301a0440180303200c01803032064018024420040981d0020113080300600c018010260711e80301a0440280300459c0081303a0040e8050008dc0185b00097a89 = true := by decide +kernel
theorem c240 : R 240 8 0x400801002004002650020040080104a00407801002014098010020040080052e00400801002034008050020040282f00600406800526004018010060040080100a0040281300460c0080113201268801002004002970020040082500203c0080505e0644f80104a004008010020040280e5220140980101a004128010020040682501e0011480504a0f40080100a0040281307a2840080d01e038c080502604c078e301e0f2b529501e0394980e5220e40183901603c0780f01e03c0780f01e03c0780f07a03c0780e51a03c0728901e03c078d301e03c1c80f01e0394280f01e5b4073c90020040080051e0040080104a0040280100a04c0c89f00203400825002004128010020040280e51a0140980101a004128010020041282501e0011380504a0f40080101e0040282507a2a40780e2fe0141283d01e5fc0783cb0200400801000a2c00825002004128010260945080500201400801026004008010020740081300a039448050020040981301e0011280503e0040780e2fa0140080f02a03c1e8010920944e80501d3414380100203c028030320040780100203c0728500a004078010020391780f01e03c0780f01e0040080501e0f40080101e038e380f01e0540780f01e03c0780501e0921080100200400803002014098030060040625900200c00801000a0c0080100209400801008a040080502600c0080d00600c0180100200400805026008bc80100201c024210020013f8010020040080104a0040080f04a00400805046004008010060040280100a04c0180100094c00803002004008030008cc0080100a004028130045dc0080113201226 = true := by decide +kernel
theorem c248 : R 248 8 0x2a50160140080b06202c0580b00202c0580b01602c0587701602c008651ee10c0795301e0cc0783701e05c0728d01e151818010020040080100202c00805002004188010020c40080b0020041880101602c0280101600402801016028dc8f70860f4a983d2e60f41b08d02e0f42a3c854600c012a03320b4158350d0a7c0b2870b04795080b00200c0586501602c0580301602c0580b00200c0586501602c3b83908603c2580f06603c1b80e53a03c0b80e508c094f80f0220140783d00200c0781100a03c0729d00200c0780f01e03c0780101e04c0181100a03c1e80100603c0780101e04c0780f01e0f40280f01e0540780e7ea00c0180300600c0180300602c018030ca00c018030061940180b00600c0180300602c058030060040180b0161441c84304a12c1282904a0dc1229a116059ef80500a0140280500a03c0281100a0440980501a0140280500a0440281100a0941e29b02204c0280d00a0140780f0220f4028110260140681100a044028110260140680f07a03c0781301e0540883d0793f4008005320040080100200400805026004008010020040029700a0040282f0060040029500200c00801000a3c00804516008c280100a04c672871a24a1e4 = true := by decide +kernel
theorem c256 : R 256 8 0x2b5014ac40080500213c0182b05612c1983702ca4c2a161002004008010020040080a5660040280100200400801002004008050020140080037a01415805056014258050520141b09102e0142a35a56202c0580b00202c0080b0160140080b06202c0587701602c0086516210c078d901e0cc0783701e05c0729101e55176801002004008010020295780100a004008310020040080b0020040080b002014008050020140080b0146ec5884307a3641e83307a0d84781707a551d922b01601c0080100064c0182b05612c1983702c9242a16055a004008010160c40580b00202c008010020040581d002004058310160043280b0021941584301e12c072ab01e0dc0781701c90c078546e202c0280100e0740480700e0140080703a01c0394f00e01c0086501210c0484b01e0cc04837012084042a90121516b803004a9c0180300600c0180300600c01803002009521870025a4008f70024c40086900205c0028f4460e955 = true := by decide +kernel
theorem c264 : R 264 8 0x40080100602c2782d0560d41a86902c95c2a11f016004002ac58a02c0280100213c0186f0960e41483702c9542a1a258602c0580100213c0182905612c1483702c94c2a14a5820015f80057a0015d22b014adc0080b008ac40580a5486f8ca1905420a41482b05612c2583906c24c0b2944a23442a303000ae40080500063c0186f0960a41b82b02c93c2a14b01602c03801014adc0080031a00c1c8430960cc1c81649a150c6801002004008010020040080100202c0280a56600c00877016014218050960141480506e0140b80f0420142a2c100202c0080109e00c1586f0960cc1b8164961509a = true := by decide +kernel
theorem c272 : R 272 8 0x100600c0180300600c0280300600c0180300600c0080055e00c01803006014018030060340080301602c09843026364098330261a4128171c60e9ce8010020040080b0020040180059602c0180059200c0291b00a4640286900a4cc0226d01e164028aa4fe00c0180300600c0580300600c0180300602c038010860041a8010660043480102e0013580f1cc9a40180259600c018030060340180300600c0580300600c0180300600c0680b00e004008430020d4008330021a4008170009a40785868a00c012c900600c0180301600c0180300600c0180b00e0042180106a004198010d20040b8004ce03c2c29500600c0180300602c0180300600c0180b00e00421801286004198012d60040b8004ba03c1d25300600c018030060240580300600c0180301601c008430020d40083300214c0081700096c0783a4d20044b2c70160140080109e00c3784b0720a41b8164b2150bb = true := by decide +kernel
theorem c280 : R 280 8 0x40180301a00c0180300600c018030060016880259e004168010560041a8010d20040b8004ea3441d27f00600c0180300600c0180c57200c01803006008d08010ce0041a80105a0043480102e001398d10749fc0180301a00c0180d00600c0180300600c0180300600c0580256e00c0180233e0048d80122e0048c80122e004a38004e245d3b32f00200c0080100200c0087700200c0080100202c0580100a10c0283500a0cc0289500a05c0782100a3e94a80300600c0180301602c0180b00246c008b10024640086900205c0026f01e0e8fd8030060340180300600c0180300600c01803000ad4011990020b40082b0020d40086900205c002651a20e95580300600c0180300600c0180d00200c0180300600c018030020015980300600c0180500600c0180d00200c0580b02610c098350260b40985304a0842383a7be00c012cd00600c0180300600c01803014ac40119700246c008b10024640086900205c0029722e0e93f = true := by decide +kernel
theorem c288 : R 288 8 0x40080100200400801002034008050020140981905e0040680100200400801002014072e300a04c0080d002034008010020340780100a08c0080d0020040682500a0040281307a0040680f01c7440281302603c0a80f0795ac0180300600c01803006034018030060096380235e0043380105a0041a8010d20040b8005063441d27f00202c01807006004001ad0061b9708350661a40b2810a85dc0180300600c01803006034018030060096f80300600c0180500600c018030186ac0380100219c008850020b40086900205c0027f08e0e9b880300600c012d900600c0280d00600c0180300600c002dd0046a40082d0020ac008850021a4008170009f46883a5ae00c018030060340180d00600c012cd00200c0180300600c018030020016d80300600c012a700200c0280034e011518130ce04c428130d204c0b2984f63441d3f50060096c80300600c0180300600c0180057a00c012d70020b40082b0020d40086900205c002791a20e94a8050020015d2d4344b4c9582b2961a40b2774f2340a5 = true := by decide +kernel
theorem c296 : R 296 8 0x2004028010160040380100202c0080100a0040580b0ee01c058010ca0ac2180f09603c1980f06e03c0b80e5d203c2a2ed00e02c0380100e0040584f0060a41584b0520dc102e70a85dc0280100a0040281d00e014008010ca044378110960441481106e024108110720442a22700e01c042e701201c0480701201c0483900e0740780f01220c0380900e16c0a80902a20c0480f01e01c0480f01e11c0382501202431809012024138090460240481502a6cc048270460240a81515e0241e51300600c0180300600c0180301a0040180300600c01803006004002e500600c0180300a00c0180301a0040180b01604c2181306a04c168130a609410847074f7c0080103a0040080a5ca0040080503a0040080100200404805072014218050960141480506e02c108050a8aac008010020040080100a004028010020040080100e0040280103a0040080b002014008050020140080700c74c1386f04e12c1e82904e0d84a82104e0e9e480100a0040583101601c0080100202c0080100a0140080b06202c0587700e02c0086505610c0784b01e0cc0783701e05c072e301e151ad = true := by decide +kernel
theorem c304 : R 304 8 0x805002014028010020140080700a004002f702210c0884b0220a408837012084088390221512980103a004008010020040280103a01400801002004008070020040080b002014008070020140080700c77c1384304e12c1482904e0d85482104e151d98010220040080100600c0080300200c002f700e014218050960141480506e0117a8090420141c2690062440180300600c018030060040880300600c018030ca00c0381100600c018030161dc018030060040380700e1441c84302a12c1482902a0dc0a2f302a081fa8010020c4008010020140080100200400805002028ee805162014588051b20141480506c29c0b8052a8a54008005de0040080100a00c008010020040e8010020040080055a00c001db00a1bc0283900a0a4022ed00a0d84e82100a1518c8010020040080a5e200400801000bbc0080100200402801002028ec805052014158050960117580506c26c108050a8bb4022ed00a014022eb00a014088050220140883900a0740280507a0f40283d00a03c0283d0220f42e80500a0f4072ab00a0440283d0220f42e81100a0440281104e0141180f01c75c0783901e054088270220f294 = true := by decide +kernel
theorem c312 : R 312 8 0x80100207400801002004052ff0020040080100200402800574bf40282900a0ac0295700a0a40283616a084028545ae004008010020217d801002004002ef002004008010620040280a3d601512805096014558050520141b0af4f60142a2ed0020040080100201405805052014588050960141c80506e03c1080543073c008010020040080103a0040080100202c008050020015c1e900a1bc0284b00a0a40282900a0d85682100a151608070020140280100e0740080700202c0380100201c0280100e074038072e201c038010a20242180909603c1980906e024108085f20242a3710020040e80100207400801002004008010020040080100201418801000adc008003ca014588051c60146c805052014710ab02e0142a35b00a004028050020140080503a0040080100a074038010022440884b02224c088290220dc048210221bc08854582004008010020040080100200400801014acc008050020040580b00a10c0284b00a0a40282900a0dc0782100a1516b = true := by decide +kernel
theorem c320 : R 320 8 0x2004008010020040081d0020040080b0020040281d002004002c43f601437805052014258050520141b0c10420142a2ed00200400801002004188050020140081300200400801022004028130020040081100202c00805002044081f903e1bc0f83703e12c1e82817e0840fa7c7920040080062cc440080100a074008010020040080100a004008005807dc0282900a0ac0231b00a0a40283617a08402854606004008010020040081d00a004028010020040080100e0040281d00207400800584afc008050020140080500201c031f504e1bc133190520a41383617608413854814c5c0080b0020015e2b50007b98a82905612c14836170c4c2a18d00200188801002004008045fe0040080100200400805000af40030f00a0a40282b00a12c0282900a0d98682100a1517680900a0040280500202c1880b016004038010160040580100a00402801014c2c0580b0147b40380b014c241584301e12c0783301e0dc070b701cc1c078547be0017d8010020040080100a0015780500200178801002004058010020040580100a0040280060a0140080b014c0c1584309612c148290720d98082108e151ef = true := by decide +kernel
theorem c328 : R 328 8 0x801002004008010020040680100a004028130020340080d002004008010020340280e63a0140980101a004008010020340780100a08c0080d002004068050020140980101a03c071ff00a04c0980f02a03c1e52900a0140280500a014088050220640280d02204c0280d00a0140283d00a0440382702206402825078754088130ba0140e80500a03c0281107a0140681107a014068110120440c80501a0440980501a0241e80902a0241380902a0440c818bb2004008010020040080101a004068050020140980101a0040080104a0040080d002094121d500a01c118050260f18f8010920040080104a0040680f0020141280101a0040680101a014048050260040680902a0240a80902a0240a5ad002004008010020040080101200402813002034008010020040080d0020140385102a0140980101a0040080102e0040480100a08c0080d0020040280900a04c0080d0120540480101a034048130120527e801002004008010020740080100202c0080100a0040080058c7f40286f00a0a40284b00a0a402836186084028545ae00c0080d006004008010020047a80300600c058030020040080100a0040080500202c0284300a0d40283500a0b40285301e084028546b601c038090e60240380900e0240380902601c0680901e0244180701201c2d81501201c0a80902620c0381d01203c0780701203c078c500e034048090c602404809026024068090120540a80904e08c0481502a0240c5550020140080b00201c008010160040080500202c0587700e02c0086505610c0784b01e0cc0783701e05c0731d01e15176 = true := by decide +kernel
theorem c336 : R 336 8 0x10060340180300600c0680300a0340180d00600c0180300600c0280106200c0180259600c0280300600c0280301602c098b10263640982d0263886481707a161fa80300600c0180b00600c0180259200c01805016004588011b2004168014fe0019280018e03ca82690020040080064a0040080101a0040280700a04c0080d002004008010020040480702a0140980101a0040080102e004048150020140980101a004008090020140980101a0240a809002034068090260240a5130020040080100200400803002034008050460040180100a0040180300e0040180100200c0180100601c0080100e01176803002004008030020040e8030060040080700a1bc0232300a0b40294500a2540482100a151298030020040081d002004008010020040080102201437805072011908050520141b80704201423269008c840280500a0140281100a044028110260140680500a09c0283d00a0440283d0220640283d02204c2e80503a0140280f07a0140883d00a0441e80501a0440281100a0440980501a02404815012054048630220640c56b00200400801026004008050020140f80101a00400813026004098010260040081300a014a280503e00406801002004098010220040281303200400805002014008090120140081100206252 = true := by decide +kernel
theorem c344 : R 344 8 0x80701600c05807004bf4012d30060b41583505a149970d30b06340180300600c0180300600c0680100600c0180300600c01801000cb40180300600c0280300600c0680100602c0581308604c1a81305a04c2982504211c1d3df0020040e8010020040080a65a0040080100200400805000b4195805052014158050960141480506c344108050a8b5c0380b00602c0132b004b3c1682b06a0b42932819e1f8b0801002004008010020040080d026014008050260640080d002004008010020040680500cbe40281300203400801002094008090020141280101a0040080d0460140080502609c0080d0120210180502604c04815002062b58030060040080300600c002f700600c0080100600c0080300e0040284300a0d40283300a2540232701208402a805ae01c0880300200c0880500a0417a801006014088050220040181100a04193801006024008090060440c80500a01411803004c640280500a0140280502201c0881900a0440980501a0140280500a0440381100a1740a2f302204c0280d00a0140781700a0440a80502204c0280d0220240880502204c0280d012054048090260240a81103206294 = true := by decide +kernel
theorem c352 : R 352 8 0x100600c0180300600c0180301a0040180300600c0680300600c0080061600c0680300600c028030060340180500602c0581308604c988132d204c348241b266c1d40b00600c018030160298480300602c0380300602c0180d00e0040082b08603c1a80f06603c2980e6760386b80f0b0b5c00801002004008010020340080d026014008050260640080d002004008010020340080d00a03983805026004068010020041280101a03c008050460040680101a004068050020140983d1520040680f1a60390480502604c0781501e352ec80300600c0180300600c0180d00200c018030060340180300600400305006034018030060140180500602c0581308604c988132d204c3482466e66c1d3c900600c0580300602c0530300600c0580b00600c058010020ac2180f06a03c1980f0a60399c80e66603c2c2ab002004008010020040080d0020341281700a004028130320bc0080d002004008010020340080d00a03980805026004068010020041280101a03c0080504a0040680101a0040682466e014008050260f19a80101a03c6980e66603c2380f1a97bc02801006004018010020117f801002011988050060140180500200c0080301602c0580b02210c088790220cc0889501e08408a1b022119b880100207400801002004053310020040281d00200400801002004028010020016a20700a0a40282b00a12c0282900a0d86a82100a151ad = true := by decide +kernel
theorem c360 : R 360 8 0x80100207400801002001a63450020040281d00200400801002004028005b885c0282900a0ac0235100a0a4028361c20840285465e004008010020040081d00a004028010020040080100e004008005bcb6c008050020140080500201c0321504e1bc1334f0520a4138361be0841385476600c0180300600c018030060340080300600c0134d0060096c80300600c0680300600c018030060343920d00cd2c0082b0022140082d0021a4000dd000d1c2383a814d2c0580301601c01315004b5c0182d0560d41685269036c2c18d002001a38010020040080104a00c0080d00203c1280100201411801002004018030020340280100a04c01803004c4c008030020040b80300200c0080d00600c0080502600c5e20b0020044c8969a200c0180301a00c0180301a00c0180d00204c0180300600c018030060040034500600c012d900601401803006034008030e4d0c0982b0262140982d0261499f82108e0ea1b34301600c0580261e0096b82d0560d416852680cf42c1610020019f8010020040080f04a0040080419a0040080100600c0080d00a0040281300600c0130d00200c0080102e00c00803002034018030020340080502600c5e33d13225a26 = true := by decide +kernel
theorem c368 : R 368 1 0x20140282700a0140280504e044028110320140881300a0340232300a0140281100a0440c80504e0440985100a074028045c2014088050220f40280d0220140880502204c0280d0120242c81104e024318110320629f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c184) (appendSafe (cs c192) (cs c200))) (appendSafe (cs c208) (appendSafe (cs c216) (cs c224)))) (appendSafe (appendSafe (cs c232) (appendSafe (cs c240) (cs c248))) (appendSafe (cs c256) (appendSafe (cs c264) (cs c272))))) (appendSafe (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (cs c304) (appendSafe (cs c312) (cs c320)))) (appendSafe (appendSafe (cs c328) (appendSafe (cs c336) (cs c344))) (appendSafe (cs c352) (appendSafe (cs c360) (cs c368)))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 8 0x101a0340680d01a1ac0684d01a0342681901a1040680d01a0343589d4060342680d01a1943104d0820340687109a4bc0684d01a0302581b01a1042286520e034358410d617c3280d0821ac0686b03606a7e80500a0140280500a0142080503202c028110820141184114e044208050260140280500a0140c8050320440481b0221040282308229c0881f00a04c0280500a05c02819016014088410081240884100a04c0281900a194058310820440f80506202c0d80b0360442085b17e0141884008e02c0d80b0360440f8410be0141883120e054008010020040083100208c008010460040680101a014008050260040680100200418801046004008010fa0040680b01206c02831002034008450021140080100205c0080d0160040281b0020340083106229c0080d0621ac028310801140080d0621ac00865002034058310820141880101a02c0d80b03602c0d80b035f4c0480901633c0580901636c048170160240584101208c0582f0123140583f0160240581b0121840580903602c208090c20682180b0360243080b07e0fc6d8090c202c1f80b0360fc2280b0360fc9b80b03602c0d80b01602c2080b06202c0d80b03602c0d81a06e02c0d81b08e02c0d80b03606c1774f012024050410160240583101208c0503f0100f4058090160bc048470160fc058090160c40482301606c048610160243081a07602c0d8090c202c1f83f08a0241183e0720243080b0360fc0581b07e0bc058310160c40581b01606c0580b01606c0581b01606c0d84701606c0d03701606c0581b0360bbb20350280c81802e0580ac1002909a068130240460681081b0c206c1086109a06c3001e03806c0d8610340600b8710c20840d01402606c230110361ac0d86b03606c0d81b03611c1081b08e068004d10120240500f0160240582101205c0580901403404847016104048230160fc0580901606c048610160243081a01602c0d8090c202c2080904606c5380b07e0fc0b8090c202c0d83f01606c1f0090161041f0070340140581b01606c0580b01606c0581b0161040583101606c0d82101606c0581b03400c0581b03621bde80901202c4480b01202c7780902e02c1880904602c0480b05e0246a80b07e02c0480b0360243080b0620243080b01206c0581b0121840583f07e3bc0486101606c1f8450160fc0581b07e6540581b01606c058310160c40580b01606c0581b01606c0d82101606c0581b0340040581b03621b91 = true := by decide +kernel
theorem c8 : R 8 8 0x100e08c0382300c2440381501023c048070120840385b01201c0482f00e0741f93707e1140483100e08c048610360840385b0461340486108229c0381d0c22b40481b07c2340481b00e1840487d0360840385b0c240c048150360242b81a0e201c0e86115a0241f83f02e01c3a80907e0243083f05e024318090c60240480904e024118090c20243086003e0243086108e0243093211605044086108208408200fe05c0d07c0f60e03c8460ec1d40d861036084309030341cc308ad0341b8338170c20840d0590361182983903641c0d04d03606c0d8870360e40d8210340e80e01b036118058af0360e2aa81302604c098130260740981f02607c1781309a04c4081302604c0e8ad0461340f8560e204c098450261d40981f0be04c3881d06207c1881f0be04c3581b03608c2684d03e17c3a82e91e00400801046004128010020040080101a004068050020140980101a0041184514e004228010020040080101a0040680507c1bc028130020340084508a05c0080d0461341f81b0021140284508229c0080d08a0bc008450620042280101a0fc0080508a0040680101a004068440960140080502615c4080101a0fc1083e0320fc2383f05e10400801002000368010020042280102e004188000d611034805002014178010920040980100200400845002114008310021140283e0ce014228010fa004098010021140988107e0002b80508a07c408010fa0042280108a0041880108a11032805002014228010fa0fc6d83e0720fc0d83e0c60043e84505e0fc2383f35df4c04809014184058090160840481701606c0480b0820202f80b05e0242383f07e02c0480b0fa0243e80b01206c058410121840d05d0161d4048570160fc1f8170121841f8610ae02c0d83f05e02c3280b03602c0580b08202c1880b0a202c0d80b03602c0d81a02a02c0d81b04202c1881b14e02c0d81b08e02c0d80b0361045380b03606c178570020040082300016c008010020040080d0020340280100a04c0080d00208c00845002004008010020340087d00a0f82c805026004228010620042280102e1140b80101a08c1080508e1042380101a114178010020040b05702e0040683f0c215c028470020302790b0020340080d00a004028130020341f81707c04c1f84707e0bc0a8010020041180104a004000550020040080d0020340280100a04c0080d00208c228a7002114008310020040080101a0042280507c14c028130021f4008310021140084508a05c1f845034144008450020c40080108a0040682315a0fc0004f00a114208810020340084500a004028130021f41f9ad07c0441f00907e653e9 = true := by decide +kernel
theorem c16 : R 16 8 0x200400801002004008010460c4358050020140e81905e004318010020040080101a00411801062004118050102040281d00218c008010021140080d0020c40084501600402831002064008310020c4008310020c4180af00a00402831002194058db0140fc0284101606c00863046134058470166bba78010460041180108a00411801062004118090360041180504610417801002004000ad002004118010460c4358050020141180101a08c268010020040080101a0040680500c1fc028130020340080100205c0080d012004028230020340080d0020340280100a04c0080d01205c0403d01211c0482ee9e014028050082ac0280500a064028630120542081103e0141180500a014028050320143180b01206c0884100a08c208a702207c0282300a0140281700a0640581b00a04420804152044208050260143280503202c028110820141884014e0442080502602c0d80b0360442085b17e0141884014a02c0d80b0360440f8410be0141883120e1040082300208c0084500016c0083100208c0082106229c0080d046134020a30802840080d046134008010020040080013e0041080101a0240a84100a0bc0080d002004008010020340080d00a0183e805026004068010020040b80101a0240080508e0040680101a004068050020140980101a024be80804e0247480905df4c0280500a0104e80500a10402813032084028270220140282303217c0280500a0140281300a09c088080f60440f805046044208050460140280502e0140980b00a04420805026044208041361004c8050820142081100a044208050620442080506202c1080a04a0141182709a0280680b05e0442080a12ddec0082300208c008310020940083100208c008230620840481b00208c008010020040080100208c0080d0461340280100a08c0c85f002004008010020340080d00a0183c805026004068010020041280101a024008050460040680101a004068050020140980101a02469808046024238091a9c8c0082300209400801002004008010020340080d00a00402813002034008310021140084508a05c0080d0461341f81b0021140284508229c0080d08a1c4008310620040080101a0040680507c23402813002034008010021140080d07e004028450020340080d0020340280100a04c0080d07e6b41f02107e11c1f994f7a0140280500a014028050320140c80b00a044208050460440f8050260140280500a0140c8050c60240a81b02207c0282300a0140281700a06405805022104020950221040281300a0640286502202c0884100a0c40881f00a0c40581b01606c088410b62fc0283108024c0581b01606c0881f08217c0283106241bd3 = true := by decide +kernel
theorem c24 : R 24 8 0x2004008010020040080100201403805002004008010020040080900e0540280104a004008010020241280100a09400801002014048050023ad2a8570f215cb185740e15cb181b08e15c234a5012024050fd016024050fb0103e4058090160240582f01211c0583f0160240581b012184058090160243081a1ee02c0d8090c202c1f83e1ea0243083e1e60240581b07e02c0d83f05e02c0d80b03602c0580b01602c0d80b03602c2b85701606c0d84701606c0d82ed103c40a0ee1d83a8740e61ca068710e105c37c2681a1ba06c3081b0c206c300da1b035c0d0d50c21340d0d21a205c3081b07433c0d85e19a0bc0d81b03606c0d85f0361ac0d83b2c606c0d84704206c1783aa2600411823002004008010460040680101a0140080502600406801062004008010020340080d00a0184880502600406801062000658010620040e82315a004068310e20040682309a014208061920140984105e0040682309a0040080102e004068090020141180101a0040680101a01400805026004068090420201a80908e024178150020040084508a0040080101a004068050020140980101a00400801062004118010020040680101a0140408900a04c0080d002004008450020340580100a0c40080d0020c40082300203418871002034118ad00a1040086100a04c2085f00203411a530020340080d00a00402813002034059ad0140cc05847016653de80018e0886280104a0041880104a00061844182004068230982f85e81b14e0002d8041761005c80101a09417801002004228450020005880101a004060ad02e0105580100a0484e82f002034008010020040080d0020340208e10e0140980101a0040080102c1b40b8010181840080508e0040605505e0040680101a01400805026004068cf0401001800f08e224178f10020040080100208c1880101a004068050020140980101a00400801002004188010460040680101a0140408500a04c0080d002004008310002dc008170020340580100a0c40080d0020340080d00a004028130020340080d0621ac0080d0621ac028410002d40281308217c0080d0621ac05a510140bc0595b0160bbde8010460041180108a004128010460c41080101a08c26809036004118050461005980101a08c2680104600400800162004118310020340080d0461340280013e0140984105e004068010020040081d0020340080d00a01841805026004068010020040b80101a024008050460040680101a0040682309a0140082300a04c138a90020340497d0100b4048e90120bc6d = true := by decide +kernel
theorem c32 : R 32 8 0x100e02c0180300e03c0a80f00600c0780e29200c0780d00601c0680f01c51c0380f0120540780f01200c0180f01e00c0180f0020041584307e0d41f82f07e0cc1f9ab07c34c1f01907e1625214428600c0414100a00c0180901e03c0713f00a03c0280d01e0140780f00600c0480f01e0389e80901e0240a80f0020041584307e0d41f83307e14c1f0f507c4ec1f01707e1623180300600c0680301a00c0180300600c0180100600c0680301a00c0180300600c018010021740180d006034018030060340680300a034018030060040180700e04c3381306a04c1681305a04c298230421842c52827200c0180e26e0209a80e2660040180301e03c0480f01e0389880100600c0080d01e0041280f01e00c0180f01e0240780e25e03c0782501e0241280f05610c1f83507e0cc1f86907c3441f03907c4b41f858a504ac0580e250498921222420308f80e23846c0711901e0940780f01e03c0780f01e03c0794c22c4540782501e03c0780d04a0388480e20203c0780f01c44c0780f01e0941280f05610c1a83505a0cc178521e60588810f08e162cb80700e0208680900e0240680701201c0480701e03c0480701201c0480701201c2e8142160240780f00e0340710900e024048090120240480904a0940499708606c1a82d06606c2981b0760680a81b0fd3f40310700600c0380f00600c0780e20a0240780101e0940180701a03c0710300e0040782500603c0710100e004018030020041584307e0d41f82d07e0b41f85307c33c1f01307e1623c801002004008010020040080500e014008010020040080100202403805002124120ff0020040080101e0940080504a0040080100a0240280136210c2b9670ae5942b8690ae0ec0d0370ae2325d = true := by decide +kernel
theorem c40 : R 40 8 0x200c0180701200c0180900e01c0415300600c0780901e02401803012024048082ea0140080901202c2180b06a0fc1980b0a60287380a07e02c1780b0b0f240380701e01c048070060243180300e0340380902a018b98070060240680300e02401803022018a88030044dc0380300601c038090560243380906a0b4198090d20207280807a0242c48f00e01c0410701201c0080902a00c0380d00e0243180700e0040480d00601c04803006044031630060088c80700600c038070120ac0482b0120d416833012254040e301009c048fa8f201c058030060240780301e0340180701a03c0717100e03c0481501e0240480300603c0716900600c0780f00600c0080105610c1f82d07e0d41f83307e14c1f0dd07c0841f8588c600c0180300600c0180301a00c068030060140180300600c0680300600c318010021941280300600c0680301a00c0180500600c0680301a00c0180100200c0c8030c6004098010320944e80901204c3381340a04c198130a6048b783104215c1d6050220440816d0221440316b00e0440381100e0440794d01e01c088070920544e81100e1740a81100e0540716900e0540885d00e1940a8110ba01c0a8110ba01c0780f02203ca681100e01c0380736219c309670c259cb29650c214c300db0c007b0280700e020b380900e020b280703a0240380902a018b180f01e0240380904a01c0e80902a01c0480f01e0940385d01c45c0380902a03882809046024118090120240a80902a0240a81505610c0d84b0520cc0d8370343640d01d03611ae11610a0578ae15a2b0558aa1522a0538a68150ba050a585d02a6cc2e8142904fc2e13022a1740a81502a0541c84309612c148290720d87b0d6074069d9 = true := by decide +kernel
theorem c48 : R 48 8 0x100e01c038030120340180900600c088062da020c980902201c2e8030120340180701a02403809022018c88030044ac03803006004008090ce0241a80905e0b4168090a60207880806a0242c4bb01e03c0180301201c0180300e020af80300603c0480900e00c0480d00601c0680900e024038030060040080b08602c1a83f06602c1780b0a60287780a06602c2c40a31e018c680b012028c580e31200c0380c30e038c28063060240a10701e038bd8022f20340117301e00c0116a2cc5740114501a0089413824c434018030020041682d0560ac1a83505a0b4178521f83b02003108e162aa80701200c0580d0060240380300601c0415b0106040180224a0240180300602406803012034048090120240080101619c0583505a0b4058530160ac050eb0140bc0585886e01c0380f0160040417f00601c068070105f40380900e018bd80701200c0180701a01c0381100600c088062b200c0112300e00c0180701a01c03801002024178090860241a82d066024178081d2020168090b14a40417901601c0480d0120240080301201c038082ac50c0180901c48404801006024048082ee024048090120040080b08602c1a82d06602c2980a1f602c1780a05602c2c437006034018030060340180d00600c0180d0020040680300600c0180301a00c068030060140016500600c0180d0060340180d006014068030060340180d01a1340180300a00c0181900618c008130020540480902610c098350260b4098530260bc1882108e1632e80700e03c0380900e01c0380901a00c0181100c5540180223e01c018030020040482b01219c0483505a0cc048530103e404029012161ad = true := by decide +kernel
theorem c56 : R 56 8 0x4398071d202c0480b0e603c628070e60240a8730e60240a8030e60340780f1321cc078010061cc06899002004398f51121cc01801006004008cf05633c158cf0f233c1698b0d233c1098b07633c234e700e01c0780701201c048070e601c0380900200c0380100201c0e8070060040180700e024158090de0243c8cf0660243480902e0241d80908ce1c038070122640480701201c0480701209c0381d01e03c0480701201c0480f01e01c0480f012054078250120240480901209c048230120540a8eb0de06c3c82906606c1b81b04206c2a81b08d2ec038070121cc0480701201c0480701209c0381d01e03c0480701201c0480702a0240780f00e0240780902a03c128090120240480904e0241180904a0947586f0361e46d8330361a40d8210360ec0d8469fa0740e8251ea08c0e8d503a09c0e82504a08c0e81503a09c0e8a50460946a85d04e0941382304e08c0a8141fe0ac3788741e8350588733010c10887074f240380b00200c0380f02a03c0780100203c1280f00e0240780f0120540180f01a03c0480f00603c0080301e0340080119e1bc1f87907e11c1f83307e1a41f82107e0ec1f84689a01c3980100601c0780f0020040782501203c0780701e03c0480f01209401801006004008cf0de0fc3c83f05a0fc1683f0d20fc0b83f4120fc2339d00e01c0487301201c0480701201c0481300e0340a84d01e03c0480701201c0480702a0240980703a0545280901e03c0380901e09404809012024048130120340a84d012024128251d61bc0d8791b60cc0d8690360840d83b03611ad6 = true := by decide +kernel
theorem c64 : R 64 8 0x401803006008d580300600c06803006008d480100600c0680300600c0180300600c0080e34e00c0680300600c0680d00600c0180234a0040180f01c4040782501e0ac219432866d41990b2d415c0b1a234211c7353f0020040080100208c0081d0020040e80900201400801002004118314ae0040e801002024118010020940e8a50020740080033e03c03805002014138010460241182700a0040480902a104378410960a4148410721041c81a09a1042a5c300600c0180301a00c0180300600c0180100600c0680300600c0180d00600c0180100067c0180d01a2740180301a1240180500600c0680d00600c018050060140180f01e04c2181326204d088132d204c348440965fc1d56b0020040080100204c008030021240080100203c00803002124008010020040080300066c008010020f40180101e004018003320240280100a04c0180101a014218050f2014198050a60140b80433a0fc1d80508d4fc018030060340180d00600c0180300600c008030060340180d00600c0180300600c0080104a00c0680301a00c2480301a0141380301a00c0680300466c0180504e00c0180300200c0780f02619c098350260b40982d026148248170ae0eaec80300600c0180300600c0680301a00c0180900600c0180300600c0680301a00c0180100e054018030060340180d0046640180900600c0680301a00c0c80300202404827012054048150120c42183106a0b4198310a60c0cb83008e06c1d5d900600c0180300600c0180301a00c0180300600c078030061240180300600c0180300600c0184900600c0680300600c0680300203c048010021bc008350020cc0082f0021a4008170006541f8589a201c0380700200c048070020040381d0121cc0481100e1740480701201c008090260040381d00e00c008030020040486f0120d40482f19e0b4048690120840483b01211a1b = true := by decide +kernel
theorem c72 : R 72 8 0xdf8050220140783d0060040180f0220140780101e03c6a80500a0140180f0220140783d00200c0780e21203c0180f0920240780504a03c048150060140682b0860fc3c83f0660fc3483f02e0f8de83f0760fc2353f00600c0180301a00c018030060040180d0060340180d00600c0180300600c0080104a00c0680301a00c0680301a00c0c80301a0040980301a00c018030060140680300600c0080300e01c098670260d40982f0260b4098530460842b858bb200c0680d09a00c0680301a00c0680301a120dd80301a00c0180300600c0180d00600c0081300600c0180300600c018010006dc018030046ac0180500600c018010061c88381305a04c1581306a04c168130a416c108470756040180d00600c0680301a00c0180300600c0180100600c0180d0060340180300616c0080104a00c0680301a00c0680301a00c0c8030b60040980104a00c0180301a00c0280300600c0080300e01c098670260d4091b90260b40985304605c2b83ac0a0040080104a000db801002004008050020140080104a0041280104a0040080101e00400823002094071b10021740080101c69c0080504a09c0280100a0040780e20a0ac3785709615c1485705215c1b05902e15c2355500600c0180300600c0180300603c0180300600c0680300600c011b500600c0080300603c0780100210c008350020b40082d0021a4008170006cc1f8e679200c0180300600c0180301a00c018190060340080300600c0180300600c018190060340080e36200c01803006034018490060340780300600c018190060340080301e0388180f02a03c1282b0861141a8450661143484502e110d78470757640180300600c0180300600c0680300600c0180300603c0180300600c0180d00600c0180301a00c0780300600c0680f01e004008430020d40082d0020b40086900205c001ad07e39a3c = true := by decide +kernel
theorem c80 : R 80 8 0x80300600c0180d00600c0180301a0040180301a00c0680300600c01803006004001c50060340180d0060340180d0060640180d00204c0180d00600c0180d006014018030060040180700e04c2181306a04c1781305a04c2982304211c1d5d9002004001c5002074008010020040280100a00400825002074008010020040381100208c0081d00a09c0085d002004071c304a0140080500e0140080700e1741586f0c212c308290520a4308370c208430854a5200c0180301a00c0180300600c0180301a0040180300600c0180300600c0180100070c0180300a00c068030060140180d00600c2480100603c078134ba04d0b8134b604c1681342a11410a134b13440280504e0140280500a038e080500a0441380500a014028050060440c80102204c0180500a004008051e86fc0180500200886873006044158110560443c81105a0444a0610420441d81108d2ec028110060040181100a044008050223540281100a00c0081100a0441380100602404803022014028150020440980300a1240384300e0d40383300e2540582100e0bc0383b00e11a3c80500a0140280500a0140882700a014088270060140680500a0140880300200c0280d00a0040080503a00c0080100601c038030220ac0886f0221e4088330221a4048170220ec0884691e00c0680301a00c0680301a00c0680301a00c3180301a0140682709a00c0680300600c0680300600c068030060340280d02600c0180300600c018030020040e80300600c0180500600c0180100601c0381305604c1581306a04c1681312817c108270758c40e81d04a3d41181d1aa0741381d04a0941181d02a0741381d14a08c128d50ba09c1282704609c1181502842c1586f10e12d0682910e0d82e82110e0e9e4 = true := by decide +kernel
theorem c88 : R 88 8 0x8030048840521f0020140080f04a03c078d500600c0180f00601c078d500200c0680101e0940780f01e03c0780501e0f40080f04a02c078010020040780500203c1280f01e5340380f0021241584307e0d41f83507e0cc1f86907e05c1f1cd07e1530d21d0160390d21842c8540721242203c1e20e4188290480e40e0390280f01e03c0780f01c80c0782501e0940780e3860940780e34e03c0780f04e03c121fe3fa03c0780f01c4c08b11501e054071f90487d41584309612c148330720d8338163d472c23854c8e00c01803004804018030061240180303200c0684913a0040180309200c0184900600c0180303200c0680101c7fc0184900600c2484901e008d280300603c0180f01c44c078c501e0947b84308a4c42283308a1a4228170887a4bf83ab860340680d01a0340684901a04c0680d01a0344e80d032034098243fa0344e80d0921241e80d0920341e80d1884bc7b8431024c4409691021a0328172fe0e9ef1fb00600c0780500203c1280f00600c0280101e038fc80f00600c071b501e03c0780f00600c0280101e0940180f01c4f40780f01e03c1282b0860fc1a83f0660fc3483e3ee0fc0b83e3ca0fc2c4d1002004008010020040080d0020340780100a004008010020040080d0020340280100a004248243ea0040080101a0040680f01e014128010020340080d00a0040280101e1240781501e0940782b08615c1a85706615c298563e418c0b8570b17bc00801002000f880100200422801002114001ef0887b40280100a0bc0c82f00212400845002004008010020042280108a0141f1eb00a1140087d0021140080108a1141f800346014228571020040080108a004228443d20140080508a158f38010fa0fc1f11100a1142b82f07e36c1f1e507e11c1f9aeec878c128443c0778ee1db08a080ec1d63a874c171d105e0944e8450e21142284508a110e71cc39615c408450e21143884508a114108703786b0d085714e204228443386542b85e392984228711b44b08785705e080e38471de97acb = true := by decide +kernel
theorem c96 : R 96 8 0x100600c018030060340180301e00c0180246e00c0180300600c0180d00600c0121100600c0180300600c0180c26e01c008010560043380106a004198010d20040b8003b211c1d46300600c018030048d40180300600c2480301e00c0180300600c0123100600c0180301a00c01803032004018030060090780300600c0180300600c0611d0e60040082b0020ac008350020cc0086900205c001ef08e0eaaa80301a00c0680301a00c0680301a00c0680301a1211980301a0141380301a00c0680301a00c0680301a00c0680301a00c068190060340083d0060340180300600c018030020010680300600c0180500600c018010061c89a81305604c1581306a04c168130d01ac0b847075ad4018030060091880300600c2480301e00c0184900600c0180300600c0c80301a0040720b0061240180301a1240780235200c0180303200c0684913a0040180f01c46c078c501e0945884308a3642283308a1a4228170887b47183ab5a0340680d01a0340684845e0341e80d01a0340680d032034098244120340684901a0f40681901a04c068c42662c4218811b2204198810d01a40b8e3074f240080045a004008010020f4018010020040080f00200c008490020040080300200401800456004008010260040180045203c0080300089c04805002014098030020940284300a0d40283300a1a40281700875c1f85900a0bac080300600c0180235600c01803006124018030061240180301a00c0180300600c0180d0060040180300481c0180300600c018030060308c807002004158010560041a8010660043480102e000ea8470753f4008010020040081300200c0080100202c0780100200400801006001128010020040980100603c0080300088c04805002014098030020940284300a1e40283300a14c0281700873c1f83b00a11a68 = true := by decide +kernel
theorem c104 : R 104 8 0x10020040081d000954008010020040280100a0040081d04894c008250020940080100203c0080e4a20040e80504e0041280104a08c0780100a0040280033e0140080f01c5241586f0ae12c2b8390ae0a42b8360de0842b854b0200c0180300600c0180301a00c018190060342489d00200c0180300600c018030060640180d0020392880301a00c0180301a00c2480301a03c018030060342480303200c0684913a0040180f01c51c0781501e0941584308a0d42283308a1a42281708893c2383ace600c0180300600c018030060340180301a00c0122100600c0124d00600c0184900600c0180303200c0180d00092c0180300600c01803006030958070020043380106a0041780105a0043480102e000f18470754a40180249200c0180300600c2480300603c2480300600c0180300600c0180301a004018030060090d80300600c011bf00600c018030184a4398010020b40082b0020d40082d0021a4008170007842383a9fa0092380c48a00c0180d006009218030189011f80235600c018030048ec0180d0048dc018190048c40022d00600c0180300600c0180043c86401803006009008010062209c1271107ec1682d0560ac1a83505e1a0368163e077c6883ab8600c0180300600c0180301a00c018030060090b80300600c0123d00600c0180300600c0680300600c0181900600c068010044940480100219c008350020b4008690020ac008170007742383a97600c0180300612401803006124018030061240180301a03c018030060091d80300600c0180300600c0680300600c0180242a00c0180300600c018030060340112300e0040082f00210c008350020cc0082f00205c001db08e0eacb80300600c0180d00600c0180301a034008030060340180300600c018030060040021300603401803006034068050060340180301a00c0184900200c01803032121198010008e40780f02610c098350260b40985302605c2282108e0eae1 = true := by decide +kernel
theorem c112 : R 112 8 0x40081d00207400825000954032770020740281d04e2940081d002074008010009d40081d0460140081d00a0040e8010020040081300e0040080042a0040280100a0040e805002074038062b209c1c82708609c2582905209c1c08304209c2a5ef0089cc0280500a0140280703a09c0880500a0140280501201c0825b00a0740280501c84c0281107a0113881100a0240481104e0141126e4da0440280901054c088270089ac0a26907210c2584b0520a41c8361020841c83908e152d680103a0040e80104a0040e8010460040e80504e0040e801002004002670020040e80703a09c028010020040080100e004008004220040280100a0040280100e018a882705609c378270960a41482706c1fc0b8270a95540081d002074008250006dc00823002074038150020740081d002004008010020740280100a074098010020040080700200400207002014008050020140080700c58c1382b04e0ac1384b0520a4138940fa08413854aaa001328010020013180104a0040e80100201400805002004128250020940080f0020940080104a0390280100a004128010460040e80e40603c2e80504e004128050020140080f01c53c1586f0ae12c2b8290ac9842b8360ee05c2b854b860040e8010620040080100200400805002014008010460041280e4be0040e80104a0940080101e0040080101e0040280100a0040280101e038a682b0de15c1485709615c1485706c1d4108570a9344038070109740480701201c0425b00e0740480701e03c0488300e01c0e81501203c0780701080c0782501203c0480904602413809046024048090120540a9b30120540481504852c1584303612c148330360dc0d8210349640d854b5a00c0680d09a00c0680301a1212b80301a0140682709a00c0680300600c0180300600c0180d00200c0180300600c018030020012a80300600c0180500600c0180d00200c0580b0260bc098430260d40982d0266ac1282108e0eacb = true := by decide +kernel
theorem c120 : R 120 8 0x40380701225c0480701201c0481900e0340480701203c0488300e0240381d02a0240c80703a0545280900e0540480f01e01c048d501e0340480f01202411809032024068090120240481502a0240a80902a0944e82b08606c1a8ef06606c3481b0420694981b0759cc0080d0020040080104a0040e801002014008050020040080d002034008090020340080101e094008050020041180103a0141e8070ba0141380104a014008050020240481513619c2b8350ae0b42b9450ae14c0d8170ae152c080103a0041880100200400801002014008050020041281d14a004128010460041280e5220040e80504609c0082500209412801002004078010020040780100a0040280100a0040780e2d20ac3785705215c2585705215c1b08d04215c2a5d900a0140280500a014088050220f40281d0220140280500a0640280900e0640280501e0140883d00a094088050220240882700a08c088050120240a81104e014128242960e4218750961d41487506e06c108750721d42a56b0020740e8010009f40080103a0113980100a0040e8004ca0040080100e00400825000a3c0082300204c0e28d00896c0081d00a09c0081d0020010e80100a0040280100a004038062c209c3782709609c1c82905209c1b08b04209c2a5c30020040027b04a00400805002014008010020041280103a004008090020040080f002014008010460040e80507a0042e80504e004128050020140080901057c1c86f0ae12c2b8290ae0e42b8361120842b854a520014581c512004188010460012a286508a094080103a0113f82714a000db8004fa0040027b04a0040027500a0013380507a004002630020040025d0020040021a4320040280100a00402801130598ae8290520ac1584b0960a41483906c21c108470a98c4008010020040081d04601400805002004008010020041180103a02400801002004118004f085c008050020140080500201413801046014138010460240415b0821bc2084b0520a4208370820a84282108215294 = true := by decide +kernel
theorem c128 : R 128 8 0x400801002004008010020340080d00a00402813002034008010020940080101a0040e82514a0140382300a04c0084904852c008010020940080d01e004028250020340080d0020340280900a04c0080d012054048150120940481505610c2b8350ae0cc2b8530aca740d8210ae11b7080d01a0340680d01a0640681301a0340680d13a0340c84829604c0e84d01a0342480d07a0340c80d02608c0a81536219c40967102594408525360ec438207be04c0981302604c0981d02607c0981f05e04c2681302604c4081303a08c2685f03e15c1c81f1024340981308a04c3a81303e2040987103a0c40f83103e17c0986b03606c2085f1921d4438c925e074644fd00600c0180d0060340180300600c0180300200c0180d0060340180d00600c01803006004008250060340180d0061240180d00a09c0180d00600c012250060141380300600c0080301e03c098670260d40982d0260b40985212a05c2b83abb200c0180300600c0180301a00c068030060240180300600c0180301a00c0680303200c008070a2054018030061240180d00488c0180900600c0680301a00c018010120241380902a0240a80906210c1883505a0cc18853060a64180930360eaf7801002034008010020040e805002014008011ea0040080100e00400825000a5c0082300204c0e8a100a0f40081d00a09c0081d0020011080100a0040280100a004038062da09c3782709609c1c82905209c1b09104209c2a5810020040e8030020340080103a004008310020040080e52a0040080503a0040180101a00c008010020040080100a004008f500600c018970060040080100201400801008878b580505a0141580506a0141a80505a0142908f0420142a5c30060140c80300a0140080500a00c0180301200c028030320040180d00a0140280502201c0281107a0040281d00a044008050020140080503a01c02801002174088430220d4088350220b4088530120840882f022152aa = true := by decide +kernel
theorem c136 : R 136 8 0x80300600c012ad00600c0180d006034018190060040380300600c0180301a00c068030060240381500600c0180d006034012270060240a8030060340180d00600c0480301209c04815012054048310860c41a82d0660c4348305560c05281b0b18140180300600c0180300600c0680300600c0180300200c0180300e00c0180300600c0180700e0040082b0020ac008350020cc00895002084002a90120e9e480301a0342680300600c0180300600c0280d04e00c0180d00600c0180d0060340680300600c0680300600c0180d00600c0080103a00c01803006014018030060340080301a01c0381308e04c218130f204c1981308c27c108270756b40180300600c0180300600c0180300600c088030060140180300600c0180301a014008010560044980106a0041680112a0041080105e0441d38700600c0180301a0340180301a00c0180100600c0180d01a00c0180d01a1340180d0060340180301a004002a700600c0180d0060140180300600c01801000a940180300200c0480902619c0982f0260b4092a102614c1882108e0ead680054a0040080d002034008010020040280100a0040080d002074128a50020040e80104a0040280104a0141180104a0041280101a0040680101a01c0a8110b60040080f04a004028250020140080500201c0385d05619c2b8350aca8c2b82d0ae14c308170ae11b3981254204c0981302604c0e81303e04c0f82f026134098130be17c098810260740988103e15ca281f1024340981308a2040987502607c408c903a04c0f81303e17c0986b03606c208a70261ac3a88703a3228980300600c0180300600c068030060640180d00200c0180d00600c01803006034018190060340080e52200c01803006034018490060340780300600c0680303200c0680100603c0717101e0540782505610c2283508a0cc2286908a05c2229f08e0eb0d = true := by decide +kernel
theorem c144 : R 144 8 0x40180300600c018030060340c80100600c0180300600c0180303200c068010089bc018030060340180303200c0681100600c01801006024048010260115a81d0860741a81d05a074298310420741799b07544c0680d01a0340680d0320342681301a0340680d01a064068130389b40680d0920341380d0c60341380d1885d42f8430be0d41682d0be148578213360e9e480300601c0280500600c02801002011358030060040280100a00c018050020115a803012024028050260442181106a0441981112a0415980b042044178111f4fd400801002004008010020340080d00a01c02813002004008010020040680101a014038050021740a2690020040080d002034072390020140a8010020340080d00a0240280101218c048150120540482b08606c1a82d06606c4a81a56206c1081b1f586c0180d01a2740180301a00c0180301a00c068190060140680300600c0180d01a00c0180301a0141e80300600c0180300600c008004ce00c0180246e00c0280300600c008030e45cc098b10262c4098d90260b40986815a05c7183ab5a004098010020040081300204409801026004008010020040081100a0f4028010260040080045a00408819002014098010020040880100a0040681255e03c07805000ab40f8b103e3640f82d03e388558170ea1640f8aaad600c0180301a00c0680301a00c0180300600c008030060340180d00600c0180300600c0080104a00c0680301a00c2480301a0140682709a00c068030060091580300a0341380300600c0080301e03c098670260d40982d0260b40985215205c2b858c360340680d018abc0680d0320340980d09a0340680d01a0640682703a2940680c4520341380d0c60341380d02a0542f8670be0d41682d0be1485382110e161ef = true := by decide +kernel
theorem c152 : R 152 8 0x100a0141380500a0140280e5860140180501a0140280500a0040881300600408813006004008044fe004008045809040280300a00c0080300200c391830e4afc0882b0220ac088790220b40889417e08408a1b02211aaa80301a0342680301a00c0680301a00c0684857a00c0680300600c0680d00600c068030060340081300600c0180300600c01801000aec018030048fc0180500600c018010061c95c81305a04c1581306a04c168130a42f4108470756b40180d00600c0180301a00c0280d00600c0180300600c0180100600c0180300600c018010009ec018030060640180100600c0180100603c0781305a04c5581306a04c178130a611410a190b12ec018030060340180d006034018030060340180300200c0180d01a1340180d00600c0180300600c008004f200c0680301a00c2480301a0141380301a00c068030048f40180500600c018010061c8c08130ce04c1a81305a04c168130a42dc1084707586c0180300600c0180d0060340180301a0340180300a0340180300600c0680301a00c01803006014008230060340180d00600c0180300a00c0180d006034018630060340180300a0340180901204c3781306a04c1681305604c4a0b5042105315ef00600c0180300600c0180301a064018190060343184d00200c0180300600c0180301a00c0c80301a0040327700600c0184900600c2480301a024018030060343180303200c0686309a004018090105f400825012054188430620d42283306214c18821060adc2383ad1200c0680d09a00c0180d01a1340180301a0340180301a00c0680501a00c0680300600c0680d00600c0180d00a0f40180300600c0180d00600c008004ea00c0180247600c0280300600c068010060344c17b0262c4098e30263640982d026388588171c60eb2380300600c0680301a00c0680300600c0180301a0040180301a00c0680300600c01803006004002710060340180d0060342423300603402827006034018030060342480300a00c0180300200c0780f02610c098350260b40982d02614c2282108e0eb0d = true := by decide +kernel
theorem c160 : R 160 8 0x10020340080d0020040e8010020040081d00a0040281d0020040680103a0745280104a0040680101a0040680702a0040680054e0040080100a0040281d002074008004960040280100a0040280100e018c88270de0997082706a0b416827128324108270a991c018030060340180d00600c0180300600c0280d00600c0680301a00c0180300600c018010020940180d0060340180d006034018630060340180300600c0280d00600c0180100601c038130de04c1a81334604c1981312a1841085741170c0180d0060340180c5b4b540180d00a0341384d00603401803006034068030060340180301a0040980300600c0180300600c008005be00c0180248e00c0280300600c008030e463c0982d0260ac098850260b40985218e0842383ab5a0340680d01a0340684d0320340980d01a0340680d0320340981c5ba0340624848a0341380d0320340980d1d06342f8670be2141682d0be1486282108e0e9ef803004b6c0180300600c0180d00603c2480300600c0180300600c0680300600c0680100600c0180250e00c0124300600c0123500600c0180300600c0687230e1c96c80105a0041580106a004168010d2000618005ae11c1d581006034062d50060340180d0060340280c584af40180d00600c0180d01a00c0180d00600c0680102600c0180300600c01803002001428030060092180300a00c0180301a004018725a604c1681305604c1a81305a04c292d104211c1d5c300600c0180300600c018190060340c80303200c0684913a0040180300600c0180303200c0680303200c0680101ca0c018030061240180d0061240180d01e00c0181900603401819006034242cf00200c078c501c6140781501cb341584308a0d42283308a1a4220c1088b2c2383adc20340680d01a034068190188bc0980d01a0340680d032034092945020340684901870406819018b240980d188b1c1584306a0d41682d05e1496282108e0e9ef = true := by decide +kernel
theorem c168 : R 168 1 0x40180d00603401803006034018030060340180300200c0180d01a1340180d0060340180d0061240180d00a09c0180d0060340680300600c018030020014b8030060092680300a00c0180300200c3919302619c0982d0260d40982d0261486582108e0eb18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (appendSafe (cs c112) (cs c120)))) (appendSafe (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))) (appendSafe (cs c152) (appendSafe (cs c160) (cs c168))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 8 0x4138270ac2a42082614c2942888704e1442f82614615c2b84104e1d42b85104e21c2885f04e2b4430a10821584f8610ae2b440851036144208510be1043581b0341140d07103641c1586f23e1e41683323e2500a82123e0ec8f846b5a0340680c13a0304d80d01a0340681901a04c0680c1320343880d01a0340681908a04c2209701a1ac0687012824c0604b01a0304808f01a15c568810320340980c0e410c1586706a0d41682d05a0b41785202605c23858ad60340680d01a0343580d09a0340684d0ca0340980d01a0340686b13a80c0684d01a0343280d0620884680d0e21349780d09a0340608b0fa18c0d80d08221c0686b0ca1ac5f83101a06c0d8a10ce2841a82d05a284178a1496450078470757640981302604c0981306204c2881303e17c0984d0be4bc0981302604c0e81303e09c4381f0be04c2685f25e04c090890261440981f0be0484381d0621043585f03606c0f85f060214518671461e4168331461480682123e0ec51846b5a0340680d01a0343580d09a0340684d0320340980d01a0340686b01a1340680d0ca0342082314e0343880d0e20340608301a1040686520e0343586501a1043585f03606c5086f1420d41682d1420bc50868016084ac858ad42040a9360fe56c748ee0fa06c7481b0be3a42681b26e06c3081b0c206c3007b03617c308ac0f01dc0d0751de1840d0730341c49b87103606c0d81b03617c0d86b0341001f82b0de1e43c82d06611c3400904211c1d84708d600378140d81a8340660c81883084c0bc1740d05b0341640d86103415c3084d0361840d8600a81482881a09c13438860094120238610341102181b0d606c3581b03606c0d81a0800fc1584306a0d41683305e1481e03a00c01423858b580e4530360680c81802f0400b40b02a05009c1702508e450119152824541094131c0800f01d2b006ca098f2280600b8172820800a0132b21180882f22a6a48a00e01802cac91d22a0b80482000c010018460020ba9f = true := by decide +kernel
theorem c8 : R 8 8 0x20342680d13a0340680d01a0340681901a04c0680d0d60343887c2220342685710e0343880d0d61ac0680d032034098441f60340687d01a15c0681901a04c069360b20ac338dd05a3741a8dd05a3742902304211c1d5550320640c8190320642d8190b63240c84d03a0640c8190323240c86309a2fc0e8561f20640c87d03216c648190e21d40c85b0ca16c5f8190d60743281b0360742f8571004388682b0ce64d0299306664c299150426488584707565c0981302604c0981303a04c2881303e17c0984d02604c0981303a08c138a510e04c090c10261440981f0be0488481d06207c2081f0be04c3581b03607c2f83020e28c338a30f20b4198a30a40841091f07628c2353f03a1340e84d0384140e8a508840c1181c2020741381d08a934228710461ac0e84d0c03fc0e84d0883f4220fb04629c0e8ad0ac3e40e8ad04e294438230882fc3a82708a09c118270461843005505619cc88353220d41682d3221480f821322153020f71483d0790f01dc3b0758861d0398728a715838c568a61bc2f05688612e2184688714c1e8290510561bc2584b0520a41c83603a0842385470e0340680d09a0307080d01a0340681901a04c0680d09a1c49780d0e20340680d01a0640681308837c3e0dd01a1342b88701a1c4068710d61f40685701a0640608b0260303a04f05619c6e8351ba0bc6e82d1ba6a80c82108e0eacb0db0921f06c0d61a834c3e0d019e1f4640cc194320630c41861f43887d0fa1f43e87d0fa3243e8701802f85e87d0e21f43e0ab0e02784808f0fa1f43e8bf0fa1c05d0b811020c7704808e3b8380b616a0ac2183506a0b41982f0d005c0b0b216211c1d63101a034060af01a1340680d01a0340c80d0260340687101a1340680d01a0340c85b0261d05680d0d60342686110e0302580d01a1f0558710c20340c8630260343086105619ca08352820b41682d28214ca082108e0eaaa = true := by decide +kernel
theorem c16 : R 16 8 0x40614b0985240689d01a1ac060e028c510a114101a1309f13d10e4bc0609b01a0340613b0e2034061330320309381224a0340680d01a0340c80d0244087980d0183606b80c1520340c80d0260303f06b05a0b41582b06a0d41682d05e1481a82108e0eb1880d01a0340680d09a1ac0c80d0260340680d01a0340686b01a1340c80d0260887880d01a0343580c2703540684101a0640681301a0645f80d0d604c2f80c26e568348a10ce2841a82d05a284298a10540cc108470b15540684d01a134068710183843113501a1341388701a1340684d01a0340613301a1343581901a1340980c2360340680d01a27c0c80d0260707780d01834c0682701a0640684d026034268e80ce17c1785f08617c1a82d05a17c1703104211c1d5ef0320640c8190320643184d17e0708c8190320640c85b0c616c6481909a070800ed0320643e0d103216c6481826029c0c8650ca16c5f8190d44b8968310323b82f81d0bc4a89482f0860d41a82d05a0bc2902f0420bc1784707565c0684d01a1340687101a1340686b01a1341388701a1340680d01a0309380d01a1343184d17e08c0680d01a0340681901a04c0e0eb01a0306780c14a0340c80d0260303e05d0be0ac2f8670be0d41682d0be1a01681708e0eac081302604c0912502604c0e82304e2942f81302604c0981d0461441388703e17c0984d0be4bc0981218a04c2888702607c2f8122460c40985102607c2f8130d61789081b03607c2f83023e28c338a306a0b4168a30a40ac1091f0b228c175d901a1340684d01a1c40609b01a1ac0684c23a41c0684d01a0340680d01a0308d11901a09c5285f01a0340680d0320340981c1d2034060c301a09c0681901a04c068e80b60ac1582b0560d41a82d05a0bc4a02904211c1d56b01845c0680d01a0343880d09a0340681901a04c0680d0d61ac0687101a064068710261107e80d01a1f43880d0ae0340686b01a1340c8c90c640c0985f0884540c80d0260340d81b05619c6e8351ba0b46e1131ba14c8a81708e0ead6 = true := by decide +kernel
theorem c24 : R 24 2 0x20342684d01a0340680d09a0640681301a0308b80d01a0340c80d0260708280d0e2030a880d0d60344f84d49e0646480d09a04c2f81c29e034060db01a09c0681901a04c060800de17c3385f06a17c1782d05a17c2903904211c2c5ad01a0340613b0e20340681901a04c0680d01a0343880d09a0340681901a04c220f501a0343e80d0ae0340686b01a1340c8c901a40c0985f0185340c80d0260349b06d05e19c6e8351ba0b46e82f1ba1481b82108e0eaaa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0x3325c0c01702c0540a0130240440800f9a931c074c701a03005cd40140240400700d4900280400600800c1586706a0d41682d05e1480082108e0e9d9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129472__k13

open PEqualNP.Outside.V_meta_129472__k13 in
theorem PEqualNP.Outside.V_meta_129472__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  · apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
