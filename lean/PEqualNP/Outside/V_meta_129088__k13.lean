import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129088__k13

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
def target : Nat := 12367917020337111040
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
def rootClique : List Nat := [14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := by
      change Matrix.binateClique roots rootClique 8 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [16, 24, 56, 60, 62, 63]) run (by decide +kernel)
    have two : successiveDrops target 0 [16, 24, 56, 60, 62, 63] = 2 := by decide +kernel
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
def book : Codebook := ⟨[], #[0x23,0x13,0x43,0xb,0x7,0x83,0x33,0x1b,0x63,0x203,0x103,0x3ae1840,0x53,0x2b,0x17,0x4b,0xbaeaa0,0x27,0x93,0x123,0x143,0x3ce1840,0x165d344,0x47,0xa3,0x51,0x283,0x23aeaa0,0x135d650,0x243,0xc3,0x73,0x3b,0x8b,0x107,0x33aeaa0,0x2aa0840,0x75d240,0x133,0x87,0xa1,0x403,0x25b6ca0,0x49,0x2ca0840,0xf,0x113,0x25,0x37,0x223,0x31,0x163,0x39,0x61,0xbaf2c0,0x11b,0x25d7440,0x207,0xdb6ca0,0x29,0x67,0x32c3450,0x71,0x75d344,0x75d650,0x6b,0x16534c0,0x9b,0x117,0xb3,0x1c534c0,0x135c73c,0x33c61a4,0x91,0x213,0x32c20a0,0x14b,0x5b,0x3ae5944,0x153,0xc534c0,0x194535c,0x8a20c0,0x233,0xe3,0x33efae0,0x25d74c0,0x10b,0x1b7dd54,0x45,0x183,0x12b,0xd3cbac,0x1bef3c4,0x15,0x3ae1c50,0x1c5165c,0x35,0x97,0x33d7440,0xd3,0x20b,0x25b4d3c,0x19,0x127,0x3aeaa0,0x57,0x263,0x4534c0,0xbb,0x12c3450,0x33c7440,0x1651240,0x3ce5944,0x1e7dd54,0x2ca2aac,0x36df3c4,0x69,0xa7,0xd3c75c,0x89,0x173,0x147,0xc7,0xc1,0x25aeaa0,0x2f,0x2aa0040,0x365d344,0x27aeaa0,0x33d74c0,0x13aeaa0,0x2c3,0xb3cdb4,0x165c73c,0x293,0x33d7450,0x73cea0,0x2a3,0x10f,0x4f,0xab,0x2ce1840,0x2ca4944,0xbaf3c4,0x303,0x2aacb3c,0xd,0xe1,0x7aeaa0,0x33c3450,0xb3cea0,0x1ee1840,0x3cf5d54,0xb3cd54,0x8f,0x33c74c0,0x1baeaa0,0x2aa4944,0x335d650,0x2ca1840,0x1ae1840,0x16b,0x94535c,0x141,0x33c20a0,0x3acb3c,0x13efae0,0x8a0040,0x13d7450,0x12400a0,0x13b,0x253,0x1b5d650,0x1c51240,0xbad240,0x1d,0x167,0x1c3,0xe7,0xcb,0x3aef3c4,0x20c3450,0x1bef3c0,0x165d3c4,0x1bef2c0,0x13441a4,0x33acb3c,0xb3c75c,0xe3cbac,0x34c20a0,0x21a6ca0,0x1d55344,0x451240,0x34d73c4,0x2aa1840,0x1c51340,0x193,0x1a3,0xc5165c,0x1e7d944,0x25d7450,0x2aa20c0,0x165d340,0x75d340,0x2aaf3c4,0x12c3454,0xe3cba4,0x2aa2cb4,0x1befae0,0x32c34d4,0x9a6ca0,0x12534c0,0x1d57440,0x2ca0040,0x12c20a0,0x32c1840,0x3ae1850,0x2aa0c50,0x13d7440,0x65,0x99,0x2ce0c40,0x1e3,0x345165c,0x2d,0xe3c75c,0x137,0x77,0xdb,0x18b,0xb7,0x1d57450,0x557440,0xf3,0x33aca40,0x121,0xbaeca0,0x1be5944,0x165d944,0xb5d650,0x32a0840,0x20a0840,0x34c1840,0x1cd74c0,0x18434c0,0x55,0x59,0x345d344,0xa5,0x1c532c0,0x3ae0c40,0xe3c944,0x109,0x85]⟩
def extraWords : Array Nat := #[0xff00ff00ff00ff,0xfcfcfcfccccccccc,0xff000000ff0000,0x303030333333333,0xf0f0f0f0c0c0c0c0,0xffffff00ffffff00,0xf0f0f0f000000000,0xc0c0c0c0c0c0c0c0,0xff00ff0000000000,0xffffffff00ff00ff,0xffffffffcccccccc,0xa8a8a8a888888888,0x3333333333333333,0xffffffff,0xffffffffc0c0c0c0,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc00,0xa0a0a0a0a0a0a0a0,0xccffccffccffccff,0xf0f0f0f0f0f0f0f,0x33333333,0xffffffffff00ff00,0xaaaaaaaa88888888,0x8888888888888888,0xff00ff00c000c000,0xff00ff00,0xff00ff00cc00cc00,0xf3f3f3f3f3f3f3f3,0xff00ff,0x303030303030303,0xababababbbbbbbbb,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0ffffffff,0xff000000ff000000,0xff00ffffffffff,0xffccffccffccffcc,0x5555555555555555,0xffff0000ffff,0xfc00fc00cc00cc00,0xf0f0f0fffffffff,0xabababababababab,0xaaaaaaaabbbbbbbb,0xfcfffcffccffccff,0xf0f0f0f3f3f3f3f,0xfafafafafafafafa,0xa0a0a0a080808080,0xff00ffffff00ffff,0xccccccccccffccff,0xffffff00ffffff,0xfff0fff0ff00ff00,0xffffffff00ff0000,0x3300330033003300,0xf0f0f0f080808080,0xf000f00ff00ff,0xffffffffaaaaaaaa,0xffff000000000000,0xffc0ffc0ffc0ffc0,0x33003300330033,0xffff000000ff0000,0xfafafafa00000000,0xfcfcfcfc00000000,0xffffff0000000000,0xf0f0f0f0f000f000,0xc0f0c0f0c0f0c0f0,0xf0f0f0f0f3f3f3f3,0x300030033003300,0xfffffffff0f0f0f0,0xcccccc00cccccc00,0xf0fff0ff00ff00ff,0xf0ff000000ff0000,0xf000f000f000f000,0xfff0fff000000000,0xff00ff00f000f000,0xfff0fff0ffc0ffc0,0x3030303030303030,0xff00ff00000000,0xf0fff0fff0fff0ff,0xaaaaaaaaffffffff,0x8080808080808080,0x3f3f3f3f,0xfcfcfcfcecececec,0xff00ff33ff33ff,0xccffcc00ccffcc00,0x303030313131313,0xcfcfcfcfcfcfcfcf,0x3f3f3f3f3f3f3f3f,0xccccccccffffffff,0xffffffffcc00cc00,0xffffcccccccccccc,0xccff0000ccff0000,0xccccccccffccffcc,0x3f003f003f003f,0xf0fff0ffc0ffc0ff,0xfff0fff0c0c0c0c0,0xf000f003f003f,0xf0f0f0f00000000,0xffffffff88888888,0xc0ffc0ffc0ffc0ff,0xccffccccccffcccc,0xffc0ffc0c0c0c0c0,0xfcf0fcf0cc00cc00,0xfcfcfcfcfcccfccc,0x303030303330333,0xc0c0c0c0c0c0c0c,0xff00ff00ffffffff,0xaa00aa00aa00aa00,0xfff0fff0fff0fff0,0xfffff0f0fffff0f0,0xfcf0fcf0fcf0fcf0,0xfffff000fffff000,0xaaaaaa00aaaaaa00,0xfafafafaaaaaaaaa,0xfff0fff0f0f0f0f0,0xffffff00ffff0000,0xaaaaaaaabfbfbfbf,0xa3a3a3a3b3b3b3b3,0x3333333333003300,0x5757575777777777,0xeeeeeeeeeeeeeeee,0xcccccccc00000000,0xffff0000,0xa8a8a8a8a8a8a8a8,0xf0f0f000f0f0f000,0x55555555,0x88ff88ff88ff88ff,0xf8f8f8f888888888,0xfefefefecccccccc,0xc0f0c0c0c0f0c0c0,0xff00ff3fff3fff,0xf0ff0000c0ff0000,0xa8aaa8aa88aa88aa,0xf0f0f0f0c0f0c0f0,0xfcfffc00ccffcc00,0xff000000ff,0xfefefefefefefefe,0xff00ff00aa00aa00,0xfcfcfcfcf0f0f0f0,0xf0f0f0f,0xffccffcccccccccc,0xffffffffffff,0xffffff00ff00ff00,0xccffccffcccccccc,0xaa00aa00ff00ff00,0xf0f0f0f0fff0fff0,0xfafafafac8c8c8c8,0x33ff33ff,0xf0f0f0f0c000c000,0xf0f0f0f0f5f5f5f5,0xc0c0c0c080808080,0xfafafafaeaeaeaea,0xffffff00ffffcc00,0xf0f0f0f0f0fff0ff,0xff0000ffff0000,0xf0f0c0c0c0c0c0c0,0xffffff0000ff0000,0x3ff03ff33ff33ff,0xfcfcfcfc00cc00cc,0x303030300330033,0x3030303ff33ff33,0x33ff33ff33ff33ff,0xcccccccc,0x8800880088008800,0xffffcc00ffffcc00,0xf000f000f000f,0xcccccccccc00cc00,0xff000000000000,0xcccccccc00cc00cc,0xcc00cc00ff00ff00,0xf000f000ff00ff00,0xc0c0c0c0ffffffff,0xffffff00,0x77777777,0x3030303ffffffff,0xffffffff00330033,0x30f030f030f030f,0xf000fffffffff,0xffffffffcccccc00,0xffffff00cccccc00,0xffffffffff,0xffffffcccccccccc,0xccccccccdddddddd,0xff00ff00ff33ff33,0xaaaaaaaaafafafaf,0xfffcfffcffccffcc,0xf000f0f0f0f0f,0xff00ff00ff,0xc0ff0000c0ff0000,0xc0f0c0f0c0c0c0c0,0x8888888888ff88ff,0xc0f3c0f3c0f3c0f3,0x3f003f3f3f3f3f,0x30f030f33ff33ff,0x333333ff,0xf0f0f0f0c0c0c000,0xff333333ff,0x3333333333,0xf0f0f0c0c0c0c0c0,0xcccfcccfccffccff,0xfcfffcfcccffcccc,0xa8aaa8a888aa8888,0xf0f0f0f0c0f0c0c0,0x5454545454545454,0xee00ee00ee00ee00,0xfc00fc00fc00fc00,0xffffffffffccffcc,0xffffffffff000000,0xffff0000ff000000,0xffffffffccffccff,0xccffccff00000000,0xf0fff0f0f0fff0f0,0xf0f0f0f000f000f0,0xccffccff00ff00ff,0xfafafafaffffffff,0xfcfcfcfcffffffff,0xffff0000ffffff00,0xffccffcc,0xcc00cc00ffffffff,0x101010101010101,0x303030300000000,0x3ff03ff03ff03ff,0xfcfcfcfcfc00fc00,0x330033,0xfff0fff0ccc0ccc0,0xfffcfffccccccccc,0xfffff0f0ccccc0c0,0xffffff,0xff00ff55ff55ff,0x33003300,0xf000f000c000c000,0xfffff0f0ffffc0c0,0x30303030f0f0f0f,0xff00ff0fff0fff,0xff0000,0xffff00ffffff,0xcc00cccccccccc,0xf0fff0ffffffffff,0x33003333333333,0x333333333333,0xccffcccccccccccc,0xfcfcfcfcccfcccfc,0xf0f0f0f0ff00ff00,0x101010133333333,0xa3a3a3a3a3a3a3a3,0xab00ab00ab00ab00,0xababababaaaaaaaa,0x303030303ff03ff,0xc0c0c0c0d5d5d5d5,0xc0c0c0c0c0ffc0ff,0xabafabafabafabaf,0xcc00cc00dd55dd55,0xcc00cc00ccffccff,0xf000f333f333f,0x3000333333333,0xf0f33333f3f,0xf0f0f000c0c0c000,0x33333300,0xff0000ffffff00,0xfffff000ffffc000,0xababababafafafaf,0x202020222222222,0x30303030,0xff03ff03ff33ff33,0xffffffff33333333,0x3000300330033,0xf3f3f3f333333333,0xc0c0c0c0c0f0c0f0,0xccccccccccffcccc,0xccccccffccffccff,0xc0f0c0c0c0c0c0c0,0xf0f3f0f3c0f3c0f3,0xff00ff0033003300,0xf3f0f3f033003300,0xff00ffccffccff,0xc0f0c0fccffccff]
def p9u3d0 := pageBank extraWords 12 1 8 #[0xff]
def p9u3d1 := pageBank extraWords 11 18 14 #[0x1ffcbff1afd1ff23fd0ff3bf8e7e9af81fe07794fe53b8dfe37da5fa,0x27fd6ff]
def p9u3d2 := pageBank extraWords 10 114 24 #[0xe0df60c0db61a34f61a4bf6380df61a0ef51a01f51a14f51225fa2c25fa0e25fa1625fa0c25ba2225fa1025fa2025fa,0x2c0dfe0e0dfe160df60c0dbe220df60034fe100df6200df6004bfe001cfe1a0efd1a01fd1a14fd1a14ed120df62c0df6,0x60fe1014ee2014ee0068fe0055fe280efd2801fd1214ee2c14ee1614ee2860ee0c14ae2214ee2868eeaa14ee120dfe,0x1001fe2001fe0013fe020efd0e01de1601de024cde1401de02039e1001de2001de2601de0001fd2c14fe0e14ee1614fe,0x2c26be0e26be1626be2226be002fbe1026be2026be1201de2c01de0e01fe1601fe004cfe000afe0c019e0003be2201de,0x160e7e0c0ebe220efe001afe0069fe100efe0021fe0c0e3e220e7e1c1a7ed20e7e100e7e200e7e420e7e000efd1226be,0x2ff0002f70028fe0005ff0005ef16097f0015fe1606bf0086be00a0fe0e08ef0056fe001efe120e7e2c0e7e0e0e7e,0x23fe001dfe]
def p9u3d3 := pageBank extraWords 9 183 31 #[0x68d003aad25807d780d00fad81a14f50034c1ead1a053d780d0a72801a1ef500084bf4001097c800512fd000a25ea58244af4b03096e8e0812f50000cafa,0x343bea0068a3d4e0d1a7b00260df501541bea60683ad5a34077a801a1af5692c1dea010837d400d0afaa41a01d5383403ea005037d4c0d00ca801a03b5,0x7003fb606853f4e0d0a76ac1a14f500d029fa8068539600d0a72803814ed00003dfa906853b6c0d0a76ac1a14e53034295ad0a1a39400d11fa801a75f6,0x88341dea01a03bf400d0d7ea01a0ef5012c1dfa000057f520d00ee9c1a01fd583403ea005037f4c0d00ce801a03bd00d003ba806807d600d00fa809601fd,0x5818295c00688ff40003aff001a1dfd00081bec0068a3f400506fb000a0de658241aecb03036d80071a7f000013fd38201bcc706839f560d073a981a0ebd,0x1429dc00a057f400010fe80c00e7d005035fa80a03bb4055077eac2801fd018003fa005053f401401de80d001fd015403fa009853f56090a37002815ed,0x5804073c7040073900101cf4002039e007803ba7098077800900ee800e01fd002c03fa00002bf400001de801001fd004003fa00a077f40020a77000414e6,0x40077c00f007f400709ff00060ebd40041dfa010807f4013077e80001dfd000047fa0010077800200eb000a01de0014039c0348077540700af1c02039e,0xbc217c001007f800200fb005001fd001403fc002807b960900af000215fd00280efc00006bf560600cf000e03be002c077c704007b800801df00ac01fd,0x1c34fc704039b8056077e803c0e7d00181d7a00883bf4008077e800426be00084d6c00289af800513572c12263e00bc0f7c0058bef8e081357005e08be,0x1459dc0000b3b800b11bf0012157e00180b5e003056f800b435f001028ee001caddc0000a7e8002073f00040e7600141cfc002839b9606071f01400efd,0xc3f8000027f00040cf3000809ec000013d8000167f000405e7]
def p9u3d4 := pageBank extraWords 8 141 39 #[0x9ea00d1a0a3d400e1306fa80181a15b500501c1aea0070680ed5c1a3400ea80349603b500e034076a00d3a853d40002906f880004a04f900109409e2002028978800c0512d500000029f9,0x3834077a00b0680ed400e3400eeb8201a01e5004034076a0100680ed40004b01de80003803bd0001d429fa00d0a077f00040d0a7280141a14e5b0483428cb60606852940003006fa80001a04f5,0x1c27fa008068a3940040d073a80141a0e750028341ccb60606838d400e0d0d3eb8201a0e650000182b7a00206807d401a2800fe00141a01f500283403cb60906805540140706bed8181a0195,0x103029c40020a0139400a1400f6802c2803bd000180077a0003400ef40005501de802428156d0030502b5a000000c3f400000027e80001a2cf500283459ca00b0688dd400c0506d300006828fd,0x2804071ce080080e3803c0101ce80000401fd00000803ea00002807f40000500f6802c12015d0000280efa0000380ef40000b01de801c1001ed000020077a0000800ef4000300a7e80002804ed,0x158077a0000f00ef40002900fc80002628fd00400c1d7a0001080ef40000400ee80081801d200101003aa00002007540040500e3002804015e00500802ac0020080e780040101cb001402039e,0x28b003da00016007b4012010aae800014027e00002804ec000050a1f400c0500c700000403be000008076c0001400ef40000501df00000a03ae00000c2b7a00814007b400e0801d7001cac01ed,0x834ec0000209af40040c135900080826b50010144d4c0001780af80002f015b00005e05be0000bc0b5c02f03822b80000400fe80081801f200101003ea00002007d40002c00fe80080a01e6,0x476f200003009e400001013d40000502730000042ce6000018595c00002a1ab800004073e8008180e720010101cea002028399800c0507170000041a7e]
def p9u3d5 := pageBank extraWords 7 71 39 #[0x6028341c4a00206869d40000400fe28345801e40050081aea00a068a1f180a0d00c280081a03b50068a007780050680ed400a0d01d2c0345001e4704034074a013068a3d00600d0a7a00144a04e1,0x202004072a0040080e5480a0101c300081801f100101003e800202807940000a013e8000140275000008077a0000100ed40000501de80000a03ad003820075a00c0a0138400a1401d680000a04e5,0x10076a0001600ef40040501d300145803ad0000b0075a0081400eb400e5601d680005203b900601003a200502007140140400aed008180152a0101002aa00a02005540080101ce9030020392,0x28104d4a00017812f405e02065900bc0404b50178080b4c0023b007c40180400f880140801e50010b003ca00005011f4014020639002804047500002808ea0000200ef40040c01d900080803b5,0x6013c40180407388014080e6500001034fa00206069c8004040d3a80300826b1]
def p9u3d6 := pageBank extraWords 6 23 39 #[0x2810074a0021600e968180400a8e010020391502004070a00c02007c0014020638802804047400103007620020200ed00040501d280140801e400002808f80000200ef141a2c01d240345003a4,0xc02069c405e0c025880bc0a04a5005008ece200a06011c40047601d880300803b1]
def p9u3d7 := pageBank extraWords 5 3 30 #[0x28180470c0200ec140803a4]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 25 15 #[0xdfc1afb67f47fed7fc47f927f6afe11fc43f897f2dfe31fddff877e81fd,0x38fe13fc5bf83ff43fef1fc2ff9bff22fe]
def p10u2d2 := pageBank extraWords 10 191 25 #[0x600de8000ff404077a0003bd4700fe88807f42003fa2001fd1200fe96807f53403fa004dfd1800febb807f44c03fa0013fd,0x18077e87287f400affa004efd3800fe84807f42403ba2c01fd0700fea1807f5e003fa1601fd3700fe80933f42803fa000afd,0x6c077e801e7f51c1dfad60efd11077e9203bf5a81dfa1c1afd000d7eb483bf4201dfa200efd12077e9683bf4841dfa0021fd,0x70c7f00187f818317c00a2fe120c7d0013ff818ef7c00cbfe0043ff0483bf4581dfa0e0efd0b077e9103bf4181dfa0c0ebd,0x24087f081ebe84011ec2008ee100f7e8007bf45825fc0e12ee0b097f0804bb8585bfc003cfe0b16ff16823b82431fc2c18fe,0xf047f0003ff83c10fc000f7e37047f11023f818117c4808fe39047f0b043f8007bfc1610fe0b087b11043f818217c00ccfe,0x3708ff03046fa8c237c006dfe0066ff1201ff90c49fc1624fe001d7e859abf8e011fc1208fe16047f03823f81c11dc1608fe,0x6225b031bee82cd9fc1647fe00375f00123f80090fc166bfe00527e9c047f82423fc2c11fe0708ff05847f96023fc0058fe,0x2203ff0588bf80063fa0c38be0b037f030faf8187c7c0c09be16035f0301ef90c0d7c0c78be0b035f1b81af818f75c0c44be,0x2ff00017b82c2ff40017fa0b04ff05825f82c0ffc860b7e0b0afe80057f40111fc0020fe0010771b825f800f9fa00cefe,0x903bf0b01ff8c80ffc0032fe0203ff0101fd80005fc0002f600387f00127f80115fa0089fe0b0dff0006ff82c0bfc1605ee,0x237f800b3fc008cfd3804bf39026f800e3fd1609fe0911fe8008ff4019ffc2c3ffe001fff0b297f8583bfa001dfd]
def p10u2d3 := pageBank extraWords 9 546 34 #[0xb04ff4000e13fd002184ff40026d1fd0000343f4001613fd001b84ff4000c13bd000996af400005abd002384ff4002640fd0009823f4002013fd000984bf4005a13fd,0x5063f4003003bd120c007e4009e01fd00001f7f400ee03bd0043807f4242601dd0709807f400264cfd000504ff4002603bd0020007f4009a13fd001c04ff4001213fd,0x103d007e41c2401ed0b09007f4001412fd000900ef4402401ed001e007f42c5a01fd00050b7f4005a03bd002680ef400164dfd0003136f4243001dd070c007f400c201fd,0xa04007f4001408fd0604006f4001003fd080080ef4001003bd0031023f4000062fd001e807f42c2001fd0b08007d4001410fd0608006f4002003fd100080ef4002003bd,0x880ef400da01fd000004ff4e01001fd0904007f4241001dd1604007f41c1001fd0704007b42c1001fd0f04007f4001e01fd0f04005f4001e017d3704007f420024cfd,0xb00ef4000e03bd002180ef400f003bd000580ef4006e03bd0001a9af4006603bd006900ef400c603bd002380ef4242201dd0708807f400b001fd0005047f41822019d,0x60480674180e01bd0b03006f4001406bd000000ef4007003bd000380ff4001603fd00000cff4000063fd090080e741c0203bd0b0080ef4009803bd000500ef4001203bd,0x90093174011c01fd000480774280e017d0b05005f400143bbd00000eef40014d3fd000529ff40014387d000502774002c0a7d000501ff40014077d0005829f4006e0a7d,0xd807742c0a01fd0b02807b4000a01fd0002807b42c2e01f9000b807e42c1201dd0b04805f42c12015d0b03807f50c16017d004400774004001fd0010007b4dc12015d,0x380480575c812019d8b0480774007e01fd0903805f4240e015d0203807f4080e01f50001007f4000401f50038007f4008a07fd002480774011201fd0000353f42c3601dd,0x2395ff40000a8fd002b847f4004857fd000035bf400ae08fd000313af400224efd000023ff400104efd0000357f4009c12f90027063e400b201fd0038807f400000afd,0xb087f4001621fd0011087f4000c21bd0010aa7f40000a9fd0012087f4004208ed001084bb418300ebd005103bf400301afd120c03be4009e0efd0607286f4000c57bd,0xf04039f4001e0e7d220403bf418100ebd00041e7f490100efd390403bf400101afd0055023f4007a0e7d000806bf400241afd001e039f4005a1afd001086bf484100eed,0x60883af68c220ebd00089e7f401b211fd0000363f400b60efd000486b74000e1afd000306af401ae1abd000886bf401201afd0000243f400b61afd000016ff41c100eed,0x87f400360efd000283bf4000a0eed000b83be42c120e7d061f038f42c0c0ebd063d83ab418880ebd062203ad418de0eb900032aef4000c79bd003703af400900e7d,0xc08ff400301dfd0001063d800007efe00000d7f8000035ee0030825f80000acfd003081af8582418fa0709063a8000e4fee000036bf400001afd000103bf400040ef5,0xa7f400521ef900000a7e400241dfd000104bb8000412e6000284bb8002415fd000907bb4005a1dfd00001fff8000091fe0016817b800163c7e0016857f4007808ee,0x7841d8582008ee001e823b8902008e6003d07be4002029f9000b07bf400161efd000587bd40000dbfd001107bf4000c1ebd001207bf400101ef5000e07bb400aa1ef5,0x8077f40000adfd000000bf8002005ee00058f5f8002015fd0b0d843d8001602f6000000bd82c2005e60b0805fc82c2015f50008057d4002031fd0000373f400203afd,0x10023b800107cfd2203823b8001031fd0604822f8580c08be0603822b8001e06be0007818f8900e08ee00040ebf4e40e08ee00078e7f8001e397e0004173f40000ddfe,0x2823b83c0e086e0004143f4000019fe0000017f8000005ee0007825f8001e077e0000143f43c32087e0f02821b83c10507d0007865f8001e057e0007815b8001e507d,0x46823f800108cfd0000193f8001023fd001f823b800101dfd0019023f8000408f60903821b8c80e08ee020382398000408ee000281fb800e008ee0004057f4003208fe,0x2c01af8000c6dbe00002bff40000defd001200bd8004849de001222bf4004805fe0012017b8004815fd00038ebf400863afd00058ebf40000aefd00029abb800d415fd,0x8a33f4002223fd0008877f4240e117e0001047d8000065fe0002847b8002215fd0008a4bf4000093fe002c025f8000092fd0010047b800227cfd160304678180e11be,0xb031bee80000e1fe0036017b800d815fd000291fb8008e15fd00059baf80000b0fd0070121f80090b07d000037ff800d605ee0005921f800d615fd0005a93f4011a11de,0x32caf82c0c05ae0003016f8000c05ae0b0305ee8000c17ba0b030f8f82c0c093e0b03056f4000c15bd0003082b8000c7cbd0b031eeb82c0c44b6005881afac40c44b6,0x3166f80000b2fe0003017b8000c15fd005a01af8000cb3bdb4030f8f8187cb33d00031c6f8000c23bd0003076f41812073e00030ca78000c02be000300ad8000c8abd,0xabe40000e3fd0000147f8004095ee0028883b8000094fd0000253b40000b5fd000038bf4004402fe001100bd8004405fe0011017b8004415fd00038c7f4001631fd,0x2857f4000a15ed000b857e42c12157d0005907f4001641ed00058abe4001215fd0003857f40000e4fd005b057f4008215fd0000107f4008215ed0000107b4005415f9,0x4b017b8000a17fa000285fa8001205ee000485fe8001623fd0b04815b80012057e0004815b82c12177a0b39024f82c12237d000d81ff8000e17fa0005925f8003615fd,0x39ff40016097e0005a5ef8001652fd000014bf4003605fe000d817b82c0405e60025017f8000405f60073017b8000ae5ee0025017b8000405ee000101798000a2eee,0x3813d40012027e000b00bf800040cfa0001013f4000004fd0004809d8002c02f6000109fd8017002f60001033d800040cf20001013d4000004f500003a3f40000b7f9,0xb0c3f40000e9fd00348777401301dfd0018077f4000030fd0003877f4000e36fd00000dbf4006402fe0003833e8000e04fd001900bd8080a07e60203833c8080e04f5,0x3bbf400b2097e00002e7f40012edfd003908ef4001299bd004588ff4004699bd00003b3f40046ebfd00003abf4002c66fe000019bf8007e1dfd0052877f4002c98fd,0x2ebf400009afe]
def p10u2d4 := pageBank extraWords 8 578 39 #[0x12427ba0000284ff40000509f680004013fd00008027da0060484e7400c0709de80000053bd00384cb57a0000396af400e1320768000b440bd00384c11da0002d022f4000102d5e801c2612ed,0x393c03da0002780ef4000073efe8000247df900021c077b20709805740041300fa80280e137d00384c077a00720007b40004001de80007e13fd00481c26fa0001581ff40040709fa80000413f5,0x2878fa0001e00ef40162d01de80009a05ed0001342ff20020c007d40007e00fe80006a01fd0000d403da0610480574014070c3e801c3003bd000184077ae120c007a4014120c7c80483003b9,0x40077a0001e80ef40161001de802c2003b50081e8077200209007b40041200f280142401ed00501c24da0070900eb40161201de80402403ad0001fc03fa00048807f405a0500f6802c78017d,0x19820077a00731023b4000bb045e80000e62fd00000803fa01002807b40163d00bed86c2001d500580803ea00001007d6c200500f2d8402e01f10000ec217a000050f5f40160a083e802c141075,0x382007db2080080e75c100101d680209803bd005020077a0090400ef402c0801de801c1003bd003820075a00b0400ef401e0801de80001e03bd007820067a0000780cf406e0801de802006a6bd,0x782402ba00f03805f7c320800aef81410016d00786402ba00f02805f401e0500b680801001eda0382002da0001d822f4014070436b02410019d603820035a00a03022f40000801de80e01003bd,0x1b4077a0000384ff40006400fe80fc1001ed00102003eb20704005b640e0800a6901c1001e500281c03da04503823b40320800ee80141001edf0382002da0000c807740000500fe80000a01ed,0x1981c067a00b1980cf400e6301de80010003bd90384402ba00208807d40006500fe80012601fd02c02402ba00a03845f580e1100ce80280c119d004844073a0070880ef40005801de8018da019d,0x224077a00b0d80e740001b01ce802c0a03bd005814075a0000280ef40000501d6802c2e03b900005c077200b0480cf40160701de810c16033d000220073a0001000ef40002001d68001de03bd,0x2804077a0050080eb6c1201018e80011c03bd00501c067a00b0500cf40007101de8000009bbd0000fc077a0090380cf40040701de80080e03b5000008077a0000100ed40007001de800092039d,0x3014037a00602806b6c0c09008e80280c073d0058280c7a0000380ef40000b01de8000b203bd00000807fa0000100fd40000501fe80000a03ed00001cc7fb2070080c740040101de80080203b5,0x2805ea00a1d81cf40140753be802804077d0050080eea00005009f40000a013a800014707d0000280afa00005015b40000a103e800014206d0031c4033ac09038047400c0200de80180401b5,0x14403fa0204a807b40a22000f680251c015d0002f003fa00a01005f40140200ba80280a017d00501402da00b04805740000a03be800014f0fd000028b2fa000050fdf40003b03de80001402fd,0x4b01403da0002e817b400a1700fc80142e01e9004814039a0090b807640120500be80240a016db04814029a00902805740120500a6d8242e0159b39024023a01b038077400e1700fc802c92015d,0x103003e202b01007d40002b017a80080801f40001180f7a00001117f40000222fa806c0a01dd00d814039b60202807940040500fa8000ba05fd000000bbfa00202807b40040500f280145c01ed,0x19803fa00706007e400e0400fe10140e01e520383003e202b0101fd480e0400fa002404017d00480802ba00206007e40040400fe00000801fc00480802ea00901005540042700fa80081801f5,0xf034fa0001096ff40000078fe80003621fd0000840bda0001085fe40000f10b68048301af9000019513a0242b823d40000647ce80011e12f900313831720002713fe40009a00fe816412015d,0x10141dca00902839b400c05075680182e0eb90000f9567a0000106bf4000020d7a8018221a9d000240b7fa0000396ff401e06071e803c720e7d003020357a0002d823d40000f553e80007a1a7d,0x103025c4000010bb9800412027280002404e5000001e7da000003cbf40003c0abe800000bdfd00006009ea000010d798000061ad700000cacbd0090603bf200209063880000014fc8008180ef1,0x802075ca0000287bb40161b0f7a802c0a1ee500585c3de2000003d7e40000f0f3a80003829e900005853f2000058a7e40002214fc80000c29b900009053f200014bd3e400030097e80002404ed,0x6c05ec00005813d400002067900000404f500000009ea0000101798000020bf9006c2015f50000082bea0100285794020170af8802c202af105b0402bea01015057c401e19083b000010aded,0x7818a07a007040ebb4000005f7e803c72076e0000e4a1fa00f1c8657801e3902b7003c72507d003820b9da00007973f40000f2e3e800000f6fd00000009fa0001e855f400010157c802c2052f5,0x640afc00007929f80000f013b000032056e0079280adc00f01015980000f39bc800000f7fd00382063da00003192f800c0811de8018101dbd60481c105c00003016b800006285e803c0c052e,0x1900edc007040dbb4064020473001c1004e500002009da000040abe40000840fe80640e086e000020e7f200000207f40000f11be800032077e00782102fa01902821b801e0839bc80001e817d,0x19257a000032bef4000007cfc80000030fd00009009ea000010ebd4000491d6e80000a3afd00001475da0005701df4000085d7e800000bffd0000c011fa000003e3f4000081b7e80001004f5,0x1fdfa00037016b80006e0ade800090fd7d000001f9fa00024015b8000480abe800000fbfd00480822ec00008813d400000607e8000222af9000001f5fa006088767400c0208db00000c65be,0x31042b5a00003106b400c2a0adc80000c2ab9000019295a000032d6f4000067fd70018f615ad003014894c00622056d400006615700000cc1bd003308894c00622306d400c0537d50018de15b9,0x3008096a00003012d4000065bdc80000cc3bd0031280b1c006010169800c050bd500187c052e0030240a7c00604814b800c050ad680182e15b9005818835a00b030aae400c3e0a9e80000d00bd,0x863ea000028c7f40000518f6800000c3fd0000198b5c00003312f400c3e629700187cc43d000019737a00000406f400006185e801812023e000018097a00604808d800c0213db0018040cb2,0x10142bca00902855b40004102f6802c12416d00006c55f2000028abe4000051574802c122a79000000a9fa00010153b400022027e8088040cf201100809ea00011013d40440202f300000431fd,0x1409ea00081016b8000052ff680000a04ed0250080bcc002028338800405027280000a04e50010142fc40000288fb40001711fc8000bc056e0048080acc00b04a64f400007297e80012e15bd,0x2408ea0000b013d400107027a80000842f500041809ea00002417d40001c027280000904f500007c09e20000040fe400005297e80012e05ae000014a5da01b010179801605027280000a5ffd,0x939ea00001423d40120206390058040cf20010305dc400901011d402c02027a80004e04f50002e009ea0000110bd40040c027880001804f500003009e20020e013940041f02788000041ff1,0x101c85ea005038139400e0c027880006404f500381085ea00084813d4000020efe80001804f90000083ff200004811f400016027e80003804ed00007c09f20000007fe4000020efa8024042776,0xcffa00033077f40003f187e8000010bfd00026061fa0001842bf400007187e80000ec6fd0000018dfa000010dbf400032027e80000e42fd0000086dea032010179806402067900c80404f5,0x867e80002c67fd]
def p10u2d5 := pageBank extraWords 7 348 48 #[0x38483003a900001c9e03ad00001c247de900480826015500004c0801f40000280413750000082603b50000088001e500001c8003ad00001c2604f40000240413750000002604f40030240e131d0000180413b500000012539d0000000e53bd,0x82403a50000142403ad000000147f7d000000fe03bd0000012203bd0000b40a03ad00002c78033d0000600801f40000086a01e5000028041875000000147e7d0000083003b5000000fc03bd0000006a03bd0000006a03ad0010483001e1,0x1402750000000403bd0000400a03ad00002c7a033d00586c20039500002c0403b50000000403b50058400a03a50058402e03b10000480801ec0010302401e10000085c01e50010480801e400002804126d0000280412650000082403ad,0x781410032d00003c32031d00003c0a033d00003c0a032d0000801003ad01981c10032d00001d7608ad0000000462f50000000801fc00006c0401d500002c0801f40000081801f10000080801f40000080a01e50000082e01f100000014027d,0x501c10032d000000c803bd0000013608bd0000fc1003ad0000081003b500481c10032d00101c1003a50000140e03ad00006410039d0000141003ad00781c10032d00000032039d0000000a03bd0000000a03ad00003c0e033d00786410031d,0x12603bd0000200801f40038200801e40001180e08ad00c81c10014d0000640e015d00c81410014d0000640a015d00003c0401750000640a014d0078080a0165000018c8019d60481c10010d0050180e082d00001c1003ad90382002030d,0xcc0403350000cc0a033d0000cc0a032d000008c603b500001d0003ad0048082201550000440801f400002804117500000014657d003008220195000018ca019d0050180e111d00000136119d00481c22031d0000082203b5000000ca03bd,0x80a03ad0000080a03a50000145c03ad0002580a03ad0000142e03b90000142e03a90000240a033d0000240a032d00006c0e039d00001c2e03b900002c92031d000000a203bd0000812a03ad0001444003ad0000021a03bd0000cc04033d,0x101c1803b100101c0803b400002404033d0000081803b90000080803bc0000000803bc0000240403350000084e03b50000081803b50000081803b100031c0403b50000080803b400006c0a039d00006c0a038d0058080a03a50000080a03b5,0x48080203150010300203b10000ac0403b50010100203b40010140203a500481402031d00481402030d0000017803bd00002804033d0000280403350000280a033d0000280a032d000000cc03bd00001c1803b900001c0803bc0010140e03a5,0x185602b50030080801b40030080a01a50030240a011d0030240a010d0000280c023d0000280c02350000280c053d0000280c052d0000013403bd0000000803fc0000081803f10000080803f40000080a03e500480802031d0000100203bc,0x14047c000028760235000028049d75000028042775000028040c75000028040c7100002804047400002804056d00002804056500000014517d000028a2206d00302404011d0000180801bc0030240401150030084e01950030081801b1,0x50081801710000285602750050080801740050080a016500000014667d0000001404fc000028040cf10000280404f40000280e0c790000280e047c0050080e0c710050080e047400002876023d000000149d7d000028040c7900002804047c,0x140801f40000010405bd000000045df50000140801ec0010141801e10010140801e40000140801e40000010405ad000008ba05e50010142e01e10001780a016d0048080a01650048080a0145000000a801fc000080a801ec00002808017c,0x9c0801f40010300801f00000300801f40000300801f00000ac0801f40000005604f40010700801e400107c0801f00000000446bd0000008a04fc0000000446b50000088a05e50000088a0cf10000088a04f400d8080a01c50058140801e4,0x281c0801e40038300801f00000ac0e04f40000300801f800002408017c0000700801ec00007c0801f80048084e01550048081801710048081801510010305c01e10048ac0401550000090801e50000090601f1000024560275004808080174,0x452f50000003604f50000001804f10000000a04e50000002e04f100003c321e750000000a29e90000302404e10000005c04e50000000474e5000000e804e50000006a04e500000024bdf90000483004e1000008181af1000000ce01fc,0xc81004e5000000101fe90000001e5f7d0000003202760000001e047500003c0a5f6d00006404056600003c94026600003c0a04650000000cbfbd00003c0c73390000000ebeed00003c72737900003c0e5c6d00003c325c5d00003c0a5c6d,0x3024040c320030240404350000184e04b50000180442b50000181804b10000181204350000180842b50000180a04a5000018bc052e0030240405260000180a2aa90000242204750000182204b50000000cc0bd0000021c05ed0000081036e5,0x80a1fe10001280a04e50000143e04e10000142e04e1000000bc02660000240a04650000080a2ae10000240a2a690000881804f10000880a04e50000000831fc0000081831f10000080831f40000080a31e500001812043d000018049cb5,0x8081df40000244e04750000240442750000241804710000581804f10000305c04e10000701804e1000008381fe10000021e04f50000240842750000703e04e10000080a52e500006c0a04e50000000a1fe90000080a5fe50000141804e1,0xce1dfc0000000836fc0000080a36e50000081836f10000080836f40000c80a04e50000c81804f10000022004f5000000081dfc000000381fe9000024049c75000008181df1]
def p10u2d6 := pageBank extraWords 6 196 48 #[0x10480803a40000d40801e40000283004740000600803b40000086a03a50090600801e00010483003a100002826047400004c0803b40001000801e40000088003a50000242604740030240413150000182604b40000240e531d0000000453b5,0x803bc00006c04039500002c0803b40000081803b10000080803b40000080a03a50000082e03b10060480801e00000b80801e4000008e801e400002824046c0050081812610050082404640000480803ac0010302403a10000085c03a5,0x38200803a400c81c10030d0000640e031d00c81410030d0000640a031d00003c0403350000640a030d0078080a0325000000c404f400006c0801d40000300801f00000140801e400005c0801f000000014047c000028040c71000028040474,0x198081803310198080803340198080a032500018c0803b40000090003a50048440801540000282204740030440801940050180411150048082203150000440803b400006404015500003c08017400c8080a01450078140801640000200803b4,0x31c0803b40010700803a400107c0803b000d8080a03850058140803a40000140803b40000140803ac0010141803a10010140803a40000140803a40010142e03a10001780a032d0048080a0325000000a803bc000080a803ac0000cc08033c,0x38300803b00000300803b800002408033c0000700803ac00007c0803b80048084e03150000010a02b50048081803310010305c03a10000099203a50000099003b100480808033400009c0803b40010300803b00000300803b40000300803b0,0x50180405250000300803f00000140803e49010300203110000090803a50000090603b10060100203b00000ac0803b40028100203a490101402030500002808033c0050081803310050080803340050080a0325000000ce03bc00281c0803a4,0x14547c00002840546c00302408011c60480818011100302456021560480808011400309c0801940030300801b00000185604b40030140801a40031780a010d6048080a01050000280c043c005018042715005018040c31005018040434,0x28049f740050ec040c310000293a0c71005008182e610050ec040434000028049e740000284e04740050081804700000281804740000281804700050083804640050083e04700000280a046c0050080a0c610050080a04640000280a0464,0x90405a50001740a04e400285c0801e000481408016400503008017000002856047400501408016400000014677c0000281804f000501c180470000000149f7c00002818047800002876043c000000149e7c00002838046c0000283e0478,0x60b80801e00002100801e400020c0801f000002456047400e0300801e00010703e01e00000008c04bc0000088c05a50000088c0cb10000088c04b40001140a04e40001141804f000d8140801c4000000ba04f40028300801e000287c0801e0,0x911f4000014085fe4000000bc04650000300831f00000140831e40030240442150030241804310030240842150030240a042500000032047500003c045f650000640a046500003c9404650000703e01e800489c080154004830080170,0x140836e40000300836f00000022404f4000030081df0]
def p10u2d7 := pageBank extraWords 5 64 47 #[0x503008e00001b0200e50000180401d80000140803a40000b81007600140c090118000014023a320060480803a0000170100748000023a00e900006a0401d20090600803a000020010074800c0909810500001202298a800000a604b4,0x1b02810070800a0c0200e800143e0401d000285c0803a00090281006480660c0200cc00cc0a0401920002000803a400a030440828012110200c50000320400aa00c8140801440000c808062a0000f0200cd006404050182807814080324,0xa030300860014060281090001080401d200020c0803b000a060100660014050200c90000381f01d40000250a02150091381006280000042812d0024180401980060b80803a0000648100748000c80200ec0070180401d00010703e03a0,0x2301409480004606012c000104050252000028381f68000050313ee00143b06010c0000140c4f380050305c046000a0e03008c0014020e07d800280a0c02300050143e0460c0906010022000c0915810530240a0400820050184e0414]
def p10u2d8 := pageBank extraWords 4 4 40 #[0x250a04140064080314c8140803040024a60414]
namespace Cp9u3d7
def R := chunk book p9u3d7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe noNext ok
theorem c0 : R 0 3 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk book p9u3d6 p9u3d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem c0 : R 0 8 0x4058000020580000b85e0000b00000000005800 = true := by decide +kernel
theorem c8 : R 8 8 0x100b00202c0000b0040040b0020170bc01016 = true := by decide +kernel
theorem c16 : R 16 7 0x100b00202c0000b00000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk book p9u3d5 p9u3d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem c0 : R 0 8 0x10168010040b40080100200c0480200426c2b00005a0000002d0d405800805002004008070120004d = true := by decide +kernel
theorem c8 : R 8 8 0x40080100200400801006008588010000b0030050d410c2b00201010c0180205a1580302d01202400809012024048050120086e80100200021 = true := by decide +kernel
theorem c16 : R 16 8 0x801000010218010060040180801403c0000c18e0040002d002004008030100284280002e0140280100201c0480013601c02801000164028010020040380900002058 = true := by decide +kernel
theorem c24 : R 24 8 0x2c064028040181bc0180300600c0180210a0800b88f12002c2508501004c0400e0281b80800c0100541906f0121940400a0101bc0100605a00c0180300e00c3201300404063 = true := by decide +kernel
theorem c32 : R 32 8 0x10100680c8090120240401416202493017012024048080102c40100605a34ca701b29a5500908524c06c008000201bc0380900601c0380610a0000202d0400644790c01e12842 = true := by decide +kernel
theorem c40 : R 40 8 0x80700e01c0480900e01c0300c18c0041083603c0741684a10a01c0201d0000083780700601c04809004210000160020040380901600037 = true := by decide +kernel
theorem c48 : R 48 8 0x10121940401c0b20180b8211fe3481283804c2142f0250060082c809012024048090120240401018e0080b82106c0841c0230942100f0210020002c = true := by decide +kernel
theorem c56 : R 56 8 0x202c0202900a00c038041360180202d14803c2502b1027104202805600c0100c0de2900584a0525e43f08501009c040220b2020128080401640485f0100782c = true := by decide +kernel
theorem c64 : R 64 7 0x402803002004008090100505880405a0140280500e0184d8050ae0140180700a0104d80200c0b4a88d205a0e4bd01210a158168010000403780b0000ac0280500e0184d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (appendSafe (cs c56) (cs c64)))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 8 0x100e01c0380b00e01c0480900e01c0380303601c038070045dc0280700e0100106f012024048090120240480900e004048090460240480901201404809012024048150020241180900a02411805010b5c058090120040180300a0240480300e0140480100e0140280900a00403805012014038090060040280c52a02c04801006004008050120240080300a0241980300a0100080900a0241180500a0140080501a0040280502cb0402801002004008051760143f82d1220100080524a0140b17700600c0180300600c018010024840087f0020b4029a500247c0084837201c0380700e01c0380300200c0380700e06c0380700a01c0180700e01c0281500601c0283100e00c0680700a0196b = true := by decide +kernel
theorem c8 : R 8 8 0x809012024178090120240e80901201c0080901208c0480901202403809012024048090d6024048230120140482300a0241131900e01c358010100104280900a0240180200821400801012024048090060240080100200404801012024008090020740080900207108809012024048090120240480901201c0010900e01c0380700e01c0480900e01c038070060140080d006018c6809012004048000de00c0080500e0140481500e00c028070060108f = true := by decide +kernel
theorem c16 : R 16 8 0x80500600c020591263c00104301601c0480100201402809012004018090122cc0180501208c038010060140180900a0040280100a0114a80b00e0240282300a0140880300a02404801006024048010060140380300601c0180900a01402801008a540480901202404809012024048090120240380426a024048090120240484f0120240480900616c048090120240480900a024048090008440080900600c0080901200c0080900e0140480101200c0300231a02c0480900201c01805012024038090d60240080900a014048050460040480500a0240080900a0893f = true := by decide +kernel
theorem c24 : R 24 8 0x380300c0440080001c26c0080106201c0000c01601c0080506201c008030060040080100a004008010060240a2270120242f8090001bc048b301001c0000810801c0380102a0c40280700a0240a8150060540380300e00c0218d00e01c0580700e0240480700e06c0380702a00c0380700e018c6801002014018050120540381500601c02801002010a580300600c0a80300601c0480302a0040180300203401803006008d1 = true := by decide +kernel
theorem c32 : R 32 8 0x100200404809012024018090020040080100e0040380900201c0080f00e024008030020391e80802e0200880900e17c0480100201c01801002010a501401c0200201a0de024008b30100340480901201c0180100601c011350120041180100200401801186004048000260040200b006024008090120140480300200c008010020000c2ab012024048230120240480900602402809012024018010105dc5980602e0080a06f012024048080260240480909e0240480900600404809012024048010120240480900a0211e = true := by decide +kernel
theorem c40 : R 40 8 0x100e014018030641bc0580900a0140380500a00c0380700a0140280401052c058070120140080900e1440001d01602c088090160241180700a00c0380901602c0280b022014058050160116080b00a0040380900a004048071e202c0580b00602c0c80500602c0c80900e00c0180900e00c042690020000f8050020140080500201400805002014008050020147580101602c0580b0320140581900a0140280500a011768010120240380101407c0480101208c03801006004038010020040080100a014008010008f47880203a0002c80b1e202c0581101602c0580101202c0180700a028a5 = true := by decide +kernel
theorem c48 : R 48 8 0x403807012024048090120240380700e01c048070120240480900e0240381d00e0140384847a00401803006004018070060040380700a01c0080629602c0480900200c018050120240180700a0240080700a0140480500201c0280501201c048010060140d01a55602c0280901201c0380300a0240480701202404801012014028050120141180100e0140480500a08c0229501601404805046014058110060140480900200c0480900200c0280500a0140282300a014028040420100c2ab00e01c0080b022004038010060040280100a00404805006004001a300600c0180300600c0180700007c0085900004c0294700247c0084837200c0180100200837 = true := by decide +kernel
theorem c56 : R 56 8 0x80500a0040080100a0840288107223c0202500a494028162ee02c04801016004008050120240080300a0242b80300a0101280900a0241180100a0140080501a0040280502cb040480700a0cc0402301201c0480900201c04801002000b081404601c0a80100201c0a8150283740080702a004018030120540280300e0040a801002004001770020540080300200c018090020040080300200400801002004061a30060040280300a0240a81502a00c0a8050060040214b00e01c038090120240480900e0240480901201c0e80b00e0b8c6 = true := by decide +kernel
theorem c64 : R 64 8 0x80700e01c0380700e01c198030000c81880623e00c0180300600c0180701009c008010080b8168010060040118d002004188030000a8148030020141880300200400801002014028010060240a1fb0120cc040270001b813801002054188050060140480302a0540a803002010b08030060540180300e0240180101a00c008030060540016100a00c018040041bc058090020240080900a02404807012014048070120140480501208c028030120140380100a0340080500a08960 = true := by decide +kernel
theorem c72 : R 72 8 0x4028050080ec0582106e23c058550162440202900a128b08050420dc2a88f12009c250b102a0140080502a02c0080502a0140280500a52c0280500a010c6808066020178090060240080100200c01801064068a580900208c0080300200c000310020240082300201016803012004048090120201a03900215c00801002004000365ae024008570100ac0480901200c0080300200c0113501200411801002004018010d20040480108e00402029006024008090020240403500200c008010020014a809012024118090120040480501202404803002020a5 = true := by decide +kernel
theorem c80 : R 80 8 0x8090120240480808e024048090100fc0480809a0240480809e0240385f01201c0480904602404809046014040365ae0240480901216c048090120240380608a024048090120240480207a0240485b01201c0485b00e024048090b601c04803010c640485e0760240480704201c5580809a024478091200d40b17700234ca704b29a154ba032162004048050bc124008051a6014a704608a014a68052ea0001818d00a0141004311e1544802f09431c008050080e8208050160801f03d01623c058910080b40284a31a0140282106e0dc2a8900560d863 = true := by decide +kernel
theorem c88 : R 88 8 0xa60040381b0020140180501201c0a81502a0540080302a004008043720540080300200c018090020540280300205400801002000288010006e40480300601c01809006074018000a201c048090120540080902a0040180700a0540180247a00c0280100e000020850420240281500a0004280300600c0181500600c0380900a00c0080300200c0a8002ee0240480901202025809012024040430120240480900e02404809012024048071660240480903a0040401a556020240410120240382100e2ac0404f01223c0490c072058bb = true := by decide +kernel
theorem c96 : R 96 8 0x2004018010060202d0630020141080506c1802f805072014168010946e40080700e0040180100200c018080aa0140080300a01c0d8030020040080001c7ec008010420d81105c01a0b47f0c70020040080301016c0282100a0d82c05700802c0282d002128c68050120240480900a0040480100e0140180501a0240280300a0340180900a0040280d002011298090d60202a0080de004108360a80182982d0942c4048330101482c = true := by decide +kernel
theorem c104 : R 104 8 0x2024038050660202c80900e0140406f00e02400801000060bb80900e16c0380300e024038c300e0240397700e0082b80901201c048090060240180701201c04807010a540380b00e024048090020140480701201c038090120240381d00c68c018210e23483695202e0b05880300600c038030c81ac018010420047f8011a41a033801072004161b900600c018090060040180300e1ac0080300e024038020285dc04809002024048090120140480300e084038470125dc040130120b4008483ca0040082106c1941c01105a12863 = true := by decide +kernel
theorem c112 : R 112 8 0x8030060083b80114a000148010963fcbc8010e20043f1610062901384b0961c4bc87e162020368080ca0240380501201c358030060008f8080d6020318210941cc1c07418e020348080c20240385f0101c03980706600400801008584048070b601c038070120183380701201c2d80700417c04809012024048b301201c0380701201c0380900e0101b2d70120cc0405d0120240280900e02401800212024328080b6084250700de0b063 = true := by decide +kernel
theorem c120 : R 120 8 0x20040086a10a004008052a2014690831720141c80505a0001818d02a01c038050020040580700a0083e80b01601c0580500602c0580700601c0180700a004058190020014a80b0041ec02805016294258ab0142040588101605c028162ee054038050020140280b00e144000790160283f8070160284080700601c0580b00a02c0880b00a02c08805008b04058040ee0140280b14a12c5580a0fe02c0b80b0fe0140b17700600c5202f0941f4408710fc31c0180300c1d83d8030022940002d0021283c8ef0022040087e31a00c018a40560dc408ff0e21f863 = true := by decide +kernel
theorem c128 : R 128 8 0x2024048070120240480900e01c3680709201cbb80928e024d28050906e4008010020040180100a0040080100a2b4028470161240285900a1fc008483ca02c03807002024058070120084380b01601c0580501202c0480b00e00c0380b00e0240080b032014002950082140280500a02c528210420284580b04202cbd80502c5dc0580700e0140080b00e14400083016028448070160284580701601c0580b00a02c0880b01601405811016011608050d60140280501629410821014224058210162ec028162ee00400801002004008050060145680504202c3680403e014908010906e4009511a421ca901d0580c858 = true := by decide +kernel
theorem c136 : R 136 5 0x20140380100200c0380100a5ec028160ea434028c100a49402816346014018010020040480900822c020800e413c0202500a3040281634602c04801006004008050120240080300a0241980300a0101080900a0104680900a0140080501a014008050180d96b80500200400807012004020890081f83804d00a28c0200100a058d180500a0040080300e0040282100a0583788f00a28c0292500a058d1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))))) (appendSafe (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))) (appendSafe (appendSafe (cs c104) (cs c112)) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 8 0x40580700600c0080100a01c0380100600c038050060140280d00e0140181b0060140280300a0040280b17602c3f82d1220280480b16202c7180b02cecc01803006064018010020040180f00200c0180301a0040180100600401805006004018010060100280300203402801002034088bb0221fc1689000e304088b102205a1080b00a00c018070060140680500200c0380700200c0080700a01c0280500a0140280501a00c0280b17602c3f82d12202c7280b13a02c7380b02ce7401803006064018050060340080300200c018020060040180100600401801006004018010060140200500a014008010222ec0887f05a2444e9a102239c088167ea01c038030160640180301e00c0180100200c028012e20043f80121a004cf80b33a0047380102c9a40180700601c0180400601c0180301e00c0180300600c0080300600c0180100266c009210021fc0082d00a4d40091f0021218c80b0060140280500a0140280d00a014058bb0161fc168910160b4058e70164940581644e01c0380700e01c0380300200c0380700e06c0380700a01c0180700e01c0281500601c0283100e00c0381b0060140c96f032664cb94b0322c4148c1030001ef = true := by decide +kernel
theorem c8 : R 8 8 0x80500804c0280b00a02c0280b03a014e180b00a02c0280b00a02c0f8050160640285b0523f4058b500a04c0981302602c178130b602c0280b01602c1780b0b602c5780b01606405845016114224d10122f40180101615c098090261140180702604808805012024048090260240280905e01c0484502601c0180b0160140380b01604c0580b00606c0580504cf7c0480700e01c0381500e0240380900e16c0380703601c0380201e0240380703601c0485b012024048090260240380700e00c0d80900e0740380700601c0480701204c0543700e01c0380703e0240385b00e0180680700e00c0f80900e0740380700e0240380900e024048070120240480701201c0383300e01c04807164e1c0380700e01c0384300e16c0380700610c0280700e07c0380700e01c0180700606c0381d00e01c0380702601c0181b00e0740381f00e02c0381f00e0742d80b00e00c0d80705e00c0f80b0212ec5180900615c098010260240480700601c0981f00a0040480900e01c0380500204c0981302602c0482f00e04c0f80b00e04c098130260140181b02602c143df00e01c0380700e16c0385b00e01c0180506200c0f80700e01c0f8070b610c8c8070b601c0380b00e00c038070b601c2d80700e04c0280300e01c0f8070b600c0f81901602c0180705e00c0f80b03d39c0380700e01c0380700e01c0180506200c0f80703a01c0381f00e01c0380701601c0181b00e0740380700e01c0980500606c0381d00e07c0380b03e01c0f80705e07c0580b00606c0382f03c02a68 = true := by decide +kernel
theorem c16 : R 16 8 0x10160240a89302a0240480b02a0240181504a0040482f01600c0380b00a0140389300a02c0380301602c0280701602c0580b0160140880b006079ce8090120240480905e13c0484f0120740480900e13c028090120bc04823012074048090120240380901208c0481d01202404809026024048230120bc058290120740482f01202c0482f0160225d801002004468010160041780505e0040282300208c0080d0460040001900a0040280100a0040281b0020740280100a0040280100a09c0081d01602c0580b05e0140880b05e0443080500a014088050460443052901216c048090b6024048090b60240e80900e03c0381d01216c0485b0b63f40480901202404809006064038090b60242d8090b60242d80903a0241180703a06c0480901202401809012024018090060127e80900e16c0380700e01c0480602e01c048070b601c038070040540480901201c0485b00e01c0d80901004c0480700e01c0480700e00c0280101a01c0181b01201c0e80701201c054790120740e8c50120740481d03a0241780903a0241180903a0041380301a0240e8090120740481d01005c048090120740381b0060240481d0120240480900e02404809012024008090120242b8090020227e85b23216c2d85b0b616c0e84f03206c2d9370b616c9b85b08a4dc2d81926e3242d85b08a16c0781b08a16c0c85b0320a18181b0340540d81f0360641881903607c0d81f0360a40d81b18a4dc578ae02003c0c81b05207c0c81f0320a155 = true := by decide +kernel
theorem c24 : R 24 8 0x100e01c0385b03601c0380700e01c0180100e0740d80700e06c0380700e01c0180700606c0381d00e01c0380700a01c0381d0b601c0389300e00c0d80705e0140380303601c11803036014084bb00e01c0384300e01c0385b05e01c0380300a00c0f84300e01c0f80700e01c0380300e00c0d80703a01c0380700c0740380303601c0e80703e01c0580703e00c0d80f01601c0181b00e0bc0502105c07c03822a520240480300e00c5c8ee0262880e8c10540688f8010020040001b0020141180104a014008050020040082700a004028230523b40081d00a0040280d0020140080504e09c028270020140080f04604c1480103a04c09813026014088050460140681b00a0128980500a02c5980b00a02c1780501a02c0280b00a04c028290160140582300a074058050160140580501609c0281d016014098050160a41480b05202c0580b03e0bc058110160bc0581903e02c054d100e06c0385b00e06c0381b00e10c0382f00e16c0381b0060640082300e06c0380703601c0281b00e00c0d80703a01c0380700e0140380303601c0e80700e02c0380303601c1780500e00c0d8070460100c8070454fc0280900a0145c809012014058090060241780100a3ac0280700601c0281b00a0040380700e0140080500e0140980500e0140280500a0140282700a00c0d3df00e06c038070b601c0d80717201c0380703600c0c80100e0740d80700e06c0380700e01c0180700606c0381d0361840380700e01c0280700e01c4980700606c0382f00a01c0181b00e08c0282700a0427e = true := by decide +kernel
theorem c32 : R 32 8 0x200c0180300600c0180100a09c008030020640180f00600c0c80300602c018010060040680301e00c0180b0260040180101a00c0780b0320a40180102200c0181f03202c0580b0520640080d0020640c000a260240480901202404027012024048230120240480901202417809012024048090120240480901216c048090460240480901208c0480904601c0280901200c058090120040544d0120240480905e0240485b012024048090720240481d01602404809012024048090120240480901202404809012024048030ae024048010d4e1c0485b01216c0484501216c0482305e3b40485b01208c0e8050460647e8090460240480804e0240482f012024118090460141480901202012809012024048070120240480901201c048090120140280504e0129480909e0240480901216c040250120240482301213c058090121140485b0121140480908a0240e80b08a0240484501216c048090121140481d00e0240484501216c058190160a40484501208c0580b01604405828a7e00c0180300600c0180100a0c400819006004078030b600c0181900600c0580300200c0080f00616c0c8fd00600c0980500200c0080f00616c0580b00200c0f80103200c2d80103202c0c80b0520627380703601c0380703606c0384300e01c0381b006064008030360640380703601c0380700e00c038030360644180703a01c0380700e014038030360740380701601c0181f00e0740280700606c0382300a04403822a7e00401807006004038070120240080900a0240080900a2e40282b00a330068a300a3040282b0080893f = true := by decide +kernel
theorem c40 : R 40 8 0x40480300600c0181300601c018090060740180301a00c0180006201c0180301a00c0481d012024048130120240181300200c0180101a01c0180f00600c0180300e02c0980300518c05809016018178030160042b8070d600c038b30060c81617702a01c0280100a02c0080b0120240380700200c0480901601c1c80300e0242d80b0140ac0480b00202c0880b0120bc0080901601c0580303e02c058010160040580b02d0dc0380702601c0280a0520240385b00a02c1480700a00c0280303e00c0280d0160140480504602c0280500a02c1480300a02404801006024048010060140280500a0141380500a014028270092ec1c8090020cc098010260240480700200c0981900a0040480900e01c0380500204c0981302602c0482f00604c0c80300e04c0980b00204c098050020340980b05102c0280501615c0585b00a08c148ed016014058050160a40281300a0a40585b00a16c05805016014058050160bc0985b016014098050160140582901616c0581903e02c1482901602c0580b05202c1481101544c0380700e01c0381f00e16c038070060141880300e01c0381f00e16c0385b00e01c0580700601c0385b00e16c038070260140180700e07c2d8fd00e07c0581f05200c0f81901602c0181f00e00c0582903d44c0180300600c0181d0060740080504e0040180103200c0180303200c0e8251aa00c0e80b0060040180100600c0e80303a02c098010060040180b0320a4008110060740081902202c0580101607c1780100206294 = true := by decide +kernel
theorem c48 : R 48 8 0x80700e0040082700201c0d80009011c0380100a09c038010060040181b006004128090001140080100a0040080100600461801012000208010080f4018090120240480501204c00803002004008009ce004008270020040080b002004028110060041280500200402827006004068010020002180900600461801006014068030020240480300e0040480100e2cc0483300e004048010051e40484f012024048090b6020208090120241180909e02c0280908a0240484501216c048450120242280903a02c228b50121140485b01202404845012074038050121140485b0160640582901211404823016024058110160a2c08050080fc0280b03e0101e80b00a02c0880506202c0280b00a02c1480503602c0280b0520140680504e114090370240d4098130240cc090310160140582901607c058190160a4058290160440580b01604405828a7e0140203b00a02c0280b00a02c1180518602c0280b00a02c0f8050160140581100a074148610162d40281302604c0980b05e04c0e80b00a02c0580501a06c058af03e02c0582f01608c058af01602c22844a260249303900e004098270162cc09809026114038070260481b8050120240280905e01c0981b0120240980902604c0180b01604c0380300e02c0181b0260141380b01604c0544d01201c0380702a01c0480701201c2d80700e01c0103501201c0484500e0242d8090120240481301201c0381b00e01c0980700606c0480703a01c0380700e0240380902602a268090be0040080b06604c0481308a004018130240cc02809012024098090120140482f0060242281300e04c0580b00601c0581300a0040580b0160040680b00a09a05 = true := by decide +kernel
theorem c56 : R 56 8 0x100a0240280502a0240380905e004028110120140580900a01c038050360040280100e00c0280100a01c0280b00a01c0180700a0140880500e08c0280500a011fa805012014029730120240280900a0040482f0020143e80500e0040180501a0140080700e01c0280100a00c0281300601c0280500a0040280500a0141380500203205805012010298070020147580500202c088010020140280700e004018050020140880500e014018f100e144018050160140380500a0440280504e0140080500a0140282700a014084790160240a8f10160502880900e0242d8010160440480b02a0240580700e02c0280500e3c40280b01600c0580b0160a40580700601c0580502202c0382301602c0580a84202c048150a2054048090160240580102a0c40080905e02c00803016014028030a20140580701602c0580300e02c0580500202c0580b00a04405801030f24008010022340080b0020bc0282305e0040282f0020040682300200027805002014008050020140680101e014008050020140080504e0040780b0160bc0580b00a0440581f0221040280500a06c11805022014068110815ac04809012024040450120240482301201c00809012024178090120240480b012024048090b60240482301202404809046024048230020140480901202404809006014048090020123c8080860201f80900a0240303b0100e40180609a004008050020180d803014128fd = true := by decide +kernel
theorem c64 : R 64 8 0x40480900602c0c80301200c038030060040080300a004468010e2000228000ca028138011ce0040b27f00602401809006010318090060041280900601c018030060040180300600c0180100006400055002164000410080940091f002121a280700e0cc018032e61281d8380c20ac1605e23e0040080100017c00805036004128050020140080100209c0280100a06c1491b00203c0280d002014008050020141382700a09c0080f00a09c008130520040781302604c098050220140d8050093440580300a0140280501a0140280500a01c0480a0a202c150390aa0282e80b14602c7380b02c94c0a80b01201c038010060240281500e5cc0105302a0502880702a0540181504a02c0080701216c0a8140b60240a80102a0c40a8090460040481500e054038150020540043700206c0085b00208c0081b0160402c05700208c0281105e1e40081b00a0440c80502207c008000aa014008050020140080500201400805002014008051d60040580b01602c148050160a40280500a0440280500a0440856b00a0240280502a0240380905e004020550120140080b0220040482300a0140380500a00c0280100a01c0280300a0040580701600c0280b00a01c0280504e0140382300a0040280500a010278050020327e = true := by decide +kernel
theorem c72 : R 72 8 0x4048090120240480909e0240480103a02404809012024048050120240480100c1bc0383900e204038390100940493500a1218c80500a0140a8070020103280500202c0880100a02c0280700e004018050160f40080500e0140180501202c0380b00602c0080500e0140281100a01c118050020140280500a044028010192940080300600c0080900601c0480100e01403807012004018050ea014258050a80bc1c805056014168040d8aac0480500e004008010020140280700e0040180500201403805006004048f100e144018050160140380500606c028040460140080500a0140080d00a0140802c7ea02c0480300600400805012024008030060241980300a0140680900a0040680900201c02805002014068050020282d80b0541342a80a0420281580b1c602c0b3f502a0240480700a0040280b00e02c0380700200c028010160183080300a0040580a0ba01c0580b00602c0c80500e02c038050160440580705e02c0080501602c0506b00a0040604a8f202c028030060240180501a01400803012024008030020240280500a01c0281b00a024038070120282c80b0541242a80a0520283480b1ce02c0b39d00600c018190060140180d00200c008030060083180100600401801006004018010060040180500a0140281b002004080570220a8238540ce28c088e7022059fa = true := by decide +kernel
theorem c80 : R 80 8 0x8090020040381300200c0080900208c008030020103b803012024048010120240080904600c0080d0260140180700200c0081300204c008010020040080101a0040080c86e00c0185d00600c018030060640480303a02c0a80100600c0081900e00c0780300600c018030720241980300601c0180f0060240480300e0240480300e1ac0180100600c2b8030051e4008010020e40081b0081e4028010081dc0080d00a0040081b00206c0980100a004028110020340081904604c3d8010720141480104e0140c80103604c008040ea048398050260141380504e014028050220140853f0120040081300200c008030020240082300200c0080d0020103a803012024048130120240080904600c0080d002004008030020040180b026004008010020040080d002004064630122f40180101615c0980902611401803026048398050120240280908a00c0481d01204c0480902604c0980302602c0580500602c0080d0160140880b02602c0540b072024018150260040980901200c0985d006004028010120240580500a00c0280500202c098290060240e81302604c0980b00604c0081900a02c0881302604c0940b01202404809012024048090120240380500c1c4038dd00e374038dd01009c0499d0160591e80700e0183880700e16c2d80700e16c0380b09e01c038230b601c0306f00e01c0380700601c0181b00e0740380700e01c018070062bc0381d00e01c0582f01601c0e85b01602c0181f00e08c0f86100606c058bf03e05ab5 = true := by decide +kernel
theorem c88 : R 88 8 0x4058030120141180500a04401805012024008030120240080300a0140280d00a00c0180900a0040680500a014058210162003d8370162fc05029016394058167ea054058070120bc0480901202c0484f0020140480b00e01c0280100200c0380700a004098030160240582f01602c0580303e00c058190160241780b0060240580b016004058190020140680b01605a7380700e01c0380703e10c0384300e03c0180505200c0380700e07c0381b00e03c0380700601c0180700e06c0380f00e01c0580700601c0581100e07c0180d00e07c0582900e00c0c80701601a5d80901213c048090120240480901208c0481d00a024048090120240480901213c0481d00a0040484f012024278090120bc1780509e07c048090120241780909e01c0082501208c0484f00a014028430613f4008090020040083900e14400801006004068030020040380700200c008030020640380700200c7c80100a0040080303600c0081900224c0581300200400801002004068010020623c80b0120547c80901601c0485b00e02c0f80901602c0484f01602c03807016014038071f20140280b01602c0580701602c0580303e02c0382301602c0580b01602c0b4210160240a89302a0240180909e0040581101202c0480b01600c0180b00a0140189300a02c0580b00602c0580b00a00c0580502202c0181f01602c0580a79204c0007b00e04c00801002054048070260cc040790120240480902601c0481300200113 = true := by decide +kernel
theorem c96 : R 96 8 0x401803002004138010060340009412600c0080504e00c0080101a00c00825012000488010020040280500200c0086900202400847002010458030120240480101202409801006004008010012ec0380f01e21c0380f00e03c0780703e01c0780102200c1280301a01c0780701e01c0380f00e03c0308f00e00c0186900601c0780700e03c0380700601c0180700e01c0080700601c1980700601c008069fa0340608d01a0404581101a0440681901a0a40681101a034438c410c2141385d022034148190220a4088105560242f089002004098270160cc0980902611400803026048438050120240481300a024178030260340480900604c0980b01602c0981300602c0080d0260141380b0150840480300600c0980300e00c0480303a00c01803000214038030121140180903a0240480902602404803002034018030020340380301e00c0980100601c0581300600a108090020040380100600c0080100e01c0080300200c0380700200c018091f20040280100200c0d8030020640089300020c008010020040080101a00400818058fd4058030120040080500a0240480100602404805006014048230060140080900a0040280101a0140280b04202c4083911e0284080a05602c5880b02cecc01803006064018010020040180102200c0180301a0040180100600401805006004018010060103f8030020340080101a004088210222041c88e0fa28c088b102205a10 = true := by decide +kernel
theorem c104 : R 104 8 0x20105009f0020140583d0020140281100a0140280500a02c0580500a054058370160841b88f0161540589100822c0284a6060240485e13a0240480901208c0480900e084038ab0120dc0485501223c048901120591309d00a0140a83d0020540a815002014058050160dc1081306e04c2a81306e04c4881210e04c1b2690020040a80100a044008050020140080102a0140282100826c0288f026334028910002140084a4d20240480901202404845012024048230120740380101202404809012024048230120740209b0120241184501202417809012074118070120240480908a08c0381301208c0482304652c0380900e06c04844a2600c0480900217c108ab11e0d81d8551201788f80903a0240481d012024040910120240e80703600c0780903a0240e81d0c2024048090120240480102200c0481d0120740482301208c048230120740180f01a0240480901200404809012004028010113f40480303a00c0180300601c0108f0060240181d00600c0180011a01c048090060240e803006034048030120204480100601c0080413025c008030060040680700603c0105f00600a3c = true := by decide +kernel
theorem c112 : R 112 8 0x200c0680300600c0680d006094018010020840080301a0040681100600c06803006004018010060040681107e00c07803006014018010060040682301600c008030020640180f00a00c0281100606c0080d0020329f8090120240480815202404809010294048090460240480904602403801012024048090120240385f00e084038ab0102cc0488f01215404890132059d9809012024048090120740480900e0005380901202404809012010518090102ac04808162024038bd01208c0480701201c0481f04207c550ae15a0bc4782f12025c0b42101202404809012024118bd012024048081420240480901202403809012024048230120240380100e084038ab0120dc048370121540489012a059ce809012024048230120240480900e00461809012024048090120104f8090120205580901201c0080901201c0280701207c1081f1560dc4782f0aa0bc4809302cfd4048090120740e8090120240480901201c0180f03a0240e80903a024048090120240480102200c0481d0120740482f012074048230120740081d0220240480901200404809012004028010112ec018090060042f8010082a05380300e0046980129e004a68011a6154668012ea008472270020040080013a0140280a14828c0280100a0040280100a0840288f00a0dc2a8cd00a2440008d0021294a = true := by decide +kernel
theorem c120 : R 120 8 0x100600c0a80300601c048030020340180100600c0a801002084008370002f4008390240d40082d0061294a80900204c0080300200c0080900208c008030020105e803012024048130120240080904600c0484500204c028030020040181300202c098010020005d8010020040080d0020040647900e01401803066084258370702e41501b05847c00811002044008210020440284f00a0840282f0020440283d00204400801016004028010020340d805022004060b7002014008050020140880016a02c0080501602c1480103201402805022014088050220140853f00e15c1080900a0542880616e01c0085701204c0080500a0042880a3720240180300600c0181300601c01809006074018030060005a80700600c0c8030120740480901200c0480900a00c008030060040680700603c0980100601c0181300600a1b8050120140282101200c058190020241180900a0240280500602c0c8030020140080500a0140180500a0040580300a04c0280300a0143e80500606c0280500a0120580300600c0e80d00600c018010020040180301e0340180301a00c018010060040180101a00c078030060140180100600c0781d0a200c008030020340181f00a00c0080d0081b40080d0020325d = true := by decide +kernel
theorem c128 : R 128 8 0x40380700e01c0380700e0cc018001b035c0380304200c7f8031a600c1c8021a81080b80305894c0180d00600c0e80301a00c108030020043e8010060340180f01a00c0180d00600c0080300200c0080d00603c0684100600c0280300200c2880300200c0080d00607c0280300a044028270020340080c9fa0240480901034c0480901213c0480100202404809012024008090120240480501201c2380704201c238090720202080905a0042434500600c0180300600c03808186004008041a033c0080300200c008210020dc008390003301f0150020b40184a58200400831006000650c900600402831006004008010020040280500200c0481500831c0282100a0d83c8390080f40282d0021299780906602061801042128620381820b0790c30020040a83100a00c028090060540a815006004020b704204c1b8130f60481b81217e04c168130e0a540485e1820040381b00202c1981301204c2280100604c090bf00a02404809026024048050260a40180903a01c0981302604c0580b00200c058130260040580b0260040680b00a0423c = true := by decide +kernel
theorem c136 : R 136 8 0x100e01c0a80700e01c0380700603c0380702a00c018a50042140184b006204018810263bc0187e4d20206c8081a20240180900200400803006004198210943ac1c04d0586e404801046004018010060006b8010120041180100833c0180900202404809010380748010ae004008010020040282100a128730e500a0e40282c73a0240082300201c03801006004018001aa00404801046004018010083340180901202400809012004028110060240e0c500a004018010060140381b0060005c801002004008010020340080101812a7380900215c040cb0120240480300200c008030060842507a1c4124161b901200411801002004018010d2004048001a6004020c900602400809002024040e100200c008010020040282100a1286f0dd00811c0282c6e202404809046024048010120140480901200c0080900c36c03871012084048dd0101140490d0020593f80700836c02809012024048050020143e8010120140380508e014050c70020040180700e01c0280700e014058290060140680900a0040280300a034028050060240280500a0040280d0020140680500a09a89 = true := by decide +kernel
theorem c144 : R 144 8 0x400831002014028050020340280100a0040580100a0040280100a0007980a1ee004050fb002014008050220140280500a0141e8a50962a87c8ef07a2041e87f02205a108150160040080300202c08805002014010f101600c0580b0160140080b01602c0880b0060040181514a12c558151020540b8150560543f80b02ce740083100202c0081100a0040280100a0040280100a0040280100a0007780b0143dc0580b00a0040280500a0140280507a294258ab02e05c1e82b07a1fc088167ea00c00815062004018030060140280500602c028d900a1c4029a302a3740287100a1fc008164a601c0380700e01c0380700c3b4018030003d07980300e00c5280211a00c2580310200c258711de00c3f29500601c0180304a01c010f01de01c0180104a01c0180300600c0080102a0045680115a00045801096204408010e20043f30302a004050ed01602c0580b02202c0581514a12c5581502e0541581502e0543f80b02c898768030060541280100e0040380702a0540a80715a364090870260dc0996d0261c4098710261f934 = true := by decide +kernel
theorem c152 : R 152 8 0x40180300600c2880100e010800ff00601c018012a200469801072004100531720041680211c94c0585101602c0580b02202c008090160140581514a08410815042050288150420545d80b02c94c0580902a144058150420240480b01202c00815022004048230160040180b00a0140185100a01c0580b01602c0580b0160a40080301602c0580101602c0580502202c0080c89a0240484f012024048090120240482301207402809012024048090120240482f0120740280101213c2780901213c0480909e13c028090120240484f09e01c2780101208c0484f09e5bc0380500e07c02830a2600c0680303a00c0680301a00c1280305e004178010da0041180301a00c0680300a0340180101a00c0080d00603c0180300a00c008030020340180f01600c008030020340181f00a00c0282700606c0080d0020329f80501201402815012024028010120bc00805022024028050060040180501a01400803002014008050060140580500a0140180500a0440280101a014023c90160240a8510160541080901202c008090460040581101202c0580100602c028050061440280301602c0580b0160a40580b01600c0580502202c0080d016029fa8150060040080500a0040180b0003d40580b02200c0580502200c0080301602c0080b0160140280502a294258ab0283f40a88102a0ac0a87f016059d9 = true := by decide +kernel
theorem c160 : R 160 8 0x80b01600c0280500a0140280300601c0280b04202c0b0c111e02c0b80b14602c9280b02c8f40380700e01c038070060040180700e01c0d80700e0140380300e01c0380502a00c0380506201c0180d00e014038192de064cc0bb2960641c828016064cb3df01600c048050020240180b0004040580b0220240580904600c0380901602c0080b00a02c0280b00a05452821042050858150420502d81517602c0b3b300200408805002014008050020140080b002014008050020107f8010144140080a2120040580100a0440280500a0440280507a2941082020e2e41e82107a2ec0881684202c028010060240280101200c4980b00602c0580b00a00c0581901202c0581101200c0380301205452821042054108150420502c81517602c0b39d002000818050020140080500201400805002014008050020143e8010160288280b0160140581900a0140280500a0141e8a50420841082107815c1e8bb022059fa8010120240180101440c0480101208c0180100e0040080100200402805002004008050da0145680504202c1c8040aa01490801090d140280900a0140a8090120140480500202c0880101208c0280700202c0880300a0040380100a01c0280101600c0280b00200c0280500a0040280500a0140880500203210 = true := by decide +kernel
theorem c168 : R 168 8 0x80b00a0240282300a02c0880300a0240480100602404801006014028042220140280500a0340280500a02c1080b02c37c1b80a0ce02c4e3710120240482f012024048090120140f80901202087809012024048070120240480901201c048090120140d80500a0140f82103e0586e88f05e28c179a102e059fa8030060040581100200c008050020140080900a00c0080100a084029a300a084058dd0081940299f0020595580100200c03809012024018010120040080701200c0080f00a364020db00a0840a07100a234029710020595580300600c0180300600c00800206000868001a6010878000c6000011b900200404809012024018090020040080100e0040380900201c0080f00e0240080300203c0286d00a2b4028470141bc0201900a66c008486e2004018010144340180100a0c4018010020040080100a01400803002014008010020145680515a0142380b1020142c8050fe004243450160240280500e0140280500a01c028050160840581618a0dc0505d01605c0582d0160591e = true := by decide +kernel
theorem c176 : R 176 7 0x200401803006004018070060040380700a01c0080700a1d4028ad00a1504183900a0ac0202300a0b13f80b012024008030060140480900601c0280900201c028050120140080700a01404807012004018050360288580a1f83a85980a1020281080a01202c0b3c900a01c00801002010848041f43a05880422e0103f8042305dc0580900200c0080100a024048010060140483300601402113012014021170120140280100a0340280100a034051070143e0730af0141f40500673a0240480905e0240480903a02404807002024048230120240480900e024048090120243580901208c0480501208c0280904607c5c81f1dc3905682f1460bc6011502d08405805012024018070060140480900601c0480900201c0280900a0140280100e00c0380700a00c05821016058718370162fc050690162740581673a01400801002004021050083d8700ab00844c02111008010bb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 8 0x80701e01c0380f01e01c218070060080380301a01c0380701e01c0780701e03c2080700e00c0380300e01c0380100e00c0380703601c0d80301a00c0680301a01c0780b00e00c038030020347480d0fe0348680d05a094588e31820340b5d900e03c0380f00e07c0380f0020440380f0060340380f00e01c0380f01e01c0380300600c0380700e03c0380700601c0180700e01c0080700601c1980700601c0180101a0b40682d01a1fc0682d1ca2c4718c101a05aaa80700e01c2180700e03c0d80300a00c0380700e07c0380700e06c0380f00601c0180700e01c0381b00e03c0580700601c0500300e00c0381f0060340581001c0340181900e03c0180b04a2ec1287f05a244128b104a0b4718c104a05ae180301e00c078030ba00c078050180280480301e0040680d08200c068030060080380300a00c0680101a0440080301a00c0100500200c0080300200c0080300200c0080300a0141380500a004008111d20445d8110fe0b4488e51620447381102d8140789b01e03c0781f01e0300280d01e07c4380f04e21c0780d10e03c0d80f04e03c0680f05207c0c81f01a09c1692109a1fc2682d13e4d48f98f09a121e48010020040080b0020140080501a004068050020040082700a0040281b0020140680101e09c208050020140080101e0340280101602c0281101607c0580b00a0140280d00a09c168e90761fc1d89106a4cc1d8c10760b41d82ab2e0140280b066028018050160140580d00a0341488b0160140980505202c0280b00a02c0680501e02c0280b00a02c0980b02204c0780b00a02c0f8290160a40580b01602c0680b0525ac5d8350fe0b4488352660d47383513a0d40b5ad00e01c0380700e07c0380f00e01c0180504e00c0380700e07c0380f00e03c0380701601c0180700e03c0380f00e01c0581300601c0181f0300040380f01607c1480300e07c0580b04a2ec1287f05a244128e504a2c41a8c104a05ad6 = true := by decide +kernel
theorem c8 : R 8 8 0x40480901213c0480903a08c0480900e0140480905e024048090460240e80901201c048090120241180903a0240403b01202417809016024178090460241780703e02c0881908202c0484317210c7702719a10c5184207a13c6082b02d70c0e8d503a0740e82f03a08c0e81b04a0bc6281d0463140e82718a0741181d0460741381d05e0bc1482f04e0881a8a116e1645b02313251c6898f0b2121e48010020040003b002014008050020140d8011860040082700a0040280100a08c008050360040e8270c20140080508a0040081d08a04c098130260140881305e01402805022014110331720ec3883a03c0545183b3820ec1583a0716b40280501615c058050160140580501607c0280d0260141480b00a02c0280b00a02c0d80503a02c0280b00a04c0280b0220140e80b05202c0582f03e02c0580b02202c1702f1720d41501d19a0d4518351820d40b83406d5ac048090120240481d0120740482f0120240480700a0c40480905e0240e84f1aa0240e8090120240480b0120240e80903a0240480901204c0280905e0240e8090120bc0582f03e02c0584317210c1501b19a10c1584202613c6083505570c0d8830363f40d88d0362e4218b903620c0f91903620c0c8c90221e40d81a06a07c0d81f0360640d81910606c3081f03607c0d0330360601881b05610c2102f0860644184205a0f40f81910607c3c83c05607c3c53f03606c0d0290363301381b03e06c0c8270320ac0d0250362dc0d91716c08c0f81b03e06c0c81b0322dc4f0210362240f91703645c0f9170363f41d01f0362dc658ca03806c0c8b70363d41d81f0322dc0f8790322dc1d82ab0207c0f84203210c5181f1fa10c0f8250520900b81f0c232c0f8990864640f91708607c1281f04a20c0f8890862640f9170860780a8cb04a2640f8890862642189906a28c2101306a10c128990863d41201106a0aa9f = true := by decide +kernel
theorem c16 : R 16 8 0x100a01405833016014058050160140581900a0340980505202c0280b00a02c0280b01a0140780b00a02c0980b00a02c0880501e02c1480b05e02c1480b01602c0581f05e02c0880b0301dc1083502c1841b83502e0d41583505a0d40b5c300e01c0380700e03c0380f00e07c0380300a09c0180700e01c0f80701e10c4d80701e01c0380b00e00c0380701e01c0780700e02c0980300e02c0f8290060640380f01607c0381f00601c0f80b0160943a82505417c2a82505609028835056094c861b00a0f40282f00a234028750282140284f01607c278f700a0441e08301613c0283d0160445a8a900a0441787900a0104080b00a02c0f80503602c0280b0220140680b07a0140880b00a0283f80503602c0280a0fa0140680a0f6014158140f20542181502a0503b81504a02c1e81506a02c1e80b03e02c1e83d0ce02c1e81f0f202c1e80b02202c1e80b07a02c1e83c0ea02c1e81107e57c028050081cc028540e20140581f0081bc05805016044028270160ac0206d00a0ec028730741ac0580501607c0281b0160140581100a0340583b0681a4028630161cc028730160ec3985500a06c1d8b70161cc0282f0160ec1a06700a0343984d0a4194290630a614c290610a417c0583b00a0d40583b01607c0583b0322dc0583b0740e40583b0160440583b0160f40583b0221340583b0760acd080b0160502e8140b602c178150860282c8150160541880b0520541a80b02214c0583502a13c0587302a10c0581f02a02c0a8310160640a83d01618c0a8350161cc0a8350a632c0a80b0a415c0589502a0d40586302a0d41a05502a10c1a05302a0d40a83502a0d41a81702a0941a05102a0d40a84302a0d41282b02a0d41a03702a0d40a83102a0d40a83502a0d41804f02a0d41a8172be0bc1704c09613c8c82e09213c1784f0f20bc7683505e1cc3904709e464178fd09e0bc2787905e184218730e628c399170e60bc398390e62241a87309e3d4279190681141a8a309e3d42787906a0d41a83906a1ea9f80903a0240481d03a024278090120240e80703600c0480903a0240e80903a07430809012024048070120240480901200404809046024118090460240e80703600c0680901202c0480101206c4681b1de0681481a08610c518231820ac0b5d90120740481d0120bc0481d01208c0481d0001040481d0120240481d03a0240480901201c01809012074048090120240380901202404809002024048090ae024008090340fc0d8b90360ac0d8cc03228c118c105605aaa = true := by decide +kernel
theorem c24 : R 24 8 0x80100202c0080100a0440480103a0140080100826c0380101e0040080900600c01801012024018070020240080716602419807002024008030082640287500a0ac028540b812c028e291e05400801012014018050160140080901200c0380500202c0408b00e02c0508701202c0580701607c0480504602c0509700a02c0180b03202c00819016024058030282140a82a0e21540a05b0282540a8e2a2600c0e80303a00c2e80303a0140609212200c0e80101a0444580303a0040681b00600c0108f0060140180d0020440180101a00c068030042340080300200c0080300200c0080300200c0280500a01413801002040158101060441506f0a8160248111ce0440b65d0020c40080100202c00805046000468050020140680104a02c1380100a09c0081d00a09c0080504e004078050020141380103a0140080504e0040780b05202c1780b01602c1480b03e01413805046014138050182045083b0b20e83583408e0ec8f61b00200400801016004028230020340280100a0040080104e014008050460040e8270c20140080501a0040280100a0040284500203c028110160bc0580b01602c0282700a08c0080f03a0140207f0ea0ec1583b0aa0d45183b0560ec6083b0557bc008010020004580100a0040280100a03400869002004138050020141180100a0040280d00203c1384100a004028450020740284500204c098130260140881303e0140280101e0740281100a0303e88507612c1d0660ae0e41d82b0760b41d088c0a0140280b1660284380501608c0280d05222c058050160140980505202c0280b0460140e80b00a02c0280b00a02c0881303a02c0281300a02c058290160a40581f0160a40582301607c1780b0141e43a8350541942a8340aa0d4158351ce0d40b605012024048090120bc0481d0120240480900e014188090120bc0481d01207404809012024058090120740481d012024048090260140482f0461840482f0160bc1480905e0240582f0120bc0580b0862e42182a0c63342101108414c278c106a05b02 = true := by decide +kernel
theorem c32 : R 32 8 0x20240e80903a0241780903a0241180903a0040880903a0240480903a07404809012024008090120240e809012024048070120240480901201c048090120041980100206c1c81b07206c4081b07012c5182316205c0b5550120740481d0121140481d01208c178ed0120740282302218404823012024040a30120241182f0120bc048050520240480813e0240480901201c04809012024048070120240480504e0140280503c2840f82103e2041c88f05c124178b102e05b028010020040080500a0a4028010020740d8010020440280100a0040280100a06c0081d0160040280100a0040281b0020740580100a0440580503602c148050220140281b00a0441e90b07a2041c88f06a28c1e8b106205c18838b2e0746a81d03a0741109f0460740881d08a3140e82318a074088c503a1140e82303a06c0e84503a044148110220e41c8b71022dc1c04728e3449a89f090f24048090120240480901208c04823012024058090120242280903a0240482301207422861012024038090120741180901201c0480901202c0580908a0240e80703602c1480b0160e41c8cb10232c1c8731461cc1c8732660d4155970020040080100a014138050020140880100a06c0081d0020040880b002014008050020140d80103a0443080b026014008050020140d80103a02c0580b03207c02805022014088050460f48583d1020e44783408a0f4728310560c0285c300a0140583301606402823016014058050160140980505202c0e80503a02c0280b00a02c0280b08a0140e80b02602c0280b00a02c1780b03202c0580b03207c058290160e4858353260e44783502e0d4518352660d40b56b0020040081501200c0008f00200c0280d006004008010020440480900601c0080900201c028050120141180300203402801006014068030020340580901601c0080900200c0288d00a1c4020730082740a04d00a38aaa = true := by decide +kernel
theorem c40 : R 40 8 0x80300600c0180304a00c0e80100a0a40080300600c0c803006004018010060040680301e00c0180b0060040180101a00c0780b05200c0081100600c0781d01600c0080d0160a40080d002064180b9062128578370620e41a0170620b4120babde0140280b0d602c0280b046014118291da02c0280b0520140980505202c0280b0460140e80b00a02c0280b02602c1781303a02c0280b00a02c0580b02202c1480b05202c0e80b0520a40580b0502d4108352da1ec1b8340aa0d43d8352660d40b60500600c018030060640181d00201413801006004018030060640181d0060740580300200c008030060740181d01604c0080300200c00819046184018190020640880b0160040c80b0320040c80106242c1888107223c1883906814c188b104a05b0280300600c0180303200c0080504e0040180101a00c078030060640180301600c008030020340180f0321040180301604c008030020340180f0160640181900200c0c80303e0640580b0020640080d0621d41882a1521541883906a0ac1899104a0ab0d80500a02c2b80b00a02c0f80501a02c0280b00a04c028290160140581b00a03c058050160140580501609c0280f01604c058050160a41480b05202c0f80b05202c0581101607c0580a1660841a99214e0dc1a83906a05c1a03706a0b2e18010620041180104e0041080106209c1080103613c4180508a02c1080505e004188050621105c80101a0c41f8010020c40081b00206c0280100a00402811002034028310020640081b00206c0a80100a00402811002034020b70020640a0b50020c40283d0020c40283103220c008250620e40a80100a0c40a0b302a0d40082500a0c40283100a0c40283100a0c40883f00a0c4188172be004008010460041b8010720040d8041620140080415e00406805062000568010c6004118631a20040d801036014008050020140880101a0143183a1560040c80103608c6880103608c688530e60043180505e004118050220bc6880101a08c448530f60041c805076004318050620645b80104a06c4f8530020105485214e0143185214a014318050c6014188050620141881109a0141881113e6840481d0120240e81d012020518090120740080903a0240481d0120740481d03a18404809012024038090120240480900e0240482301208c048230120740381b0060340480900202c008010360e40d88103623c0d83809a28c118b104a05aec = true := by decide +kernel
theorem c48 : R 48 8 0x1c20441e0df07a0441e81107a0406d0d905209c1e81107a0445a83107a2d41e8b507a0f41e83d06e0841b88f0aa334b28910cc32c3384a6e2024048081ba0240480901208c0482308a3b40480900e17c04809012024048230120740480902436c0480903a1140480908a01c0480901201c0980908a0240e80703604c148070120dc108cb1561cc1b8730aa1cc1b8731203240b5ad0120240481d012074048090120242280901201c0180903a0240e809012024048090120006c80901207411861012074038af0120740481d08a0241180900e0240480900e04c038090360840d8ab04435c1188f0e63341189018e05ad68050083540280b03a0141880b00a02c0280b00a02c0280b0322d46480503a02c08805016014058b500a04c2280503a04c0981302602c0280b05e02c0e80b01602c0c81f01609c058370ea0d45583711e0d0338350aa0d44883a1116b40680d01834c068361a2034080cf022034088170183340684d01a224268470320340880d0220340884d0cc32c0686f032224068890761540684d0223440686019031c31895022134068990760640884d0742240884d0220fac080300600c0181901200c0e80b006004018030020640380301e00c0180301200c0380301202401807012024018070d600c0080300615c0180300031400821002204008360b8064008e491e00c0180304a00c0080500200c0083100603c0180303200c0e80303a004018010060040180303a00c0e80b006004018010060041180b0203086080104600c0c80301e0740580300206405801032004188210622041c88f0620e02d8a30622c412816c3600c01813006014050bf01200c0e8050160a4018050020640180501a02c0280900a08c0280b016014058290060140480900200c0480900200c0280500a09c0280500a0141380500a014050bd016084058801620dc05059016392cb = true := by decide +kernel
theorem c56 : R 56 8 0x40485e20a0040081304e02c1981301204c2280100604c0910300a024048090260140482f00604c0680901200c0981301602c0581302600c0580101a04c028270160287b8210a61c42987b0a4194291010a60b29480900600c0181300601c01809006074018030060007f807006024228030120740480901204c04809006004068030060040680700603c0181300200c0380b02600c01801042004258001fa0041c8520c600416529002004008001f60040281b0020940280100a0040080104e014008050360a48d80101e0140680100a0040280100a09c1380504e0040780504e0040982900203c0981302604c0281100a06c028041e61d41d84b0760d8528390760ac1d0390760b3028010220041180103604442801022044108010420040880509e0141080505e004088050220f41080101a044428010220040d81108e00400805002014008050220f07c80101a0140880101a0040d80103602c2a8010220140f8010360140883d06e0040681a1c83dc008050020140880101a014088001ea02c008050220287980b0760040c805022014088050220140880502204078805022040779a10120240481d03a0240480901201c010e30120240481d01207404809012024000e10120206e80901208c048070120241180905c3b0758090460240e80703600c068090120186a80701206c1081b15608c4782306e154668231203440b5c30120740481d012088740e70120740482305e3b40481d00a04400831012024048090460241182f0120bc0480700230c048090120240480900837c048090121140480900e0240480900e0140380903e0dc0f82103e2ac1b88f05e1541789019e05b0280700e01c0380700e01c0380101a06c0380700e01c0380700a0f40080303601c0e80700e01c0380500e00c0d80703a01c0380501600c0d80705e0140380303601c118190420642581f11e1546681f21a0440b81a1c95540180d01a22c0181d0060740181d00a0bc0083100208c0181d006034018021c600c008011860040180d0020340d80300600401801006004088030be00c0080300200c02803002014008010220dc088370222ac1b88f0aa33408891018332ec = true := by decide +kernel
theorem c64 : R 64 8 0x200c0680303a00c0e80303a0141780301a0041180303a0040681b00600c01803002004008030020340180d00600c0080300200c0081100617c0180100600401805006004028010020441b811042044258370721546681105a0340b5ad01200c0e80300600c0180700443c0180900607401803006000848070120240180903a00c0180d01200c0480820a004018070020108e11b00200c0180101a01c0180f0043ec018030020840084b0020e4001180e009c0082cb0200c0180100209c0080301a0008b115006004028270060040080d0060041280900044c0080100201402801006004348010120008580100841c018090120240080901204c00803002004008010084440282100a128588390081bc0282cb8600c0180301a00c068030060040080100600c0180d00600c0080300200c0080d00603c0180300a00c0080300603c0680b0060040180101a00c07805006004068050220040680101a0441081102e0441b8310720ac1581105a0340b5ad00e03c0788700e03c0380f01e01c0f80701e0040880304a00c0680701e01c0780700e03c0380f00c43c038030061a40180701e01c0380f00e01c0180700601c0380700201c0180706601c0180700201c0610d01a2140684b01a0d8568380d80940682cc620746a81d03a0741110b0460740880d03a3140e84518a074118c503a044628a908a0741181d0360342281d0220a40882308e0845b8471a20e0350231a20b4268488160340610901a0408381101a0440681901a0a40681101a034438c42043fc1385d022034148190220a4088101f2084338361560e0340210ce0b42684a76602404809012024048090460241180901202c028090120242280901208c0481d08a184048090162d4028090120241780903a024048070120240480715e02c1380908a0240e80b04e0a4038090aa1d46584b0e60e4398550e6154398910760aaf7 = true := by decide +kernel
theorem c72 : R 72 8 0x80304a00c0680507a00c0680102200c0680102200c0680301a034018030020040080300200c0180300a00c0080300200c0785100600401801006014018010060040081115a044528110962044082b0560443f80d02d5540185d00600c0681900202c0080300200c018030060640180d02a00c008030020089381424600c00831006004018010220541e13025e0040880304a0040880301a054018010060040082714a12c5582710209c0b82b1de09c3f82502d70c00827002034058102584ac0080d00a0441e8a9002034028110020340012900202c0081100a0441e80507a0040280100a0040280100a0040280024a02c0582901602c0280100a0140280500a0141e8ad07a2b4258ab1022041e82b07a1fc08816c0a0140281500a02c0280b0220140880b00a02c0280b00a014068110160140580504e0540a80b07a0541281502a02c0280b01602c058190160a405819016044058290220fc0580b15a3641a84b2462041a82b06a0ac1a87f0760aacb80f01e03c0712701e0309280d01e06c0782701e0340781b01e09c0780d01c4808f85d15e09c0d8ad1b21306584d096204408711de1343f37102a1440a1230160540581502202c088b515205405815016054058150260541e81301a054058150244840a82516a0540a8b502a0540a81502a0540a8b502a0640a81102a0440a81515a364388ab2465b49182b24605c9187f06a05ad680300600c1280301a00c018010160a40080300200c0180d0060340180302a04c008030020088f80104a0441f80304a0040880301a054128b50020c4018010060540a80102a0040082714a12c5582710209c4092305609c3f82502d6b40481d0120240e809012020898090120740381b00603c0481d0120740e86101202404809012024008110060240e80903a024118090460241180903a00c0780d0120240480900202404809002014008090362140d84b0460dc1188e0e40a41190d01a05b18 = true := by decide +kernel
theorem c80 : R 80 8 0x40480905e0240480903a0240482301207417861012024058090120240481d0460240480b00a0240480905e0242780901202c0480901201c0580905e0241780703e02c0880701613c6c84f0ea1141c84f0ea13c3a84f1d04d41559700200408801002014008050020140880100a06c0081d022184008010160040280100203411949002014008050220040281b00213c058010160040c80b03e02c1780500a0440281b00a0bc1e8d907a0dc108390ea1d41e8e902043408884bb200c0680303a00c0180d00600c0080300200c008030060640181d00a0bc0180d00208c0180d00600c0280300200c0080d04602c01801006004018050060140180100204456811042044108312161d45c8111d20340b55501202427809012024048090460240e809012054048090120240480905e0240e8090125240580909e13c0480909e0540484f0120240381501213c0481d00e07c0a8250221040381508a3641082108a0842287508a084228ba26605ad680901213c0481d012074048090120240480900202404823012074048090120240480900200c0484f0461840484f0020440484f01213c2780909e024008090120240384f00601c0084514a08410844272114858451721145d82502d6b40480909e0240e80903a02404809012024048010120240c80903a02404809012024048010060241780909e0241180909e0242780901213c0480109e06c0480900e00c21801002114ca82106e1105c8450421145c8452d60905d59701a0fc0686101a2140682104a0840683f0223dc088210221e40683f01a0309b81901a0440681101a0441f80d0820640613501a0440681021a0340b13304a0c41281107e0905d83d0320f4338191060441f81107d4fc0180d01a00c2e803002000948010060340080301a00c018050060040180100603c0181900606400811002044008110060340081100603c0684102a00c0080300200c0280300200c008010223640884b02212c138810e23bc0887f01a05aec = true := by decide +kernel
theorem c88 : R 88 8 0x20040680103a0041180101a02c0814628a004118050220bc3c80101a0140881f002000a18050020140080500201400805002014008050020143e80101602c1480b0160140582900a0140281100a0440281100a0f41083d15a084108210420f04183d1760440b65d0060340181d0060340180d0060940182f0020bc0014300208c0180d0060340180501a00c0080d0060040680301e00c018050060040180101a00c0780b0060040180101a00c0f805006014138030360040680101a0445681108e0c41c08006a0441661b00a0240280502a024048050020241780100a0440480500a00c0080300a034028010060040280100a00c0280b00a0140280300a01408805002034028050162b40585502a0e40507f0145040582c9a200c068030060740180d0044fc018010021f40080301a00c0780d00600c06803006004018010060040680301e0342080300601401801006144018010060040680303e014018050220141380101a0040681110a0442581106c2dc1c07a0620441680c1998c40380700e03c0780701e01c0780700e00c0180300e01c0780701e01c0380f00e01c0180700601c0381b00e03c0081100e03c0180d00e03c0380700201c0180700a01c0180700201c0682101a2b4068170183940c8390560ac0682cb5a02c048150a202c0a13d0120240580101208c0080b0220240580b00200c0580500a00c2880500602c0580b01602c1480b01602c0180b00a0440580101a02c058151583dc1b81416a0503c814276054b54fd00e01c0380700e07c2180708601c0780300a0a40180700e01c0f80703601c0780700e00c0380300e01c0d80701e01c0380b00e00c0380b02201c0f80301a01c0f80b05201c0181900e02c03825042094ca0f506e0940b8250720d0168250597bc0e86103a0bc3081d0461840e8110c20740e81d05e0741181d0220342784f0460740884f05e0bc0f8190360443c8d90f2084768391422843c92026e121e4 = true := by decide +kernel
theorem c96 : R 96 8 0x101a0341280d02054c0880d0220344581901a0a40681101a0344388b16a09418825022094458290320441488b022044458ad1b219c2398d1021642c8670fe1342440b002004008010160040280100a0040280d0020340080104e014008050460040280100a0341483f00203c0280100a0040e80d00a0040282708a02c0580b01602c1480101e0140280501a06c0282700a030a08750760ac1d85506a0e41d82b0760b41d82ac6202c0180500a0140280500a034028050144f4051222083740515101421c0514f0140091380500a02c1980a29e014058050160140580d09e1840280d0260141480b00a02c0280b00a02c0680501e02c0280b02602c0281304e0140780b0160bc1480b0160a40582905202c0580b03207c058290160309d82106a0588083706a1ec1a82b06a2741a816c8e00c0180300600c0180100a09c008030020640180f00600c0c80300602c018010060040680301e00c0180b0260040180101a00c0780b0320a40180102200c0181f03202c0580b0520640080d0020640c14d0604e4188801f835c18839068044188e504a05b238030060340181d0060740686100600c0080300200c0080d00600c018050060040180104600c0780303a00c1780105e0041180104600c1180301e0340a80300200c0080d0060140180500606c0080101a0446c81110a04410827072234468111d20340b6310060340181d0060940181d00a0bc0180d00208c0180d002034088030060340180300200c0080300200c0180300a00c008030020340180d0a200c0080300200c0280300a00c00801022084088a5022084108390ea2e40882d01a05ad6803006094018030060640181d00200c0080300200c018030060740180d02a00c008030004fc0181427a00c008310060040880308600411815078528a480104600c1280308613c0a80302a00c0080104e2941082104e0841382010a2e4138bb04a05b0d = true := by decide +kernel
theorem c104 : R 104 8 0x40580700600c0080100a01c0380100600c038050060140280d00e0140080d00e0140280300a0140080a2960289811c1da028b580a1860284b80a01cecc01803006064018010020040180f00200c0180301a004018010060040180500600401801006010b08030085a40180101a004081490204b88d0ea2cc594080c10200321080300600c1280300600c0e82f00201400803002064218030060640180300200c008030020340180f00600c0580300200c0080d00603c05151006004088030020340d80b00602c0882f0c200c0f80101a0040c8310420c40b11906e0c41c09407a0c41682502d9740580500600c0380300a0340280100601c038010060040380500e0140280500a0140280d00a01c051470144b08b0e90142fc0516301424c0500a73a00c0180303200c0280301a0040180100600c0115700200c0080300200c0080300200c0080300a010b080500a0040081028a040951141cc578ae810122040043f500e01c0180b03200c038030060040080100a000ac800252000898002b60285180011e000032530020040015900202c0082f00a08c1780100a0bc0080101a08c008002aa014008050020140080501a00407805002014008050020141380101e02c0582f01602c0281101607c0884100a0140281b0460140880501a0442083d0420f45611106c2f05083c0560f47481102da7c0180700601c018042ae01c0180104a01c0180300600c0080100600c018010005540014300054c0010b00827c0008d0000118c = true := by decide +kernel
theorem c112 : R 112 2 0x200c0680300600c0680d0060940180100056c0080301a0040681100600c06803006004018010060040681107e00c07803006014018010060040682301600c008030020640180f00a00c0281100606c0080d0020340882102212c088370620e04e0430220b406816ce600c0180303a034018030060040080100600c0780d00600c06803006004018010060040680301e00c018050060040180301e0742880300200c0080d00607c028030020340216d0020340080d022084088ad0220d8628381300fc0882d01a05af7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 8 0x1402784e83f15026c5483f1520fcc584c1321343383f0ce1304b094126634c5867116594648a91922a4548ad1b212c558811020ac159bf0fe3cc0b3b301a034060910182384680d02022c0880d0202240608701a134068890982140c80d0220340880d0221343308301a1bc0c88901a2241d08101a134088d101a1803f07d0c62540884d01a2641d8190221341d07b0221340883e0f20846b84a0a60e0140131ae0b32e8610c01dc308780ea1e4300720e2354448790c21e4308660de2203606b1a22245b8891ea3543306916e1e41b82128a2ac1b88f0aa334b18900ce059d9819032090328240c6064308300c20c40c8300be0642089503227c128d5032224188190620641883f0321bc1289f0322241a8950620641889f0321bc1a05d04816c1886704a27c1a8250601641a05706227c1889e0aa0848a8800a60d81301122a3930d8610c01402787809a1e43004b0c2224440490f21843c861106220238891a2184338891ea350220430ce19c1c90b28a2041c88e04a28cb18b102e059d98110201001f03d0220f43c8100760f40883d07e044458630c40e41e86307a1e40886107a0441e83f0221041a8630740dc318890760441d0350c61bc1a0330680c41a8350680bc1a02d07a19c1e87907a19c1e83e0561d48482a0521501302521238b0d8610c00881001f0c21e4308831162244401d0f22243c8611061847a8891a21800d8891ea3d00c0170ce1e00a8b928a0a8098cc02228cb18c1056059d98410800380600b0820f80483f0821bc370071061bc1f84107e1044c86e00a1bc1f86e0040044f89907e19c168bb1e61fc168911ca2c4718c11e6059d9 = true := by decide +kernel
theorem c8 : R 8 8 0x80700e01c2180700e03c0d80300a00c0380700e07c0380700e06c0380f00601c0180700e01c0381b00e03c0580700601c050cb00e00c0c807006034058101bc3740180d00e07c058070483041209c1181dc120630483681e01f04802ae180301e00c078030ba00c078050183606b80301e0040681111600c078030060086a80300a00c0680101a0440081100600c010d100200c0080300200c0080300200c0080300a0141380500a004008101a60405f8101342283a06009a0401d8100118140789b01e03c0781f01e0306880d01e07c4380f04e21c0780d10e03c0d80f04e03c0680f05207c0c81f04e0685e0b109833c2608513c1201c01d098019e48010020040080b0020140080501a004068050020040082700a0040281b0020140680101e09c208050020140080101e0340280101602c0281101607c0580b00a0140282700a0685d0af0742641d08106811c1d0370743341d004b2e0140280b066028658050160140580d00a0341488b0160140980505202c0280b00a02c0680501e02c0280b00a02c0980b02204c0780b00a02c0f82901602c1480b01602c1480b0342d0548341281f8368340ba0d0198341920d0015ad00e01c0380700e07c0380f00e01c0180504e00c0380700e07c0380f00e03c0380701601c0180700e03c0380f00e01c0581300601c0181f01a1040381f01607c1480303201c0580b04829c120920f81ac120c704816c1a031048002d680d07e0343080c18a030618241820341f8111ee0405f8110f20341f80d0182f40c80d0220340880d0220fc068410320305d80d022034080b90182d85a8250620940883f0482cc1e81907a19c0c8830220fc0883f1522b03c8360aa0e0150151520b30d8610c02c46a8610f21843c8611521846286015e1843c8601582a8540a71da314540a51ee3dcb48c91062a4b38d90420841090b0ea2e4b38ba146059d9 = true := by decide +kernel
theorem c16 : R 16 2 0x80701e01c0380f01e01c218070060086a80300e03c0380701e01c0780701e03c2080700e00c0380300e01c0380100e00c0380703601c0d80301a00c0680301a01c0780b00e00c0380100e0306280c1420304880c1c609028040046030075d900e03c0380f00e07c0380f0020440380f0060340380f00e01c0380f01e01c0380300600c0380700e03c0380700601c0180700e01c0080700601c1980700601c00807018384060c301827c0608e0c81381f021018032aa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 0x8410800881001f0820f80e83f0821bc3701b1061bc1f84107e1044c86e0321bc2684002c0544f8990ce208090111e40380600a010018020031e4001d9 = true := by decide +kernel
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
theorem c0 : R 0 4 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk book p10u2d7 p10u2d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem c0 : R 0 8 0x8ce02c004670160000000b00002c0000b = true := by decide +kernel
theorem c8 : R 8 8 0x24980b92602e3380b = true := by decide +kernel
theorem c16 : R 16 8 0x4320170c80001600402c0080b00402c0100b00202c0080b = true := by decide +kernel
theorem c24 : R 24 8 0x215c3202c00000000 = true := by decide +kernel
theorem c32 : R 32 8 0x4320060580180b86402e3380b00000000000 = true := by decide +kernel
theorem c40 : R 40 8 0x10c805c32016000000000000000180b = true := by decide +kernel
theorem c48 : R 48 8 0x180b87602e1900b = true := by decide +kernel
theorem c56 : R 56 8 0x24980b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 8 0x602e1780302c00c05802016004010160040000b00101600400016 = true := by decide +kernel
theorem c8 : R 8 8 0x400700c0861780502d0c80580401601405c3200919e1902c00802e1780b = true := by decide +kernel
theorem c16 : R 16 8 0x85e01c0b00900d19e1782c8650bc0b00a01602a178090420123c01601002c0380b = true := by decide +kernel
theorem c24 : R 24 8 0x1c02c0700c0160840680b0180340b00c01602c0580a0110ee3382c = true := by decide +kernel
theorem c32 : R 32 8 0x85e02e1780e02c03c0681685e0300b42f0160580000f0170bc07816 = true := by decide +kernel
theorem c40 : R 40 8 0x3005c0001604c0580002602c0981202d0060001104204408016 = true := by decide +kernel
theorem c48 : R 48 8 0x119c0b8168ce0040b02102c0000b01302a0580ac2f02408408c040280840a42f0200840900b = true := by decide +kernel
theorem c56 : R 56 8 0x1a0160640d01603202c0c00b03002c0b00b02e02c0b80b = true := by decide +kernel
theorem c64 : R 64 8 0x3c02c0d81003201c0e83703802e0041902d0661d81b04200000000 = true := by decide +kernel
theorem c72 : R 72 8 0x23044058060210400840e80d0400840f80b03e0700b0120160000f00b = true := by decide +kernel
theorem c80 : R 80 8 0x4802c1180b04402c13c190360941602704c0580f00b01001c0b0250340901082c = true := by decide +kernel
theorem c88 : R 88 8 0x1686a0581480b05202e3382804e0841402602d0ec12816 = true := by decide +kernel
theorem c96 : R 96 8 0xa805c358bc0580002b0160a81581605402c00000 = true := by decide +kernel
theorem c104 : R 104 8 0x21d82e02d0c805c2f0171780582d0160b00582b0160b416016 = true := by decide +kernel
theorem c112 : R 112 8 0xc8130160620b8060218650040b43206205a1a81702d19c180168760bc0b4190600b81782c = true := by decide +kernel
theorem c120 : R 120 8 0x20160cc05828064058188330640841800b0660bc06821 = true := by decide +kernel
theorem c128 : R 128 8 0xa85e0581d03905e0e01b83785e0dc1b02106803c1b0210000d4058350170be17c2f05d0bc1a042 = true := by decide +kernel
theorem c136 : R 136 8 0x10bc1d81607402c1d80b07002e1783a02d0bc1c81606002c1a80b = true := by decide +kernel
theorem c144 : R 144 8 0x8650c80b0000000000000007802c1e00b = true := by decide +kernel
theorem c152 : R 152 8 0x3d0170bc1e81685e0700b0310370ae1782c05602e17c2f02c0a805800 = true := by decide +kernel
theorem c160 : R 160 8 0xf80583f07c05a1783f02c03c1f01685e07c0b42f0160d40f01606807619021 = true := by decide +kernel
theorem c168 : R 168 8 0xe01243b8ce0b21782d02d0bc1601606402c1b82102c0d81043b0420001f80b = true := by decide +kernel
theorem c176 : R 176 8 0x85e0c40b01501701005c0102805a00c018020841e0298640841380b06609407821 = true := by decide +kernel
theorem c184 : R 184 8 0x85e02e17c018030ac1600d0160300580006602c1900b = true := by decide +kernel
theorem c192 : R 192 4 0x10bc0580f0160000780b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (cs c192))))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 8 0x580005a0c80b00700201c020080dc0242f0051f20cc2b86b0d42c00180000c1080300100e0000206e0060140080100601c0009a00400016 = true := by decide +kernel
theorem c8 : R 8 8 0x901700005c3b01700a024040420200380604300201c320100b20080500e0860243280801403037 = true := by decide +kernel
theorem c16 : R 16 8 0x20243280802c070378760340b4018020580480c02d0020040004300200016801002004008030100584d8090ee020098090ec0504d = true := by decide +kernel
theorem c24 : R 24 8 0x10020040380100200c040220420000f0f30020081680202e0040002d002000160010080580d01802a1a82c = true := by decide +kernel
theorem c32 : R 32 8 0x3202c0a8120150ae7e837808052020118090bc0c04d8090ca020108090000b84d02603c0c0178560582143b02a05a00c0180300602401802052190130dc02409016 = true := by decide +kernel
theorem c40 : R 40 8 0x40180300601c01864086008200c70020001f04300005c020160780581e0340640e82c801006004018080680e40003618c0d00b = true := by decide +kernel
theorem c48 : R 48 8 0x4407e1a8218090ca0201e04c0dc130240470be1781d08501010c040380941b82003609012c1906f012194040340901bc048650100c82306f00411016 = true := by decide +kernel
theorem c56 : R 56 8 0x1600b8000ac14c00801002014018011c03702b05405a00400053002004018080a02c40080205a0000b80002e1940380100013837 = true := by decide +kernel
theorem c64 : R 64 8 0xba0001680002c1740002d00016c0080100a00c0009b00200016801002004018080682102d0540581600b = true := by decide +kernel
theorem c72 : R 72 8 0x100005c0089300010c2b80205a0080b0540c00b4498570001081a05e0580d00b = true := by decide +kernel
theorem c80 : R 80 8 0x1a4328080aa02400066136004008040a6024018000ca00c000dc0ca194040512260003109b0120c8168330000b42b80205a0000b85117a01021 = true := by decide +kernel
theorem c88 : R 88 8 0x20040002c0ce2c83004e0b22c82f0480860080b05d0120002105b0101a021059012000210570101a021 = true := by decide +kernel
theorem c96 : R 96 8 0x8010040b03707005a0040402d0ac1bc0004300215c0080100200400800162158360020841b00006a0860000b = true := by decide +kernel
theorem c104 : R 104 8 0x100200c018000f41fc0007c1620000b801002004018000f4214010760f01083b80005a000360740841d0390700d61a83706f0041c821 = true := by decide +kernel
theorem c112 : R 112 8 0x7805819017002004008010060240509b0060084204300005c0108205a0040102d00020016 = true := by decide +kernel
theorem c120 : R 120 8 0x8001240b0430500f600404090040238460c7000084000420020001902d00200400803010228428050163e40005900a01402803000224018010f82186e = true := by decide +kernel
theorem c128 : R 128 8 0x11020144108588020fe0040409015c290500c61582a84f0421500e83e0a611c250460a41442804f01e1382689a8010000f021801002014028010060004c0b01302284b0420a825016 = true := by decide +kernel
theorem c136 : R 136 8 0x2f80b0c017c0b0368330002e82c8001780b0490bc0582e81d0800d4180120b80301e05b0dc16a0140280300200c008030021a0430b10002a09a0b416429821 = true := by decide +kernel
theorem c144 : R 144 8 0x20006502d002004018030003106480018c31c00017002004008010060006209b006008610420700582f0360583000b = true := by decide +kernel
theorem c152 : R 152 8 0x400805002014008051843306c80500a0140211e1b0324040d20b03586a0d0084318670d21a0160660c50103382c80b3fa014028000de15400805002014dc0cd00a004020dd00200816 = true := by decide +kernel
theorem c160 : R 160 8 0x4018030fa00c0180300600c01803006004000de26a0040102d0d61a816877010370218321b4374190590ee0206d0430be0140004219403816 = true := by decide +kernel
theorem c168 : R 168 8 0x7b0b30020007706e1e83801b0f21d83c07709a1d03781a0ec0b20140002d002004008010083ac018001d200c000f30641bc010e60b200c0186900600c0380300600872803000378718021c05847c80300e0082c = true := by decide +kernel
theorem c176 : R 176 8 0x2194058050ca1906f1050c8408800dd00c3f8168061f80b4000061f41087d0e607c1c00206f0020040080100a00c008030003a07c0f70003d09a0e41e40b07c0e20703c02c = true := by decide +kernel
theorem c184 : R 184 8 0x9385e248398398b20544880d1201ba00c018070061908e80222c2c43211a23c108728022241081486421c1088e80b00846c030e22084608810c1b845c2f1141c0448818b22004408710c04c4288413500441816 = true := by decide +kernel
theorem c192 : R 192 8 0x1080b8b20800b0960171644b01680224c0b40112a05a0089402c20c4a016 = true := by decide +kernel
theorem c200 : R 200 8 0x80920c3209b059006194321340b031899136268164049061884c82c8062600b43585f0d61782c8770020289705906617c1985f0bc4b842 = true := by decide +kernel
theorem c208 : R 208 8 0x21940113e278164048650102289d06e1d4224008030120cc0209a1d021c198642701bc040cd0120248980b0be024040c61fc214350421f820c3504219404016 = true := by decide +kernel
theorem c216 : R 216 8 0x19c590942881640180005a19401801000510371061261a82180820a020481420dc408471430641609c0630bc4c8800ec1b43384602e2785043511f00600c018030044f842 = true := by decide +kernel
theorem c224 : R 224 8 0x803004548210442a60c82180100201c018022a053c0014c18e00c328022a052837802086008a71480dc100a6832294520378090ca0204c1460dc5189d85f0bc25837 = true := by decide +kernel
theorem c232 : R 232 8 0x1622243c8538320dc44052143064160870a20600bc3506e2c04b89b10c1e0370690a02bc55c3586a2104d06815c2b4160ac85e1de24c198330ae0cc190c62142702415706455042108134500258322aa0c84d = true := by decide +kernel
theorem c240 : R 240 8 0xf8160108b00590103640480901634c048081620208c80815e0242f15e13600404808086024328081ac570378090ca0206a15a0dc3dc01805008560370f4150588201382c05604d = true := by decide +kernel
theorem c248 : R 248 8 0x22c86014a0844b05f148084000940bd0d41087d0ba0e81100406e2442e4351640b04805b1650d61a83780016858821 = true := by decide +kernel
theorem c256 : R 256 8 0x201400801002004008010000b86380500600400805002004008012c2004008030000b0a580500200c008050021dc04801002000798050020040080100e0240001c18c0040280901200400809002004b0809010050848090021d8211301861a821 = true := by decide +kernel
theorem c264 : R 264 8 0x100005c0480809810c02803002004008090101285880500200400807012000240b100a00c008010020202309b002008168030020040080119e0040080018e014048070020040080900e024008012c00c08f = true := by decide +kernel
theorem c272 : R 272 8 0x2d2004008002ce004008010001886e8bc02e00c0180300601c01803006024000dd0ec05c0080700010c040170020201680100602021 = true := by decide +kernel
theorem c280 : R 280 8 0x40080005a01400805002004028cf012004000dd012008168160d2080b6839058210b6801012004008010060040080100019884801006020b58020de00c0b0650405a40b82c13600c0180325e4c0b59122ce0b063 = true := by decide +kernel
theorem c288 : R 288 8 0x10ee124100eb0921641609b0ee120748202de1241609b00600c0180700600c018030120006e8080e80b03801600200c018760860200b = true := by decide +kernel
theorem c296 : R 296 8 0x4240f90405cc1c84810a020ba16e2e600c010f41343c80b175006008218002e600c00801002004008090103c079809012020b88090120240480818c5c4048081dc1640016f00200400801002004038090003b084 = true := by decide +kernel
theorem c304 : R 304 8 0x5e00b17602c0f80b0382f00b01b1762f01081a17605a024030fa0860100b = true := by decide +kernel
theorem c312 : R 312 8 0x100a0040280100201467809002004000f300059c008002f81bc0280100a0040280100e00c0080100050084805002004008010020009d0b10ee00c0180126200497833226000bd801058478b7805002000bd80500e024021381ba014008070020040008500600c0480100e01042 = true := by decide +kernel
theorem c320 : R 320 8 0x404801012020bf06e2e2024048082b01bc028050060040280500e194000c700805c0280028c10c0280100a0040080519e024008010020008416b0ee0240017c0de014008010020040080100050863 = true := by decide +kernel
theorem c328 : R 328 8 0x410ac604190590105881617500600c010582e60140080100a014048082c0318c001700a0040080100200400801002580af0f300a00402801002000ab09b00a00c0280100a01400809002004008010005509a = true := by decide +kernel
theorem c336 : R 336 8 0x80618c28320b20040018608600400184086024031820841143502d00a00c0280100a01400809002004008002c847c0001608460016 = true := by decide +kernel
theorem c344 : R 344 4 0x4c43502c08a1a8168650106182104301061021 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (appendSafe (cs c112) (cs c120)))) (appendSafe (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))) (appendSafe (cs c152) (appendSafe (cs c160) (cs c168)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (appendSafe (cs c200) (cs c208)))) (appendSafe (appendSafe (cs c216) (appendSafe (cs c224) (cs c232))) (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))))) (appendSafe (appendSafe (appendSafe (cs c264) (cs c272)) (appendSafe (cs c280) (appendSafe (cs c288) (cs c296)))) (appendSafe (appendSafe (cs c304) (appendSafe (cs c312) (cs c320))) (appendSafe (cs c328) (appendSafe (cs c336) (cs c344)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 8 0x224c018010a01640380700e01c0380712600c018070060142887d006018b089300e15c0005912600c0080700a0140380702a0540180502a0140a8062c224c0002d12600c008150620140280700e0540a80300a0540314b00e01c0a80700e01c0380700e00c0d80700e0540114b0060045980100a01042 = true := by decide +kernel
theorem c8 : R 8 8 0x20040180100201c0281b0060040380100e004031350023c40280300a00c1909b00200400803002004028eb0060040080100200c008050060cc0080037201c0280700a01c1908500201c0180100201c0281b00e00c0080100201c0080500e0cc008063720000380500600400801002010018010020540280300a01c0218c00c004008050060080209b00000c0000100201400805002014008050020140080f00a004078050020540081502a0540a8050620140280500a01176 = true := by decide +kernel
theorem c16 : R 16 8 0xf002000090590120cc0400f0100440080616003c00801006014018050120540a80302a0140a803002010bb80700a004038320dc01c038010160080508500e014028560b2014038050021580608401600c0087600a01c008510fa00c0380700a00c0183300a004078570660142b8170062cc028010a00214a = true := by decide +kernel
theorem c24 : R 24 8 0x10120cc0401d0001b80e8150020040a83100a00c0280902a0540080426a0080d80506600c0108403600c0a8150120140381500e0540280221200c0180300601c04801006054000dd006014048080301b80c01508e0100980301200c0101002c3cc038330040502c = true := by decide +kernel
theorem c32 : R 32 8 0x4048010460040080100200c008690020240084700201011803012004048010120201780100600400801000aac0480901208c04809012004048050120240480300052c2b8320580a82c01e0380a40280004c2140080106200c0002404600c02801002014188030020040080100a00402801006021088090ae0200f8080400684d81500a014008030ae0184d01f00a0040a8050120540181500a0540080501a050a5 = true := by decide +kernel
theorem c40 : R 40 8 0x100e01c038070020240380700e0181d80706601c0114b0060081980700600c0180701200c018000720040180100637c018003720501b80206a0501908500600c0180300600c0180303200c0380100601c0080300200c021a300600c018030060640180300200c0180300200c008022c202016808052024000210020c8180dd0100ac0402701200c0080100200c010f30120042b80804a02404809006004018010060089a = true := by decide +kernel
theorem c48 : R 48 8 0x80300600c0180900600c0004408601c0180700603c2b8322ee0040080300e004008030120102003f006004018010180780e8003460501e81502a00c0a80102a0006380102a004008030120040081502a000798080760201c8090060040080100600c0010901215c0403701200c008010060086e8090060201a809012004010b100a0040403301200842 = true := by decide +kernel
theorem c56 : R 56 8 0x100600c0a80300601c048030020340180100600c0a8002c200c018140b200c0180300e024018030020102e05300200c0080318e000e78140ba0082d8140b2054000b00ac154000520a20082781502a0540581502a004048150285dc0180302a00c018070120040180302a0008480808a0202080900202010801166010261090120041180100201c0080300010c0080900208c0080407e00c0480100202411809012020250490022cc008010020340080008ccbc048330100f4048090120040180500200084 = true := by decide +kernel
theorem c64 : R 64 8 0x6d000190318010ee024328080a81a87980900208c0080300200c0005f0020240082300201029803012004048090120203206900215c00801002004000665ae2f032817012194040501362f0318170121940404e13601c0381500e01c0380700e01c0180f00e01c0a80229601c0380700e0040380700e01c000600be01c638022960103080300a01401085002194328020be1940386502a02c0281500a0040281502a050c6 = true := by decide +kernel
theorem c72 : R 72 8 0x20540a8010001d400085066008398000b01cc0080102a0c40280300a00c0381502a004028150045842b8070060103880300426c04061010174048030120040080100600c008320dc52c0480301016c0480917a004008030083cc02801010164048021081b40486501015837 = true := by decide +kernel
theorem c80 : R 80 8 0x2540008a0ea0140409318c240460851bc0708f81411a0540005811c2340a08b0081bc0080011200c0008610a00c02801002014188030020040080100020c008050020140080500200c048145282003f81500a0540280902a0540a81500a054021350001f40007a0f20040280100a0c4008050020140a8050020140080104a13c0a8151c20540a8150020140280500a014023030281dc0a8030001bc028090020102c = true := by decide +kernel
theorem c88 : R 88 8 0x42b8090001085080500a40c238001082804f8090081640280b0020102c81502a0040009f0002104a80100a0004e09a10826402803000160410970002182c = true := by decide +kernel
theorem c96 : R 96 8 0x20248309f000164198030060541280500600c0080700e0540a81500c52c198150160cc190a50d66dc2b8330d20cc1911e14e004040a90001b8530a41460002c09b00a0140180214a00c030b0146004008150620140180501200c0a81502a00c008042c20040480100205037 = true := by decide +kernel
theorem c104 : R 104 8 0x202404809046024048090020240480909e0140480901202404809006004041e416a15c040830120240080415e004010f216602040809012000420b30660203f809256014000b1002000580ad002004008050060240480109e0040207d01202404809012024018011c20011e0b10ae0203d8090120242a8050042bc0280223e004000ad002004008030021a40080900211c008040f200c04855012004048081560140180100200400295012004198080ee024018030060006e = true := by decide +kernel
theorem c112 : R 112 8 0x8090ae020488090001940080218e014198041720083780816e0040408f012024000b10120041980811a024008010003185b83301022c8980100826c00809012004110b5002004028030120240081d002010448090120240480901200c0080047a0240085701021c0480901200c0080300200c0113501200411801002004018010d20040480108e00402085006024008090020240406500200c008010020014a = true := by decide +kernel
theorem c120 : R 120 8 0x200c0180300600c0180700601401803002034018010060540080234601c028030060c83780101224c020a813a00401803004374048330102640480300426c040af0d60204b809012004028000e02f0840a612a24c198000de02050809012024898150be0240480901208c048050105840486b01024c7d0650082e858 = true := by decide +kernel
theorem c128 : R 128 8 0x809012024048070120140480901200c00108192018680ce0b0320668081960003780100031c00801006004000c900200c0080100200400807000630628050020140280b00601400805062004020c700a00402805008008dc0c4186000600000de004008310042fc01805002014018010020040080100a014008030106e40180301200c0380301200c01803006004028090060040680900e0240a80100605108 = true := by decide +kernel
theorem c136 : R 136 8 0x200c0180300e0083a8010083806f8030004240080301a004018001b836c008030020040080100201402803002050dc0d70020006c0581ae0040080300a00c0280902a0540181500a054018010085dc010c50103540406e1a834066800186024018321a431c040ce19430404803012004018030003cc048010ae0205f80901200c0080100600884 = true := by decide +kernel
theorem c144 : R 144 8 0x2004000ed0020140080500201400805002014008050020041284f02a0540a81500a0040280500a01402804556004018001e43c400803002014028050060040a80500a00c0087d0286e0770901d81502c8010020c4008001d60040280100a0c40080100200400803012028d180300600c018010020040180100600c018050060040180301e0740a80300200c0080300a00c008050020015580300600c0180300600c0180300600c038080ee00c0080300200c0a0e900200c0080244e00c0680300600c00801002034018010060340180300a00c0080300603c0e0e61ca004018010060140180100a004002ed00a00c0080100a01401803002020718030060140180100a000c6 = true := by decide +kernel
theorem c152 : R 152 8 0x4018030060540a80300600c0380900a00c0180104a00c0080302a004001cf000418828010020141880100a00400801002014028010060002b1a30020007780100a0040280100a0040280100a004028010020941881502a0540a8050020140280500a014022aa20e0007b8010001402a09b002000828010020107a80100a0040080100201402801006020811a21e4244008010060003d8301ba014008050060140408d0041681e03500a0040a1000b814c0a8030020014a8001e2000488000f201400805002014000db00a0040280100a0040084908c2307f0fc1f43e40280100a0140280500a011818010020c4008001ec3d4008050020040080100a01400803010138d1 = true := by decide +kernel
theorem c160 : R 160 8 0x100600c0180300600c0180300601c040990020040212700200c0080237200c0180218a0040380300600c0180301a01c018ea12a0040211a22600c001e4120490498042441bc02801002014028010020209011f00a01402805008470b011b006004008040a838400802186004028081fc21842802232014188030020004b8c7000100148050083608b1145ae000898010081540280101a014008050003788880100a00402801002034111001fa0008710d0020108580407e0140280500a0108434500600c0180300600c0180701200c0180d0060140180100637c0180037200c0180303200c008001d60040180100600c018050060040180301e0740a80300200c0080300a00c008050020016b = true := by decide +kernel
theorem c168 : R 168 8 0x26a0109580b00a02c0080900a0040280100047c028042660140280500201094805016014058050160140080508c4dc0280100a0140280447a0109a13300a004028050220140a80b0160040280100a6e40a805002010e78050060040080500a02c0180b00602c0080826200c018050060040280039e00c0180300601c0109f0020109712d0060008f801006034008030004a89480100600400801002004028050060040a1b900600c0680300600c0a8030060340181500600c00825006004018030060040380300600c0125300e03c0380700e03c038eb00e00c0187d00601c0780700e03c0380700200c0180700e01c000c700e00c0680613601c01807002019a2 = true := by decide +kernel
theorem c176 : R 176 8 0x83301200c01805002004008030060041914a23e00400801006004018010d2004048010460140080500201400803010510a48010ae00400801002000a329500215c0480500200c018010060040180221200400801002004018010d20040480108e014008050020140080301051400803002004008004a601c028030060c83780100200400811006004018013d8284028010145089f80100a00c02801000790a112f00a0044b805012014028010020100914026a0140213f00a004028010084b40289700a02c0280b00a0040282226c4f40213b00a014028050084e13f = true := by decide +kernel
theorem c184 : R 184 8 0x15900054043809002024018010060040180223e004008002ae00400801006000a78010020040080410a024008050020140415b00200c008010020013f801000560ab801006004018010020040080502a01402803002054001b900e01c7580700e01c0380700e01c0380700e0386480214a00c001542a6018f280300e03c0180300e008a814f00601c018030fa00c018030060040080300600c018010020512980300600c0180300601c040a30020040205c0a6004018010046340080106200c0008610a00c0080506200c008010020040080500a004018090287ec01801002004008010045340180500600400803012028b0 = true := by decide +kernel
theorem c192 : R 192 8 0x10ae0540580100600c038570045440080300e0040180706601c018330061a83005f00c89c0186900600c128190ae00c348010d200c00803006008a78010060040180100600401801006004018322e05bc198570020018c80700e01c0380700e01c0380700e01c0380700e0cc0380300c5b4031b900e03c0380701e03c0380700200c0180f00e01c0380f00e01c0180700601c0380700201c018070645ac018070020197680300600c0680900600c0a8070060240180300600c0081501200c0082501201c0480300600c0a26900600c018030060040180300600c0680700429c008042d05940180100c018f21682a81740080219a0040080100600c000042cc4d4008010005940080300200c0015300200400801008148b1801012004028082b45840015f0020040080100057160 = true := by decide +kernel
theorem c200 : R 200 8 0x8030061a4018030060143b8010060040180300600c0182500600432801006004018030c864c011904fe01c0380700e01c03833006000c317d00c4241980030810c2b18f0d6000c606f00200400803002004018010061a8c5801002000c414a30e054051850060043215500e004018061a2008b88570d060c0386b36e0082202d000600bf2530045f40180304a060bd86500200c0780100600c0115300200c00803002008bc80300200c008030d45bc011762ea00c000430005c9a280700e01c0380700e01c0380700e03c0383300e008a5 = true := by decide +kernel
theorem c208 : R 208 8 0x1002004008230020040080100241c0080425200c0280100a004028003320040180100200400253012024048230120240080900a024048090060040414b00e01c0380700e01c038330060003005f00c47c0a807006014038650060085880700600c0180300e01c2b80700600c0510900e01c0380700e01c0380700e01c1980232e0189a80700e01c0380700e01c0380706600c018010661a4018062ee0cc0280300a1dc0a807006004328030046508f = true := by decide +kernel
theorem c216 : R 216 8 0x40416d0103a40480901200c0180300e0c8d211f012004198081ce0240180300031c0416b0103940480901200c018070646888480901202405809012004048090120240080623e024008050104c40480900601c018030004240490625e00caa80100200c000143403cc0080100208c01801002004838010084b40195500201400805000660cf80033a00400801002000cd27f0124189580500200c008030020086e = true := by decide +kernel
theorem c224 : R 224 8 0x20240480901208c048050020240280901202401801010584048090120209a8090120240480905e0545e8090120240480900a02404809046024002270120241180901202404809012010998010120242a8090120240480104a30c0480834e024048050020240480500a014043030120240482300a024028090120240180101047c0480901208c04809002024028090120240180101052c048570103bc048080da008588090ae0207680900018c0080218e0040080100200c008010083ac0480901200c04815006000bb = true := by decide +kernel
theorem c232 : R 232 8 0x20242b8081f2024048010042c40180300600c3480300600c238030046c40180300200400803002004018010046b90880900215c040f701202404801002008318010044d4048010460040080100600434801012004238010083d401809002024008090006b4008030020040080052a024048090120240480901201c0180104a0240480904601404809012024048090060040423d0120240480900e00c0480901208c028090120240480901200c001a22b03cc0280901202c2b801006004010f300200400157002004020f100601400805002014041ab006004341a900200c008010020011e = true := by decide +kernel
theorem c240 : R 240 8 0x80900208c0480100a014018010d20240480108e00402105012024048090120240180038600c002683862f0d68170ee024328082047006e80815e1ac041010120240480100a014001ba37c4d42b8030086f40080100a008dd0c700e00c0180306201c0180f00e00c0080100200c0080300a03403801006004031fb0105c4040ff012004048bd002004018050646e09a80835069c2f0ab00a190cc16f06e020ad8462884d87e8010122f4048fb012020db8050ac124021af00a010da1b25ae024008330103ec04809000124008050020008f = true := by decide +kernel
theorem c248 : R 248 8 0x10107b8f6837006010c919e2ea0dc0416108c5209e10d0020245e8090120245e1b700a158f580500a014191dc3b0b58f419d08e0009d809000798f28003ac3c8f18030ee018af8031e27bc0180100a0140280300a15c0281700615c0281700615c2b8b3124751341e00d4640cd1722b85189c1083bc6d0df1b23b8768ec8923ac750231d23a2140fd80700e01c0380700e01c0380700c2e401803008738e580300c6340006100073c0180700600c018010ac730848030020340080300017c038030020340080439600c01801002004008010ac720e380100200400800388a540480100215c04107012024048080da00884 = true := by decide +kernel
theorem c256 : R 256 8 0x404809012020a18090120240480902a34c0480904602404801012024048090120240301847a020c18082320240080917a0040080300a0c8fc134300458dc1f90a2140421f60d4650d017e2cc528a01141a42f0261f40623e00b0083e63e0d1801002000b2801002010898023e20040280900a024018010060002f1a83de000f1801002004008003c0a5404809046024048090120240480427e004048090120240e823012024008251a6020d38090107b4048043d20241180900a024028086887c0bc163000444048010ac778638082ee020878090120240004a09201402801064768a5 = true := by decide +kernel
theorem c264 : R 264 8 0x101065c0412701200c0480300600c0383240047c0418f010494048000d2004010c63184885d066398030428090d6020908091f6010e41fe18e020c580823e0247d80438c7f06380100a010fd058310470ff1fc3f4710421682360206a8000c2004018000147d879 = true := by decide +kernel
theorem c272 : R 272 8 0x40380f00e01c0380700e0040180300e01c0780700e03c0380301e01c0180700600c0180700a014018070020196080302a0502180903a024048090120240480900200c0481d0120240e8090120740480901201c0780900e00c0380900a014008085ae01c0180300e00c0780300e00c0380300e00c028022960040080100600c008010020040380500a0008f80b00a0140180300a03402805008374048010ae020a680901200c0180300600884809012024048010120240280300202079 = true := by decide +kernel
theorem c280 : R 280 8 0x40180300600c0182100601c018510060040380500452c0a80300e0040183210a01c0380700e01c038070ae00c0380700e01c0380700e0041980300e0cc011e500a01c0080100c1bc0280300615c0280b01600c0280d0020140080500a004018010060040280100a0140280447a0142b80501602c0180500a0140080300200c008050020140280434600c018030060140681900200c0080d00600c0183100a00c0080300200c0080100200c0080300a014028050020016b89300a0140a8030020084d = true := by decide +kernel
theorem c288 : R 288 8 0x81500601c00803064214018330060cc1906f0020240080300202c368090120040080904600c008070020040080100600401805002014008310020040080058201401803002024028010020506395f00200c028150020084d8330060543481500201c0a8150283740180700200c0280b02201c0380100a00c0280303e00c028050060040080500a0140280501a0140280100a0016080300600c0180300a0841080300e00c6380100e010a5 = true := by decide +kernel
theorem c296 : R 296 8 0x80500a02c3580b00a02c0280b00a014028010d60040280500a0140280500a010fd8010020040081100200c0080904600c0280500a0040280100600405801006004008010008f4008010020040580100a00402801002004008010060040080300a00402801002004002270020240080101600404801012004008010020040180100600402801002004001fb00600c0e8030060040080100600c0781d00600c0280300200c0080301e02c018010060040180500601401801000b5c04803002014358050020040083300a0c884801002024008230020143580500201400803002004008030020343520300a15c008010020040026900a57c0280100a0140080500a0140280300a01402805002038c6 = true := by decide +kernel
theorem c304 : R 304 8 0x202c0480501200402809012014048050088140280501201404805046024040303f601400801002004008050420140b02f06e0110480502e014f818d00600c0180300600c0180300200436801092004238050920042c80127873c0080101202400809006024008010020040380100e0040380101e00c03801006001088050060010305900a01c018010020040080300a084028160420dc0220500a2c40281637201c0380700e01c0380300200c0380700e06c0380700a01c0180700e01c0281500601c0283100e00c0680700a0196b80500a02c1080b00a02c0280b00a014028004060040280500a0140280500a010fd = true := by decide +kernel
theorem c312 : R 312 8 0x805006024008010020040080300a084028160960dc0221100a05c028b039e01400801002004008050420140b04906e0110780513a0140b18d0160240080500e004008050120240080300a02402857006014022110120140220f00a0140080501a01402804418119768090120241780901208c0480901216c038010120241180901202404807012024118090120241980900a024118050088298180300600c018010020940080d006004018030060340280300200c0080300a05400831006004018050620140280500200406319016024048030060140480300e0240080700a0240280100e014028070120040180503489c0580900a02404809002024028090160140380b01e01c04803016168dc80100600c0080300e0040320700a01c00801002008a5 = true := by decide +kernel
theorem c320 : R 320 8 0x80700e01c0380500e00c0380700e00c0380325a008a580700e0540380100884c0380100a0c40380500200402805002004678010020040021100e01c0380700601c0380302a00c0381500447c0381b00e01c0380700e00c0080300e01c0d80700a06c0380303601c0380702a0540180700a0c40380301a01c028065da01c038cf02a01c0a81500e06c0380300e0040181502a054968150286e40180300e00c0180300601c0181b0120540380902a00c0080300e014021cf006014028070001bc058090020140480100a024048050120140280440a0240280501200c0480100a034028053e413134 = true := by decide +kernel
theorem c328 : R 328 8 0x20cc0a81502a024048010120540a80502a0540a13500201400805006014028010061940080300a0140280500a0140280100a011091fb00a000168010be0040080100a0040280100200400801002000a58010be0040280100201400805002004008010020040016100e01c0380700e01c0180100601c0380703601c0380500e00c0380700e0140a80300e014188070060340380500cb5c0080042a17c0280100a0c4008050020540083100a0c400805002014008050020940280100a0040280500a0c41880500a0c18c80700e01c0380700e00c0082500601c0380703601c0f80700a01c0180700e01c0281500601c0281b06200c0680700a01181 = true := by decide +kernel
theorem c336 : R 336 8 0x202c0480b00a02c0080500a004018330060140480500602402805002014068050020140623d016014048050120040480500a05c0280500a014038090085dc05805012014048010120140281700a0140280500a0140280431a6240080501a0040280100a01400805002014008010005840401701602405805016004028050660140280900a0140214b00200cfa9831c23810a93f30031c0580900a0140380500a1940280500a01084 = true := by decide +kernel
theorem c344 : R 344 8 0x200c018210941b10f21d0720b063809010874048010088640480100885c0480100e01400805002004008010020040006a44e014038010020040282100a0583483700886c0283900a058bb80b012004018010020140480900200c0280906600c02804432024028044360240280500201406805002014060665ae0240480905e0240480903a02404807002024048230120240480900e024048090120243580901208c0480501208c02809044c6402801002004008050420140b06506e0110c80502e0141617700a01c008010020040282100a0583183700885c0283900a610c680901262021 = true := by decide +kernel
theorem c352 : R 352 8 0x1128330120002c8030020540180244a0140180818c8891081500a00c0481509e054018090120240080902a0540a801006014008050008440180100601c0180300e00c0380500200c0380300a00c011770160240480100600c0280901200c038050120040380500a0240280100e0140280900e0240080300a068372ab0160240280901202c048010120140480500e02c07807012028c680b00e01c0080700a01c0380700e0140280301e01c0280500a010d121f00201021 = true := by decide +kernel
theorem c360 : R 360 8 0x801012004008010161b404809002004048230020040080100200c0080300a0040280106200400801002001152c10660cc002280b08a40180302a00c0a80d00e01c008070060540280702a0140081500a018e78010024bc982252264c41582c18e0040092f00a0040380700c2c40180111a1c11192b0f60ac160c700200c008210e0884958170560b06e8050022341080900a0040081702889879 = true := by decide +kernel
theorem c368 : R 368 8 0x28c0002d00615c038a10e08b05487b0b20b06e82100202c018050042140080300a00c0006f0ae00c380a70421242c84905831c0180300600c018030060040086d0021240084700a124008590020b0dc8010120040080101602404801012004018090020040080100e0040380900201c0080300e0040180101ca540180300600c018030020040086d0021240084700a124008590020b0dc = true := by decide +kernel
theorem c376 : R 376 8 0x40023902c2c4108bf02e0ac160c7002004018010420591d85517e0ac160f24720040380100200401801002004008050420140b0af06e0111b80527e014161fb00600c01803006001198010e20005680104205c0b801056004161a300200c008004620840b2350aa05c1582c2108cc008010008c40080100a084028161560dc0222f00a05c0282c34600c0180311a00c0280d0060040180101a06c018024560140180100600401801002004018010060140295d00a0140080060602c0280300601c0380500601c0080700a0140380501e0140280100a018e7 = true := by decide +kernel
theorem c384 : R 384 8 0x40580500600c0280d00e0140180700201c0280500a0140317700200400821002004018050060040080300a034038030020140080700601c0080242200c0180101604400801006004028010020141880300202402805006004008010008440123902c2d41083902e0ac160c704202c958050001bc018010e02cc1081705605c160c711a0140280700a0140180044e0140280500a0009a80100200400821042004008010020140080100201418803002004028e100a00c0080100200129 = true := by decide +kernel
theorem c392 : R 392 8 0x42b801002004008052620149789322601498805056014161770120cc042410001bc00801042129208fa47e05c160c7016004028050088fc028044320140280500a01c048041745dc0580500a014028050ca0140280500a0140280d00a0111e1770160140180300a0340380500601c0080700a0140280500c5dc1080101600c0180210a0040187016e0840b82b02e0b063 = true := by decide +kernel
theorem c400 : R 400 8 0x801002004008030021a400801006004048090060241980048600400801002000fd80700e01c0380700e0cc018010661a40310900200c028030001bc0280500a02c9780500a00c0580245a00c0380100e0240280500201c0180700a009088010080b4008030060040080300e0040380500e0040080100c52c008090060002c80b00a024048010088dc02805012024008050120140380500a024038090082f0fd = true := by decide +kernel
theorem c408 : R 408 8 0x10020040480901200c048010020040080700201c0080700601c0080237200c0180900601c0180300600c0380900600c0381500201c0480300a00c018030348440380700e01c038070060040180700e01c0d80700e0140380300e01c0380502a00c0380506201c0180d00e014032d700200c0180300200c0380300201c0380500e0040314b0120241180901202404809012024048090120240486b01202404809012024321fb00200c008030021a40080100600c048090060241983300215c018010020040080d002004282530060040380300600c0480900e0240380100447c008570660040280100605058 = true := by decide +kernel
theorem c416 : R 416 8 0x10061286a8204920e41582c1609240480900091c0480900a08c0180700a0240280500a02403809008348e780b0120240180248a024018070120040380500a0040380300e01c0080239e0040180300e0040380300e0040780700601400807002018bb80100600c0380100e00c038070060040380100e0040080100c634028010020140280500a0140180500a014029ba26a1b4250cc48e0e42c82c13601c0186d094329228390b20b063 = true := by decide +kernel
theorem c424 : R 424 8 0x40080901200c0180101200c0380100e0240080701200c0380100468c0180300600c01801002084009bd0020dc029f70026f40082c31a00404809012024018090020040080700201c0480100e004078070120040180101c8440080300e00404809012024018090020040380900201c0080f01201c04801006004072270020240480900600c0480100601c0480100e0240080701200c03801006004071fb00600c0080100205c00821002154028170020ac0082c2c20040180700202404809006024008070120040380101e01c04801006004071e500200c018010026ec0380300e01c0080700201c00801002018c6 = true := by decide +kernel
theorem c432 : R 432 8 0x200c0180300600c018010021b40084900211c028490021640082c34600400809012024048030120040080100e0040380900201c0080f00e024008030020391380300600c0180300600c008010da0042480108e014248010b2004161b900200404809012024018090020040080100e0040380900201c0080f00601c048010060040725300600c0180300600c008010da0042480108e014248010b2004161a300200404809012024018090020040080700201c0480100e004078070120040180101c89c0180300600c0180300600c008010da0042480108e014248010b2004161cf00200404809012024018090020040080100e0040380900201c0080f00e024008030020391e = true := by decide +kernel
theorem c440 : R 440 8 0x40080101202404805006024008010020040380100e0240380900200c0080e3ca01c0780700e01c0380700600c0180700e03c0380101e01c0180f00e01c0380100e00c0380500e00c0380100cb040080100202402805006004008010020040380700201c0280100e004078070107ec0380f00e01c0780700e01c0180300603c0380701e01c0080f00e00c0780700e01c008070060740380500a00c0380100cc0c0380f00e01c0380700e00c0180300e01c0780700203c0380301e01c0380700201c0180700a01c018070020196080100200c0180300e004008070020040080700e0140380100e018d180300600c0180300600c008010da0042480108e014248010b2004161b900200404809012024018090020040080100e0040380900201c0080f00e024008030020391e = true := by decide +kernel
theorem c448 : R 448 8 0x100a00c241590426d42485905831c0180300600c0124e49a004388002ae004108490920042c80105868c0080100200402805006004008010020040180100200c0280500203c008010020040024a47a00400801002024048030120040080100200c0080300a0040280104a004008010020391380300e00c0380300a1240180104a01c0180300600c0080100600c0180039e00c0380300e00c0224b00e00c0082500600c0180300200401803006024001e50020040080100e004048090120240180900201c0480100e004078070120040180101c89c0080101202404809006024008010020040380900201c0080f00e0240080300203908 = true := by decide +kernel
theorem c456 : R 456 8 0x100897404801006004008050120140280500496c0425900601402251012014022570120140280100a0340280100a030ae30301208c048084aa0240480903a024048070020241180901208c04805046024048090120212980901208c0480501208c02809044cbc0380f00e01c0380700e00c0180300e01c0780700203c0380301e01c0380700201c0180700a01c01807002019608010020040480901202401803012004008010020040280100e0240080700203c018070120040180101ca540180300200c0180300600c008010da0042480108e014248010b2004fc1cf00093400801002004008010020143680509056c238044a20142480505873c0180300600c018030060040086d0021240084700a12400859002120dc80300600c01803006004008490021b40084700a124008590020b0d1 = true := by decide +kernel
theorem c464 : R 464 8 0x100600c0180302a00c0380300600c0180300e0240180300e00c0180701200c0080300600c0725300600c0e80303a00c008010460040182300206c01803006014018010060040180f01600c0080300200c0280300a00c008006320040080100600c0180100201c008010020040280700a01c0280500e004031e500600c3816904098ca985905831c02263012024008030060140280900a014032470120040380500a0240280100e0140280900e0240080300a068b32d700600c0180300e0092625f006004248002ca0041025c4aa0041c80105873c3684a2c49693083905826c0025f00e004008010020040286d00a120b084700895c0283900a120dc = true := by decide +kernel
theorem c472 : R 472 8 0x2004018010060240080100814c008064c89a40080300200400801000998e780010e004018010060184d80100200401809002004020850020193280100600400801000634008010120240480900600c048010020040180500e0040380900201c0080f00601c048010060040727f00600c0180300600c018010021b40084900211c028490021640082c3720040080901202404803006024008010020040380100e0240080700203c0380900200c0080e4a600c0180300600c018010021240086d00211c028490021640082c3460040080100201c00809012024048030120040380900201c0080f00e0240080300203913 = true := by decide +kernel
theorem c480 : R 480 8 0x80b00200c0380500601c0280300e0140280500601c0280500a0140180300a068d22110160040280300e0140180700a00c0380500a0140280500a014028030060140d1a24220240480300e0193508504212c1b2684de0e40b09b012024008024d89bc018024cc31c04809012024048090120240480900e0240480901052c1084b06c991368170582682e80100200c038010009a858 = true := by decide +kernel
theorem c488 : R 488 8 0x4058050160140580100a0140280106605c0280500a0140280501a014028044e47ec0080100200c0080300a0140280300202c05801002004008010009c0dc80b00a00c018070060140680300202c0280100601c038010060040380500e0140280500a0140280d00a0195580700e00c0581900601c01803006004008010084d40180300e00c078030060040080300601c0380301e01c0080100e0040180100e6210880b00a00c028070060140680700a0040180700e0040180100e0140280500a0140280500a034028064fe00c018024e200c0280301a0040180103600c018024960040180100600401801006004018010060140227300a0140080060601c0380300e00c0527100e00c0080300602400801002010bb = true := by decide +kernel
theorem c496 : R 496 8 0x100a004008010020141080502c6b41b8044f20140b8053085dc008010020040080b002014008050020040280100201408803002024028050060040080100094c0080100202c008010020140080100a0440180101201401801002004001ce49e00c008010020013b80100a05c028203561540281700a0ac0282c370934028010009dc02805016058d41a70160840527501605c0582c34600c008150620040180100601402805006004051350060010f8030041bc0080101202404809006024008010020040080100e0040380900201c0080f00e0240080300203934 = true := by decide +kernel
theorem c504 : R 504 8 0x202c0280100a0240080446e014028010120240280100a0240280500a01c0281b00a024038090086f93f80300600c018030020041080123a0041b80502e0048e8010586340023500200c0086901200423801006024048090060214180301200400801002004062270160140280100a00c02805002004018050ca0040180500a0140280500a0140280500a004028045086e14a8004620040082102ca0c7d27d02e0b079805002004008050420140b1b706e0114080502e0140b1610160140080500a00402805002014008050ca0cc00805008a040280500a0140680500a0113f1b44d2004008044ea17c0280045e014008050009b40025100a0040280100a0040227d00a0043580100883c0280503608c028044f46c997 = true := by decide +kernel
theorem c512 : R 512 8 0x4048090120bc048090120740482f01201c0080901208c048090120bc04805012024048090b60243580101208c04805008a298c80700e01c0380700e00c0080300e01c0381b00e01c0280700601c0380700a0540180700a0c40380301a01c028065ae0040080b0060040121f0060186380300600c0180300600c018030020043680130e0042380530e004a08010587940080100201402801006004008010020140880300200400804512004018010020040022700a0041084a384a214381705831c0080050e17c008044f20040080500a0040280100200400801002000e01ce47615c04809012004018010060106e = true := by decide +kernel
theorem c520 : R 520 8 0x10120212a8090120bc04809012024038090120240480851a0240480904608c0480900e0140482f01202c0482f016024173030120240480901202435809012024048090120240414b0120214780900a0240280900a02400807002004008010005d94680100e1792980900e02435823012024048330d60140486b0461ac028090d608c281d447a024048230120240480901202404809012024048090120240018d0160140080503a0140380900a0240280900e0140280900a088c6809012024178090120240480900e004048090460241780901202403809012024048090d6024048230120140228a5ae02c008070020140380900a0240280500a02402823012018bb = true := by decide +kernel
theorem c528 : R 528 8 0x404809046024048090120240480901208c0480901208c048090d6024048090120243222653600c008764b202400803066034048090120cc1980301215c02801066034028010660311e80b00a004018050020140280100a00402865066004028045020140280500a0141580500a030ee269016004028010120040280500202404805002014048050088440280500883c0480500a02402823012020ed2ab0020040229852e0140080d00a004028004de0012b80500201400805002014008050ca1ac0080452a01402804526014118223b0cbc058090020040080501202405801006014048330060140221900a0114980500a014028045207493480b0120040180b0020040280501202c0280300a194038330020140227b00a0140221b00a014028045207415580300600c0c8030020040080301e0040880300600c068050060040180102200c0287700200c008230060113f80500a05c1180101a001ad = true := by decide +kernel
theorem c536 : R 536 8 0xa8c0180100098404801016044018090020cc0480500a0040380500a004028003f6004018010060043480100200c0080901200c0483306615c008010020040080d0020040080d0a09a12f80500200402805016058f71ed016084052990160e405816318a841084b06ca5c1c816136014008010020040282100a058f5837008a540281700a058bb25d01602404801004a740429b0060240280500a0040280b0149d40480b014a640480b01600405819016004058183c0bb40280906600c2f2970060094f0c653a024008024b6024048050460040480300a0240280900602402805008778f2 = true := by decide +kernel
theorem c544 : R 544 8 0x101601c008030020040580500a01c02803016014328050ee0240280450a0140280501a0140280500a014002aa4c602c048090049240480700a0240480500602c058090160040580b01201c04803016078fb25300a0240a80700ca984280b01200401805016024048050120140280500a0240380900a011521f439e02c0080900202c0180100a0140480b00a01c0286500e1ac0080500a0140280500a0115280501201c041f255601c0380703e01c038070060040181900e01c0381b00e01c028070060640380700e0143280303a01c0223d00a00c0680700a08c033450120040180300017c0080100600c0486a5420042b8010020040080053c73c0184a3e20814e2a30720b058 = true := by decide +kernel
theorem c552 : R 552 8 0x1002004158000b202c0080500a0140080455a0140180900a01402805036010ff18d0160040080500a004022ab00a0140280500a0140d8090107f0c680901208c048090120240480901202404823012024048090d6024048090120240480844e02404802552020fd0850160240080101200403805012024018070660240180700a0140482300a024028030060140180100a0314a061002004018150020c9530b10160040280100a00c02805002004018050ca0040180500a0140280100a0140280500a014028050347e14a = true := by decide +kernel
theorem c560 : R 560 8 0x80100e00c0080700e00c0080700e00402807002018a50610120240080100600920801064ad07980500a0140480100e0191f8065683740380706600c0306f0120040180300200c0005f0120041180100602404809006021592b100215c00801002004002ae4d200400821094acc7d2ad02e0b063801002084252b11f4aac1c81618e014028050120cc01805004ab155803004ab88f = true := by decide +kernel
theorem c568 : R 568 8 0x80b00200c0380500601c0280300e0140280500601c0280500a0140180300a0690021032e00c0180300e0c95b09b00a004038320b200401803006004018070060040380700a01c00806296004038010081640080405a01401815064164028030060c82c = true := by decide +kernel
theorem c576 : R 576 2 0x2004038030060040180500e00c0080100e0040380100a01c008063460140180700cad837 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))))) (appendSafe (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))) (appendSafe (appendSafe (cs c104) (cs c112)) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c144) (cs c152)) (appendSafe (cs c160) (cs c168))) (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (appendSafe (cs c200) (cs c208))))) (appendSafe (appendSafe (appendSafe (cs c216) (cs c224)) (appendSafe (cs c232) (cs c240))) (appendSafe (appendSafe (cs c248) (cs c256)) (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c288) (cs c296)) (appendSafe (cs c304) (cs c312))) (appendSafe (appendSafe (cs c320) (cs c328)) (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))))) (appendSafe (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (cs c384))) (appendSafe (appendSafe (cs c392) (cs c400)) (appendSafe (cs c408) (appendSafe (cs c416) (cs c424)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c432) (cs c440)) (appendSafe (cs c448) (cs c456))) (appendSafe (appendSafe (cs c464) (cs c472)) (appendSafe (cs c480) (appendSafe (cs c488) (cs c496))))) (appendSafe (appendSafe (appendSafe (cs c504) (cs c512)) (appendSafe (cs c520) (appendSafe (cs c528) (cs c536)))) (appendSafe (appendSafe (cs c544) (cs c552)) (appendSafe (cs c560) (appendSafe (cs c568) (cs c576))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 8 0x80500803c0280b03e0141880b00a02c0280b00a02c0280b0522d40580504e02c5a80501a02c5a8050240240281b0160140981302604c0582901607c0581101602c0580b0151340d81a01a06c0f81b0323ac0c81b03e06c0c81b10e0a40d8190360640d004006174578190520640f82903caac0280500201c008050020140080504e01c0581f00e00c0080500a0040080700202c0382900e0140281100e004078050020042e8050020140338601602c0a80500204c098120120140980500201c0580500a04c0280100a04c0381f02604c0580b0260140980458001c0581500a0040982702604c0900500a04c028010160140281300a0040280b01604c0981301602c098045561440080702a0cc0980100201c0900300e04c008030ba0040580100204c0080b00a0440380101e04c0282702602c0982900e04c0981301601c0939c00200c0a81300a004098030261740180100a0040580500a00c0980504e0140080b00604c0981302602c1480302602c1480500606c0981300a04c133b30a200403815026004008070262bc0380300200c2e8010160040080700202c0281100e0040780502602c0982900e04c09813016019a2 = true := by decide +kernel
theorem c8 : R 8 8 0x4008000520040080505601400805002004008070060040380503601c0180100a0140380506601c0080652809c0080100e158098050020180700d00e00c02801016004008070020280581700c0180080300a030128010ba010118500420142880b00cdc4008010020000f8010020141380700203c0280100201413801002004038030020040380503601c018010020040380100a01c0080668a0140080301a0140280701607c038050020140280b00a0040580101602c038050020140380500a014022950060940788700603c018250ba0541282911600c0780104a0444580301e00c0180300615c01801006004018030060940080300200c0080300200c0080300200c0a81502a054008008f20040080100209c0080003806c0080100a0440180104a004028270020040080100a0440180100a0140080100a3ac018010020040080300201401833002001ef801002004008270020000c0170020040281100e004078050020040380300201c0080700a06c03803002004008070020140380100cd14008310020000a8000260040281b0020940280100a00409827002014138280220141380100a09c0080500209c028270520141480101e014148010260a40080f02604c0981300a09c0281b00a01268 = true := by decide +kernel
theorem c16 : R 16 8 0xd0188470040bc05805012008168010000cc0280100458402805006004028053ae00c05819006004028010160140580b00602c0080501600c0280100a00c0280500a0116080100209c0080100204c0080700a06c0180104a00402811002014008010020001880700a06c018010020040380503601c0180100a0140380506601c008067be0140202f00a02c0c80506202c0280b00a02c0280b00a02c148b50162d40280d0162d40280504e0a40902b00a0340981302604c058050160a40581901602c0581101602c0544d0121781680100202c1981301204c2280100604c0902b00a00c04845026024098050120bc0181303a0240481302602c0980305204c0280b02604c0180b0020340980504e02c05463002004038030020042380100209c0080100e0140d807006014028050020040080100e0140080504e01c0080f0020141380100a0040980705201c008067920040080100e00c0080700a06c038030020040280100e0140d8030021740280100a0040080100201c0080500e004032ed0020040002700e0140d8030020040080002a0040080104e01c0281b00e00c0280100a0140380500a04c0180501a00c0082500a00c0085d00a00405807002019fa = true := by decide +kernel
theorem c24 : R 24 8 0x80100209c0080100202c0080100a0440080100a0440080300a0340180104a004008000960040080100600c0086900200c0380100c10c19807002021d98050081240280b00a02c148050160440204701601405805016014058050160a40280d00a09c22813026048208130240f40985d0160140582903e02c0580b01602c0880b0511340483608a0140080a08604c0481308a04c0904100a02404809026024048130121140981300604c0580b00a04c058130020140680b01602c09812070ecc0485e07e04c0080102609c058330260240984500200c0981207a0140480901204c0480900a024178030260340981301602c0581301602c0580101a04c028267ea004008010000ec008050020140080501a0041280100209c0280100a0040280100a0341488b00203c0280100a1140080508a0040282715e04c0981207204c0982900203c0280500a0440282700a0440280ca2600c0180300600c0c80301a004028010060040180300600c0c80301a02c0280100600c0d81d0061740103702604c0080300200c008110060640582903e02c058010010840480300600c018070060240181d00600c0180006e01c0180908a00c0481d012024048130120240180101a01c0180f0260040180701604c0180273a0101a8090160740080500a02c0080500a01414803016064048010160040581301202c1180100a0c40580100a09c058050020140480900a0240480300e011ef = true := by decide +kernel
theorem c32 : R 32 8 0x100e01c5780700e01c0380703e01c0380f00e01c0581500601c0380700e01c0305f00e01c2b80700e01c0380700e0040383300e009a28030060082e80301a00c018000b60040180100600c0680301a00c018130060040180303e074098290040dc00811006034098df0060042e82700200c0980300204c0080086e00c0180301a00c06803006004008010060040180303206401819006034028030020440180301e03402829006034008110060340980300200c008230060140180100a0040044d00e01c0180700600c0b80300e03c0180a0b201c018000ae01c0180300600c068030060040080300600c0c8030060040180300600401801006011ce80701e01c0380701e01c0780701e01c0380300600c0380701e03cb480701e01c0080f00e00c0780700e06c0d80703601c0780100e2bc0180700209c0380f0060340380f02601c0180700201a5d809012024048090120240404d00e004048090120bc04809016024048090120240480901208c048090460040280901202404809002011ad8080960202480900a0240104407c154028000a60140080207463401803002004138010060340005009e00c0280100201413803002004068030020940480009a00400805002014008030021a40080900211c0080408e00c048090120040480900200c0080100200268 = true := by decide +kernel
theorem c40 : R 40 8 0x20240180300604c018070060240181d00600c018000ee01c0180908a00c0481d012024048130120240180101a01c0180f00604c0080300e02c09803004f24048010460040080300e004018000de004048010460040206d0060240080900200404823012024048040e81cc01801006004068010041101f80000200400801032004004370260003881302600c0081501204c008330101ac0480901204c00805002000f28030061740180300600c0181900602c0a803002064018030020340380301e00c018030060083783300600c0180700603c0180300e00c0180700601c0104306600205801002000368010081ac028270020140880101a0140080100204c0080504e004028110020340081904604c0006900217413805002048208010240f40982900a04c0280504e014088050212940480100204c0080100600404801046004020690060240480902600404845012024048010020040181302602c098010020040c801000d6c0480303a00c0106100e00c038020be00c0480303a00c01803000174038030120740180301a02404809006024048030060003380100600c0080d00e00c078df006004018070061440180294a04c0106500418c0980302a0203085701016c04809002008bb = true := by decide +kernel
theorem c48 : R 48 8 0x8090060740180302424c0180700421401809006074018030060003e8070060240e8030060340480901217c0480900600c0080412c234008030060040680700603c6380100601c0585100600a5d8130bc25c0109502605c0a808126048418080f60240480917a0040080300a0c8fd09117823c0008c116008448170ee0240984502a04c098150260140981210204c0481308a04c09079002024048090120240481300a0140980500a014023c900e0184380700e01c0380705201c0380f00e01c0581500601c0380700e01c0308500e01c0908210201c0380700e01c0380700603c0380718e009ce80300600c0180302600c0380300600c018030060003f8030060340180903a0240181302600404803002034018030020340380301e00c0980100601c0981300600a0580300600c0181300601c018090060740180301a00c0180d00600c0980300200c0180300e0240180101a00c0180101a01c0180f00604c0080300e02c09803004fd40080100200409801006004008110020040880100204c0980500200c0081d00201408801002014088030020340280100204c0280100604c09801000ecc018030041f40180d00600c0007a0f20040180100600c0680301a00c018130260040180303e0740007702222c010370020440180d026384638000d200c0080302604c098130020023c = true := by decide +kernel
theorem c56 : R 56 8 0x40980902604c008010bc33c0080b08c2dc02803006000b0833024334028130160cc0582900a0cc0582902a00c0580d0060cc3480b00a0cc098330662486583300600c198690643140180700201c038c70660cc033c9028324230c7002004098270903140981302600c0981302430c0481302604c0280908a00c0980d0260240181302602c0981302604c0180b0020340980504e04c0540a1820505f80100204c1380b06604c0481308a04c098130260040981100604c068130260140180501200c0981301602c0581302600c0580101a04c02827016029fa0bd06c2ec028050260a05c0b702604c0981301604c5a8010260440981302604c2280102604c0981302604c09801026014088130160a40280b026049d90b41642c0578150242b4098101542a0530a50242885009f02604c098130260a40980d02604c0982908a04c708c702604c6f81302604c098130260481e81303204c0881305204c0947813a02c1980500204c13803026174098121360140980100600c0580100a0040c81300204c0980b01604c0581301602c098046320040080100026400805002014068010d2014008010022bc138470260040280100a0341488b00203c0280100a2bc0980515e004028110320142e80102604c0982900203c0981300a09c0282700a0140282700a06a9f = true := by decide +kernel
theorem c64 : R 64 8 0x8081e83cc2f8001ce02c190ce1960dc040c708c2f85d0af00a0242a80906e024818090103c4630ee1d03846f80a1da0280303f0142740580a70e04c2f0e902605c0a8090020cc040ad012004008002943ac2f0e902605c198090bc39c0280b066020558092060140018d00600c008001ca0040180d0003887080300a0040080504e00c0080101a00c00869002004048001be004008c3000374008050020140080100a05c018010d20040480108e004020a9006024048090020240481300a00c00801002002d60db0bc3640981706604c0481308a04c0081302429c02809012024098050120bc098132560240481302604c0580b01604c0980501604c1481300a09c0580a7be004008001ae004610d41a60040280100a09c0080502e0043480104e0042282708e04c008050020140080504e0a0528010ba0142281308a0142280104e0142280108a04c098e102604c098290020a40280500a09c0282700a09c02826b8604c040d102600c0b8050120041980814602401803000584038050161185c80b00217c0080500201084 = true := by decide +kernel
theorem c72 : R 72 8 0x4021070084140280b00a02c0880420602c0280b00a02c0280501a0a40580500a09c1481302602c148121fe04c0980b00a02c0580b02202c05829016064058290500440580a89a0240180300600c0180700600c0110100600c018001fe01c0180908a00c0481d0060242280901204c0480900a00c0180101a00c0180101a01c0180f0260040180700606c0581300600a47801002004000fd0020140d80104a014008050020040082700a0040281b05246c0080f00a034008050020140080504e09c0282700203c0282700204c1480101e04c0981302601408805036014024d1012004198081820242380100202c0980900600c0014b0103d4008141920485a8050060007d8330060009a80901202079809012024040df01201c09809012024228090102f40480901202404809046024049030120240985f01202404809012004023701f20140180b012004198461660140180300047c040dd126020588090120242a80900602c050f700038c05813004260dc = true := by decide +kernel
theorem c80 : R 80 8 0x100600c0180d006034018030020040080300200c018190060340180301a0140180100600c0780d00a0a40180d0020440180d02600c0080300217411805006004028010010dc028042360140581900a0c405805016014058050160140582900a0340580501a02c0280504e0a40911900a0340981302604c0582900a02c1480b03202c0580b0520440582901518c0181900600c0180303200c0680100a0040180100600c0685d01600c0080300606c0e8130060040180104600c0582900a09c008110060340181b01a5a40580300202c0080089a0108b8050120040210f00a02c0080900a0141480301200c0280d00a028838090120240080504602404823002014138090120040280501200402805012014023f422c4308580220a0240280822a000898050020087e14b00600c0080104e0040180c22200c0280100a00c0080101a00c008250020008780100201402801006004348010120042380100840c0180901202400809012004018010020040046300200413801002004058010020141380100601406803002094028010020040010d00200c018010d20040080021201c0180700203c0380100201c008067920141e80421601405805016044028470160140580421204c148050160a40280b0520140582916a04c0980b08a0488081302602c0280b01602c0880b05202c1480b03a02c1482901602a47 = true := by decide +kernel
theorem c88 : R 88 8 0x2008a780301a0141480301a0040880301a0040880301a00c0680d00600c0080100200c0080301a00c018050060040180301e0305980300200c0080300a00c008050020021b80229a00c0180d032000958010060040111f00600c018190060308280300200c0181f0382c0578030001b4018010060040814a290518a2801022008a180102200c060490060008d8010012940180d0185040180d00a0a40180d0020340888b00603400811006034018030060340c8010004a40080300200c0180300a00c0080300603c0e815006004018010060140180100a0040048f0020040080100a09c148050020140080100202c028050220040680500200406823026004028110004fc0280100a0040580101602c0281100206402811002064028048420009e8262760040613826c4d09980101a0109882825e004068050220041880025a000958002520141382900a0a4008050004740280100a00402801002124230ac0f41e03505b00a0040280500a01402804a2600c0680c24e00c068030184909180301a0141480301a0040880301a00c0680300600c00801002034068010060340180300a00c0080300603c0e0a3006004018010060140180100a004004a50020440080100201402805002004068110020040580100a0040080d022004068110c028400805002014008050220040680b002014058050220289080500a014088050210dc0180d0060340185d006034028290020c4008110060340180301a0088f8030020008e8010060340080d02200c018050060040180301e0304f80300200c0080300a00c008050020023c = true := by decide +kernel
theorem c96 : R 96 8 0x100e03c0788700e03c0380f00e03c0381f00e03c008110060940180d00e03c0380f01e01c0380701e01c7580700600c3480300e03c0380701e01c0380300e00c0380700e0040380300e0cc0380300e00403513002004008002ce0040281b0020940280100a0040080104e0141480100a06c1491b00203c0280d052004028290020140080504e0040780500203c028010260a40080f02604c0981300a0440281b00a0127e8002ca004028042b60140081100a0f40080d00a0f4008010620042a80507a0141480507a0040880101a0440080d0221185e80100a004028110020140080b0020140880b00a02c0281100a014024d1002000b28010020040080300055c008010020040083100200408897002014008030020705d80500200c0280a2c45840280100201408803002034028010000bc008008420140282900a004088042bc574008050160a40080500a044008050620140280500856c0280500a02c05805002010aa805016014058050160140080508e04c0280100a014028048c6004088010220040080500a014008050020440083100202c2a80100a0f40080101a0440080d0202e4008050020140880101a0140080b0020140880a2b2014058050220140880500a014088050213440180d01a00c2e80301a014148010620040880301a00c0680301a008ab803002000aa8010060340081100600c018050060040180301e0305b80300200c0080300a00c008050020023c80301a0340114d0060040012d00200c0680102200c01819006010838030020440180301e0340181900454c0081100209c008110060340180f0185405a80300200c0080300a00c008050020025d = true := by decide +kernel
theorem c104 : R 104 8 0x80301a00c011850060040017b00200c0680102200c0780301a00c0280d006004068030020340880303a008c38010220042280102200c0e80301e0306480300200c0080300a00c0080402a004004d100600c0118500600c0180300e008bc80300600c01803006000ba80900600c0481d00600c0610b006004040c700200c03801008608c080100600c0080d00e00c0780202600c0146300200c0080104e0040180d0005f8be8030020141380300200406803002094008010005ec0080100201402801006000bb801002004008042e6024008050020140481300200c008010020025280701e038a880701e03c0381f00e03c008270060940180d00e03c0380f00e01c0780701e018bc807006008bb80300e03c0380f00e0040780700603c0380700e03c0010900e00c0680618a01c0180700201a8980d0185d4068102e60440681101a0640682901a0440680d10e3106107f04e1740880d052064088290220415580301a00c018030020040080300200c0780d0060340181d01a18401819006034008110005c4008110060340081100603c0688700600c0280300200c0180f0383040180100600401805006004028010013f40180300600c0180300e00c7580301200c0e80300600c0181900600c068010060040180300601c040bf00200c038010085b8b680100600c0080d00e00c078022ce00c0143700200c068010060340080104e00c0016a2d200c0080504e00c0080101a00c00825002004008010020140280100600434801012004238050020140080500200c0481300200c0080100200252 = true := by decide +kernel
theorem c112 : R 112 8 0x10020041380100200405801006004068050020040080033600c0086900601c0080f0020040180700200c0383300601c0080300ccbc0380f00e03c0380f01e01c0380100600c0380700e03c0380700601c0180700e01c0780703601c0180234e00c0380f00e01c0080700601c1980700601c008067ea01c0780700e01c0080300601c0380f00e01c5780700600c3480300e03c0380701e01c0380300e00c0380700e00c0180300e04c0380300e0040339d00e03c0784100e03c0380634a01c0080701e00c0380f00e03c0380701e03c0380700200c0180700e01c0780700e00c0380300e01c0380100e00c0383300e00c0380100d0dc0380634601c0380700e01c0585700601c0380700e01c5780700e01c0185700601c0380700e01c0383300600c001a033e00c0332f00c6740380715e10c0380703466c2b80300e01c0317900e01c0381b00e00c0380300e01c0380700e0388680700601c490cb00e00837807004660cb19432600c0319009601a2680301a03c2080300603c018030d200c078570d0638c68030021a40180f0061a4018030d205c2b80301a0043481100600408803006008bb801006004018010060040180100600401832104204198570020028980701e03c2080700e03c0380701e01c0780701c628c480700201c0780701e01c0380f01e01c0380100600c0780f00e01c0380f00e01c0180700601c0380700201c0180706601c0180700201a5d = true := by decide +kernel
theorem c120 : R 120 8 0x100e01c0d80700e01c0380700e0141e80100606c0380700e01c0380700e0040681b00e0740d86100e01c0380700a01c0181b00e01c0380501600c031b900a01c018070450dc0480437201401801002014008050220140480508e00c0180100a028ac8010120240280b08a00c0280d01600c0280d016020db803006014008050060140080d00a01413805002034028050092ec0481d0120240e809012020d68090120740381b00603c0481d0120740e86101202404809012024008110060240e80903a024118090460241180903a00c0780d0120240480900202404809002014008089fa00c0180303a00c0180300641c0180300055c0380300600c0180301a5540180100433c0080300e010da1b300600c0080d00e00818803004dc40080301a00c00801006034001b035e0040180100203401801002000d68010020140280100200483801008554018050020140080500204c00803002004008007ea01c0780f00e2bc0380f00209c018250060340380f00e03c0380701e01c0780633a01c018030d200c0380f00e01c0780700e00c0180300e01c0380100e00c0383300e00c0380100d1e40780f01e038d180f01a1a40680f01e03c4381b01e0342e80d01e06c0782701e034070cc10e17457827034aac0380715e01c0380700e01c0780b02a00c0380700e01c0380700e018d58070ae01c0380700e01c0380706600c011a90060198c = true := by decide +kernel
theorem c128 : R 128 8 0x8030020040181d000748e88010060040080d006004008002f60040080425a00c0280900a00402809026014028030021a40980100600400801000e740480d012020e71cc396024041c901207402811002024041c7012024048090120240215b002024048450120bc0480905e0240086918602404845012024028090120240280500a0223c1c50043b8e18030ae0242b8082560240008f002008a580100209c008003820240080500201413801006004068010020040080100200c0080900213c0080425200c048090120040480902a01401801002004003c900600c0181d006074018030020040080300200c0780303a00c0e80d18a00c018010060040180101a040938030060740181d00a1140182300208c0181d00603c0e813006004018010060140180100a09c008010194fc0480303a00c0180300600c0180300e008c580301200c0e80300600c01803000494038030120740180903a00c0481d0060240e809006024040d1006004018030020340380301e048df80100600c0080d00e00c0780203200c0159700600c0181d01a1840180d00600c008010020340180101a00c0780c31200c0680303a03423803006004018010060040681024600c0780303a00c0e8050aa00c0680104600c0e1bc3760040180101a00c078050060040680402e004068010197bc0481d0120240e81d0c20240480903a004088090120240e8090120240480901200408803012024048090120740480301e03404809012024008090120240080500202210 = true := by decide +kernel
theorem c136 : R 136 8 0x20040080103a004111c500201400805002014008690020740081d04e3140280100a0040280100a09c1413b0020142280103a014228010460142280103a0041283102604c0981300a0040280500a014138050094a0f88bd00076c0b857012004008570104e4048090120004580100423c008023ca004008010007bc00801186004021d9002004028170060043480900073c008010020140280100600434801012004238010084dc01809002024008090107b400803002004008008c6020e91cd1783bc008010060006a827016158d818f06e020bf84700a004018022d45789a80500a0241b8010121540280908a00c2a80d0120dc048081d20084a0700c602c028170160002c8123d42584681300602c0080c3d2000f380a03a02c05605002004001d63a072c008c21de000698050020140080502e004341ae31a0041b80108c5f42380500201400805002010b415c2660040b80506e0042a8050aa0041b80512e004110e83c8788f01df00a05c001dd00a0140281700806c0281700a0430280100200400827002004618003b47640080100a05c0180104a024001c90020040080500a004018010d20040480108e00402131006024048090020240008900200c0080100200231801002000ea80118470c008050020140080502e0043480104e0042282708e014008050020140080504e0a0978010ba0142280104e0142280104e0142280104e04c09813026014138000ae0140280504e0141380504e01413581012024048083ae024048083aa02400801012024048090120240480900e00c008690120240482300a0240480901202404803002021a2 = true := by decide +kernel
theorem c144 : R 144 8 0x40421041e0dc018010020104780a3406d0ca83701060c238030060140016e2c451c028010121140185f01a0240411501225c0085f06e024041e41c43840120d00a09c0180b002034498010b83dc638000ea02c0505500a02c028170a00c81080b014829046470020040082240c8140083700823c0280101a01400805022000cf1b23260041b8010446042380500201400805002010b616028a0040620312e0041b80505e0041180505e004111ea3c6001001ff0020140b1fc3f60103980500a0440281100a044028103f191c0480303a00c0180300600c0380232200c0480303a00c0180300050c038030120740180903a02404809006024048030060340180500600c0080d00e00c078df006004018070061440180294a01c0381f00e01c031ab00e01c0380703e01c031f700e01c0380700e01c0380703601c0180700e0081280300c3b4018030087d0f980300cdc4018030060740181d006064018010007040080300200c0780303a00c0e80d18a00c018010060040180101a040a08030060740181d00a1140182300208c0181d00603c0e8130060040180100603c028030020100f8010015ac0480300600c0181302600c0380301200c0e80300600c0180027e01c0180908a00c0481d01200c0481d01204c0480900a00c018010ba00c0180101a01c0180f0260040180105201c0581300600a6880700e01c0780700e01c0381b00e03c0180104e00c0380700e06c0380700e06c0f91b00e03c0280700601c038070060340680504e0040181900e00c0680701e04c0380300e0140880504e00c0680703601403529002004001f03de0040080504e004028030020940480035a0240080100a014018010d20240480108e0040213d0120240480901202401800122001ce = true := by decide +kernel
theorem c152 : R 152 8 0x8090120740e80901202404809012004088030120240e81d0c20240e809012021108090120740381b00603c048090120240480900603c06809012024048010120240480100a004044790120740480903a0240480838e0240481d00e06c0180f01202404809012024008110060240e80903a024118090460241180903a00c0780d0120240480900202404809002014008088f2024048090106b404809012024038030120240480901208c02809012024048010020240480901208c0480900600404809000c640180303a00c0180300600c0380234a00c0480303a00c01803006000a780701200c0180d0060240e803006034048030120207c8010060040680700887c008030060040680700603c0102900600a68803006008c280300600c0014d00e00c0480900600c0e1170060040480300600c0180d00e008d50f500200c0380442081c018030020340380204e00c013c90120240e8090120240e80901202404809000594018090120740e8090120740e8d5012024048090062bc698081e602404823012004048090120b9072050120240e80703600c0f8090120001a80101139c0419901052c04803012154048041dc874010241e2014051f50080890d1cf012014178050020040280100865c0280900a0bc0280100a028a48010120140480900a0241780100a3ec0480843085c0221500a0140280500a0140281100a010f980500884a26 = true := by decide +kernel
theorem c160 : R 160 8 0x40180300607401803006004008010060040680301e00c0181d0188ac0180300200c008030020340180f01a1040180303a0140180d00200c2d813006001148030020340181f00a00c0282700a09c0080d002032948150160040080b02202c0180300a02c00803016014028030260140180b01602c0582901602c0580b01602c0582901600c0d80b0148940137100e01c0380700e07c2180700e00c0280300e01c0381f00e03c0380f00e01c0180700601c0380f00e03c0380701601c018070160440381f0160a40380303e0640380b00d0dc018030060940180303200c008050020640680100603c0180303200c018010060040180100600c0180b0060011480300200c058030320040181f03202c14803014894054370020040088500202c008050020140881900a0040680100089c0280100a0040280100a0040280100a0040280100a0040580b01605c0580a44a02c02805020f7c01801012001108010020040180034e00c018090021140080301888c018050060040080d0060042e80101200423801002010b8803012024048010120240a8010060040080100118c0180301a00c0480300600c0980300e00c01803006008c380300054c038030060340480303a04c01803002174018030020340380301e00c0181d0120240180101200c0180300e00c0d80302600c014e700e03c0788700e03c0380f01e01c0f80701e0040880304a00c0680701e01c0780700e03c0380f00c6ac038030061a40180701e01c0380f00e01c0180700601c0380700201c0180706601c0180700201a7e = true := by decide +kernel
theorem c168 : R 168 8 0x201c0380700e01c0f80300600c0080300e01c0380700e06c0180700e01c0180700601c0180301a01c0380f00a004018070060199780300600c0780300600c008010020340180f00200c0180301e031178030060140180101a00c0780d082004018030060140080d00200c098030020340181f00200c0282700a09c028030020340181a9ce0140080500a0140080300a0640080500a0140080500601c0281b00a0040080501602c0280700a0140280655601c0081b002004018010020040180100201c0080300e01c0380100a09c0380701e00c0380100a0340380100a0140181245a00c008006b601c0380700e01c0f84300e01c0180504e00c0380700e07c0380f00e03c0380701601c0180700e03c0380f00e01c0581300601c0181f01a1040381f0160a40380303201c058068c605405801016014028050060040581100a02c0580501600c038130088b40280701602c0582900e02c0580b01602c032ed0060340180301a00c018030020040080d01a0040680301e00c0680300a0340180101a00c0780101a00c0180300a00c0080d0448ac0180f00200c058030020640181f0020640180504e00c0d80444e00a7e805002004028030060040280300200c0280d00a0040180100a0040280301602c0580500a0140280504e0140181b00a00981 = true := by decide +kernel
theorem c176 : R 176 8 0x80300600c01803032094008050520040c80300200c078030060640180300200c0080300200c0180301600c008190060040180b0060640080303e0640582900602c1480a86e0140480500a0540480900a0140482f00a004048230020143680500a0140280300a0040280300a0040580b0060140580500e0140280500a0111380500a09c028010190840280900a0140a809012014048050020241180100a044028010060140680500200402801016014018050160140280500a0140281100a0040638700a0240282100a014028010020143e80100a0140080300a0040281100a009188510060140580500e0140280504e014028050220140281100a004063b30160240a8210160541080901202c0280905e02c0080904602c0580b00a0291880501600c0580b01602c1480501602c0580100a0340580b00a0440580b002061fa80b0120542880b02a0840480901602c0484f0160040482300202c0880b00200c0580500a00c2880501602c0580b0160a40580b01602c052250160140880b0020320580500e0140281500e0240382f00a01c0280100a1b40280500a01400805006014008050060140680900a02c0280300a0241180500a0140037100e06c0380703601c0380703e00c068190060640085d0060640380703601c0180d00e03c0281b00e00c0d80700e01c0180d01c8bc0380f00a004018070060640381f01601c018070060340381b00a01a7e = true := by decide +kernel
theorem c184 : R 184 8 0x80700e01c0323b00e01c0580700601c0380700e01c038070ae00c0380700e01c0380100e00c03833004a540380647201c0280b02e0140523700e0140523500e0140280b0ae0140580b006014068050160a40580500a004018010060040280504e0040280500a011e480700e01c0380700e04c0380700e01c0380700e01c0d80700e03c0380700601c0180700201c018070260095580703e01c0380700e07c2180708601c0780300a0a40180700e07c0380f00e07c0380b03e01c0181f00e01c0d80701e01c0381300e00c0380b04e01c0f80301a01c0f80b05201c0181900e02c034d100e01c0382100e01c0380702601c0380700e01c0381f00e01c0780700a01c0180700e01c0980301604c0180658201c0380701e01c0382100e01c0d80701e00c0082100601c0380703601c0380703601c0781b10e00c0380300e01c0380f00a01c0180700e06c0381f02601c0180700a0440085d0060340380f00a01a7380700e01c0380700e04c0380700e01c0380700e06c0380701e01c0381f00e00c0380700e01c0180300204c018070260098180500a02c1980b02e0c40580505202c0280d0508cc058050260141480b00a02c0280b00a02c0281300a02c0980b02602c0280b0160a40580b05202c0580b05202a05 = true := by decide +kernel
theorem c192 : R 192 8 0x80b0060542880b02a0840180301602c008010020340280a4860040580b016014008030a20140280300e02c0580b0160a40580b01602c0580b004e740180304a00c0680303a00c018150060040180100600c2780301a00c018150a20040180048200c0182500613c0082f02a0f41082100208c0182500610c2781520a00c008310060040184302a00c0a84f00610c00800aaa00c048030060092080300604c1082100601c0180300600c0180700607c01803006004068030060040680700607c018c700200c0380b02600c0139d00202400801002084288010020040180101a00c0080100200c00803002064008010060040180100200c008184621440280b026004008010320040080d0020040640b00600c1280301a00c0e803006004018010060040180303a00c06803006054018010060011f8030060940181d00208c0a82100208c0182500610c2781527200c0082506200c008030860540181500610c008010494fc0180900600c0123f00600c4980300e00c0180300600c0380303e00c0180500600c0080d00e00c0f8510060040180701604c0180268a00c0480300600c1080300624c0180700600c0180300601c0181f00600c0280300200c2880100601c0523d0060096b80b0120542880b02a0840480b0120040581102a02c0580b00a1440280b01602c0580b0160140880b01602955 = true := by decide +kernel
theorem c200 : R 200 8 0x202c0488d0a202c0a8210120240580b01213c0580b00e02c05801016014022490a20140580b01602c0580b05202c0580b00a02c028110160292180b014f240080d00207400885002034058110420840082f00a0bc0081100a044178790020340281103e0040024b0160040280100a004028110020340280500a0040280100a1f40081701602c1480b0160140880b0520411980500a014088050220140880502186c048510420240080100604c058130020088480b0122843680b02a1b404809016004048230020292580901602c0580b00602c0580500a00c0580c48e1240180b01602c0580b05202c0580b00602c028270160040680b0151340580902a02c00801016044028090160040180500604c0b80301602c0580b0160a40580b01600c0580101a02c0080d0160298c80b0a208404809002144028330248b40080223e02c288210109240585100a00409813004424288090a2144ec8210a2004008510fa1441985048e0040181300a1441480500600c6385101602c2882901604c282450a200c058050221440080d016029e4 = true := by decide +kernel
theorem c208 : R 208 8 0x80301a00c0180d0060340195f0060040095f00200c0680301e0340180d0060140680300203401803006034022510060040880248e00c008030020340181f00a00c0282700a09c0080d0020325d80301a00c0180d006034018210060040087d00200c0680301e0340180301a00c018050060040180300601401801006144018010060040680303e014018050220141380101a0040647900a0140282100a004008050fa0140080500a0112880300200c0280d00a004028270060140280300a02c0280500a0440280300a014088050020340280479200c0480300600c1080300600c4980300e00c0180300600c0380303e00c0180300a00c008030a20040180101a02927803004c640380700e01c0381f08601c0780708601c0780300a0a40180700e01c0f80703601c0780700e00c0380300e01c0d80701e01c0d80701601c018070160440381f0060340381f0160a40380303201c058069fa014028050420040180501a0040287d00a0040280500200c0280100a09c0080300a0040185100893c0080300a0140281100a011978010020040024d0020140680101e0140086900a0040080104e0140080501a00407805002014008050020140680101e0140880100a0040981902607c0924502604c0980501a0140d80504e0125d80b016054288150160540080b0220540580b0160142880501602c0580b02202c0580b05202c0580b0160140880b01602981 = true := by decide +kernel
theorem c216 : R 216 8 0x20140480500a0143a86d012024028010120bc008050da0240280500a014028010060040280a4a20040280300a04c0280500a00c0280504e0140080d00a011ef80501201402815012024028010120bc008050220240280500a01400803002014008050060140580500a0140180500a0440280101a0140237100a02402801002004048050060040180501a00c0080500201401805016014028050060140080d00a00406805008b5c02803006014008010020640080100a0140280100200c0280d0020040280100a02c0280300a0140280500a0096080301a00c0180301a00c1080300a0043e8010060340180f01a00c0180d00600c0080300200c0080d00603c0180300a00c008030020340180f0a2144008030020340181f00a00c0281100a09c0080d002032898050120140282100a0040582f0060140680b0020143e80b00a0140080300a0040080300a014008010061440223d00200c0280101a0140181b00a0140287d00a014024210120740480903a024048090fa0240481d00603c0e809012074048090120240480900200c068090120240480901200c0780d0820240480901200404809012014028010110dc0180301200c0e80300600c0089300200c0380300600c0180300e00c0f8030061440080300e004022544a6004018070048ec0524d006009b8 = true := by decide +kernel
theorem c224 : R 224 8 0x200c0680303a00c0680301a00c1280305e004178010da0041180301a0140680301a004068030020340180f00600c0280300200c0080d00603c0580300200c0080d00607c0280300a09c0181b0020340080ca260140480500a054048030120bc008050da0040482f0020143680900a0140180500a014008050060140180500202c0180b006014058050060140282700a00c0d8050060140282700a004068050093440180d0060740180d006034018250060bc0082f0021b4008230060340180d006004068030020340180f00600c0280300200c0080d00603c0580300200c0080d00607c0280300a09c0181b0020340080c9fa00c0680303a00c0680301a00c1280305e004178010da0041180301a00c0680300a0340180d0020340180f00600c0280300200c0080d00603c0580300200c0080d00607c0280300a09c0181b0020340080ca2600c0680c4ae00c0e80301a00c0680304a00c1780105e0043680104600c0680301e0740180d0060140680300203401803006014018010060040680301e02c018010060040680303e0140180504e00c0d80101a004065550060340683f00600c0680300600c0080100200c0180f03a00c0680300a0340180101a00c0180300a00c008030020340180f01600c008030020340181f00a00c0080d00606c0080d0020325280301a00c0e80301a00c0680304a00c1780105e0041080104600c068030060340180d006014018010060040680301e00c018050060040180101a00c0780b0060040180101a00c0f80500601413803036004068010195540180d0060740180301a00c018010060040180101a00c0780301a00c0680304a00c1780105e0040880104600c0680301e0740180300a00c008030020340180f01600c008030020640181f00a00c0283d00606c0080d002032c0 = true := by decide +kernel
theorem c232 : R 232 8 0x40380700e01c0381f08601c2180701e00c0282900601c0380703e01c0d80701e01c0380300e00c0380703601c0780700e02c0380300e02c0880703e00c0680703e02c148070060640380b00d2ec008090020040087d006004068010020441080100a0040280100200401803002034008030060040287d006014018050020140180100a0440180301e0011c8010020040043701602c0a893016054108010160440181504a0040581102a02c0a80b0160140080300602c028050020140189300a02c0180b01602c0580502202c0523701602c0581101600c0580502202c0181f01602c0580aa52004088010220012e8010fa02c108010220141e8010220141e8010220040025b00a0040280100a004028110020340280100a0040280100a1f4008170160292f80b0160140880a46e014028050220140880502201408555002044008230022140087d0160840081100a0bc0081100a0bc008110020012c805002014008050020140880101a01400805002014008050fa0040b80b01602c058050220291a80500a01408805022014088050214fc0180300200c008144ba00c0080510a00c0080500200400801022004018010121f40180500a0140080500200c0080b00202c008010021740080073a00c0680300a0340180101a00c0080d02095c0180f0060340180d0060940182f0020bc0086d00208c0180d00603c0e803006014018010060040680301e02c018010060040680303e0140180506200c0d80101a0040655500200c008030020292d8030020112c803002014138010020040080b0020040282700a0040080100200401801006014008050020040085d002001ce = true := by decide +kernel
theorem c240 : R 240 8 0x40180700601c018044d601c008030060041280700600c0180100600401803006001348010da0042480108e0141c8010b20049e32f00a004028064ce0840b8370f60ac0b81621202c0380300a014028044ca0140280500a00c058210160582283701605c0582b0162c4058164a602c0280300a0140280500a0140280d0160840581607e0dc058170160ac0589d0160591380300600c01803006004028010060040c80301e00c0181900600c0580300200c0080d00603c0180301604c008030020340180f0160a40180102200c0181f03202c0180b0520640081903098a5d80301a00c0181d006034018210060040087d00200c0680301e0340180301a00c018010060040180101a00c0780d08200c01805006004018510060040180101a00c0f8050060140880504e004068010193f40580b02a0840181504a0040581102a02c0281507a0140582102a02c058030060140080b00a0040180b0009540280b0160440180b00a0440180b00a0440580303e02c0580101602c0580b00a02c058170160140880b0155ac00811002044008310020840283d00a0840283d0020440283d0020440080102201400805002014008050220040680b002014008050020112980101a0292f8010149840080b02e0040c8050220140281100a0440281100a042c0 = true := by decide +kernel
theorem c248 : R 248 8 0x100a0140281500a01402801002014108050160140080300a02c1e80100a00c0280901602c0180b0020140380500a0140280500a04402801018e1c0480500a0040080100a0140080300a00402803002021338510060140580500e0140280500a01408805002034028044e0c0c0580300a0040080500200c0280300a014048050089940280500202c1080b02c1544b80a4de02c1c80b13a02c0b2d701601c0180300a0140380700601c0280501a01c0080500a0340280101a01c0280500a004058210160582989701605c058390160ac0589c6e202c0280300601c0180501a0140280100601c038010060040380500a0140280500a0140680500e02c1080b02c1441b80b17e02c0b80b05602c4e39d00600c018190060140180d00200c0080d00600c0126b00200c0080300200c0080300200c0080300a0113680500a004008110420440b04f06e05c0b8110560448040b00e01c0180b03200c0180700600c00801002004428010e20002680104202c3d801056004802530020040088500202c0082f00a0bc008050220bc0080101a08c008004d2014008050020140080501a00407805002014008050020141380101e02c0580b0160140880b03e0442080500a014068050360140880501a042aa = true := by decide +kernel
theorem c256 : R 256 8 0x2004008010020140282700a04400805002014088010020040880b002014008050020140080b0260141480100a004028010160a40580b05202c05829022014028110224b4028110209da4780900600c0180700600c0180300601c0180300e024028030060040680700607c2880300200c038030a200c012c101601c018030020140380700200c0380300a0140680700a0040680700a00402805016084058160ce0dc052750160e40582b0160b1a280b00e00c0180500e01c0180700a014068070020140280101a01c0280300a014058210160583289701605c058390160ac0582c65e00c0280300a0140180300600c0080500a01402805016084058160c625c058bf01605c0582b0160b13f80100a01c0280900a00c02801002004028050020293980b284184d780b28602c1c80b05602c1626902a02c0a273002024048090120140480b002004018070020040980700a02c0580502201c0581f0160240580b01601c0581f00e02405803016079ce80b0020140480500a014028050164e4058171be5fc058170160ac058170160b0fd = true := by decide +kernel
theorem c264 : R 264 8 0x200c0180300600c0180100a0040c80301e0040c80303600c0181900600c058030020340180f0020640181b00600c058130020340180f0020a40181b0160a4018010320440180f0020640892d00607c0581100607c0582900607acb80300600c018030060040282700200c0081900606c0180303200c0180b0060040180103200c0d80300602c098010060040c80304e02c0c8290060040880300607c0c29101602c058290312940d81b03ca3c0f81b030a340c81a5160694481f0360a40d81903607c0d82850ca140d82925a07c0c92d03e0a40f2d70120040080100200c018010020040180100600400803006024008030020040180103099c28805000a0c008010020640080101a0040080c6e202c018010020140480500200c0280300a0140180500a014022650020140280101676c0582a0ea5f4052810160ac058e30160a99780300600c0c8030020040080d0060040181d00600c06801006004018010060140180101a00c008030089fc018044fa01408821022058398364f49e40889d0222c20580b00601402801006004028010060140080300a014068050060140280301e0140280100202c1080b02c1c41b80b02e02c1580b13a02c0b37102a02c0480901202c0484f00a0040581100a024058050020040180b00a0040980301202c1780b01602c0180b03202c0580501604401809016004058190160140880101606226 = true := by decide +kernel
theorem c272 : R 272 8 0x20040029b0be0114c8190020114b80100a09c008270020040282902a0140083100a0a40080504e0041381300209c0280100a0040280100a0040280100a0040282700a0141382700a014134a500600c0180300600c0080504e004018030060640180301600c008030020340180f00600c0581300200c0080d00603c058290060040880300607c0c80b00602c1481900203400819030a525280300604c0180700600c0180700601c0180300204c008030060040680700603c0181300201c0181300600c01802514bb40181900600c018030060040282700200c0081900603c0181900602c0c8030020640180103200c0780300604c098010060040680301e02c0c8290060040880300607c0c80b01602c1481900203400819030a22948030d61940980702600c0980300e04c05819006004028010020340380501e0140080b00201c0580f02604c8881302604c0981302600c0981250ce740180300600c01803002014138285260040180100600c018190060640180b0060040180100600c0180d01604c0080300200c0080300607c0c80b01602c148190820040081889a00c0180300600c0180100a09c00803002064018030060640182500602c018010060040180300602c098010060040180b0320a40081100602c0580b03e0bc008010320614844d00600c0180300600c0080504e0040180100600c0181900600c0580300200c0080300600c0580500200c008030160641480102200c0181f05e02c05801002061fa = true := by decide +kernel
theorem c280 : R 280 8 0x10020015186500a0040280100a0c4008150020c40280100a0c400805002014008050020940280100a0c40280500a574108293063841b8285260a49f829300f7c029050ea0ac2a9110560ac160c70160040280500a1dc0280500a014059050160ac63855014a840582b0160ac0582c4221dc0a81502a0140280502a0540a83335204c3881253e04c1b81322204c638130588440180300600c01803002014138010060040c80301e00c0181900600c0580300200c0080d00603c0180301604c008030020340180f016064148030020440180303e0640580b0160a40c801032061314e700e01c0380700e07c0381b00e01c0180504e00c0380700e07c0381f00e06c0380701601c0180700e0a40381b00e01c0581300601c0181f0321040581f05200c0c80701602a2680300600c0180b0d6004018030020640380301e00c0181500601c0180300e00c03803222004038030ae00c01803004a398180500604c35805014a74018050160a4028050020640180501a02c028050160a4058050060140680500a0040080300a1940080300a0140280500a0140280500a01400805008a3231 = true := by decide +kernel
theorem c288 : R 288 8 0x401803006064018010020040180f00200c0180301a0040180100600401805006004018010060115a803008aec0180101a0040882102205846836570adc088390220b2108010ee004022b50020140080500201400801002011568050420140b08b06e0114c80502e014162690021dc008045660040280500201400805002004008045560141080502c2241b80452e0141c8053089fc028085620cc0280a55e0240280a55a0240280a556014058050160140580100a09c028050020cc0b80500a0140282700a0140280504e01402804550ecc0480901213c0480905e13c048090120bc0484f0120141882f012024178090120240480901202c04809012024048090121415380905e0240582f0120bc0482f01202c1780905e02c052a494a00c0181300601c0480300600c018000fe00c0180300e00c0080d00600c0080d00e00c078030260040180701601c0180260600c0180300600c018010020040180101a00c078030060340180300a00c008030020340883f00603c0180303a0140080d00200c0080d08a02c018010060040680301e0140180501a0140880101a004064fd0a200c1980306604c0180302601c0080908a00c05809012014048130020340980b0020340380101e04c0929f02602c0381303e04c09813006029ce = true := by decide +kernel
theorem c296 : R 296 8 0x40480300600c0980700600c0180300601c0180300e0240180101a00c0180101a01c0181f0064140080300e02c28803004c0c01803006094018030060bc0080504e50c00803002064218030060640180301600c008030020340180f00600c0586b00200c0080d00603c052a1006004088030020340180f01600c0581105e00c0f80101a0040c53f01601c018030020040280700e0040180300e0140180500a034038050020340380500a00c0280500202c1080b02c25c1b80a58e02c1c80b05602c163b3006014018050020140180300a00c0187700a0040680500a0140280b04202c0b09506e0294e80b02e02c1580b058b5c0080500e0140280300a004028010020140080a58a02ca109335e02ca180b07202c1580b3b894c0a80b028b1400809012024278050120140480b0020040580901601c008010160cc098170160140880b0160140880701607c0580b01602c0380b03e02c0580701202c0580a5851895f805000ac41084a120b014d8390583cc0180257e00c0080456a00c0080456600c0280100a0040280100200400801008abc0282100a05847837008af40283900a0b18c = true := by decide +kernel
theorem c304 : R 304 8 0x1006064018030060117080300200c00825006014128030020940180104a00c0081500200c0080300a0141880500a004002df14209c2482708e0a43d8270b209c1640b00a1dc018210e0b741b81705605c160f25ba04c0080102609c058330260040181300a04c04805006024028090260494f81301602c0981302604c01813024b6c0580a6320116c805006084382cf20605c158170584240080700e00c0a803004b64002d64921c1669030f60ac161770020096a2d302a0540180102a0c40280100a00c0280300a0140281502a051688210261c4092cb0264ac0987b0260ac0982c630b3c002cd024b2c0583301204c2280100604c0280901204c048230060240280902604c0980b01602c0981300604c098270160299780700e01c0080700e01c0380700e01c0080500601c028030060840184b0060dc012c90060e40582b0060b155 = true := by decide +kernel
theorem c312 : R 312 8 0x40580500600c0280d0020140180700201c0280500a01c0280f00a0140380b04202c0b0d106e02c0b80b05602c0b80b138c0c0a80b00200405811016024028090160040180b00a0140180b02e00c0580b01602c0582901602c058030160040680b014bc40580a68a00c1084b06cbbc0b82b02e0b0632ef002004098270160540480b00200c098121860140180b00e00c0981301602c0581302600c0580101a04c0080d016029812e700601c012ed1421c0642eb0f61642482c23e014008070060197486d09211c3d8590920b08f8045ce00c0280500a0140280500a01402805008b94028050161b40584818e11c05849016164058490160b15580300e00c03803008b940380100600c0082500e00c0180300600c0280300200c0080300600c01801000b8c0024b0021240084700a1ec008590020b1d9 = true := by decide +kernel
theorem c320 : R 320 8 0x200408801046004468010fa02c088210020bc0282f0020440282f0020440080d046004002e30160040280100a0040280d00203c0280500a0040280100a1f40080f01602c1780b0160140880b03e0440280500a0340281b00a0440280d022102f7305008b540080111a1c06d3070f60ac0b82c23cc140280500a00c002d300a0140280500202c1080b02c3641b80b02e02c1580b02e02c4e23d016024468510160541080901202c0580909e02c0580b00202c028045a21440b80b01602c0580b0160a40580b0160140580a48602c0580a604e1c018030060097f2f900600c0180300600c0180304a00c0080100200c00802546004468010e20006b80060205c3d8010560041632e5fe00c0180500a01401805006004008005fa0140280500a01402805008bec02805016084058161aa0dc058bf01605c0582b016271a28030060097c80300200c0080d00600c012e100a00c0080300200c002f700200c0080300a0117a80500a004008110420440b0d306e05c0b811056044163c9002044008230022340087d016044108210020bc0282f0020440281105e1e4008110020016f80b002014008050020140880101a01402805002014008050fa0040b80b0165740580b00a044058290208cc0280500a0440281100a04402811020bcb02 = true := by decide +kernel
theorem c328 : R 328 8 0x40580500a0040180501a0140080300200c0280500a0140080b04202c0b0e906e02c0b80b05602c0b80b058aa98880500a0116c80500a0140280d00a014058210160587383701605c0582b01605c0582c47a02c048150a202c0a8210120240580b0120bc0080b0220240580501202c05801016014022d70a205c0580b01602c0580b05202c0580b00a02c0580d01602c0530e81600c0180300e00c0180c61200c0180300601c0380301e01c0080700200c008070022140084b0003940030d02e0e40082b0020b19780b00a00c018070060140680500200c0380700200c0080700a01c0280500a0140280501a0140380b04202c0b0e306e02c5f80b02e02c1580b058e7401803006064018050060340080300200c018025ca004018010060040180100600401801006014022b500a01400801022084088161c20dc0b8170220ac0882c7ea01c038030160640180300e00c018030060940080100200c0080300a004468010e20006f80061602c3d801056004162ec6120140380500a014008030020040180500a01400805008bec00805016084058161ba0dc0593f01605c0582b0160b176 = true := by decide +kernel
theorem c336 : R 336 8 0x2e701600402805008c7c0580b01602c0c80b016054380f41e60541081502e0541581502e0541626900a0040231b0060842531d0aa05c1581705847c0580100a0140231b00a014022b500a0140582101605878837014c640581701605c0582c47a02c0280500a0140287700a014028050164140582b18e154053170160ac0582b0160b11380b006014028010060040180500a01400805008ad400805016084058161de0dc0581701605c0582b0160b15580b00a0140080500a0140280501669c058171be5fc058170160ac05817016058fd8150160240580900a004058110120140480b00a0040580500a0040981701602c0580b01602c1480b01602c0280b0160640580b014c51ad80462200c02807002004468701d4c4c3d82b02e0b0a5 = true := by decide +kernel
theorem c344 : R 344 8 0x40280300a0140080700e0819581708e1ec1581705852c0580902a02c00801016044058070160040180b02a0140181300a00c0580b01602c0580b01600c0580502202c0080d0160298c80100e00c0080d0020040231f002004038065da00c0380500e0140180500e0040080100a23402871008ca07d90300a1ec0282b00a0b1ad80b02a02c0581504202c00801014c2c0580b028bac008030160545a80500a00c2880900602c0580b01602c0580b00602c058290160040680b014e74058050060140280300e0140280700a03c02805016084058161f20dc058170160ac058170160b13480902a144008010a21f4198505d20040185100a0140180501200c8285101602c28829014c9c2880301600406851008c940580a65e0140180500a0040382102cc8c2a8bf05605c16135016014018010020117d80500a0040180100a00c0280700a01402801016084058161ee0dc05321016444058170160b176 = true := by decide +kernel
theorem c352 : R 352 8 0x100600c0680300600c0180300600c0280300200c018010021dc018010420043880065e0041b81702e00415801058b5c0080102200400809002024048030120040080100601c0580100a0040080504e01c0080f0020140280100e0040783300201c0080f00200400801006004073df00600c0180300e0099680300600c0180700600c0180901201c042dd00200c0380303e0040285066a00401803002034038030b83f401803004e1c01803006009998030060142e8030060042e8030060040680700603c0180300200c0380300601c0180901201c0480300e00401803004d6c0180300200406803000cc197803002014138030020040680300209400801002014028010060043480100200c0080901200c0483300201400801002004003df00e03c0380f00e03c0380f00e07c0380f002034018250060340380f00e03c0380700e03c0332d00e0040186900601c0780700e03c0380700601c0180700e01c0080700601c1983300601c008069a200400801006004008010060040680100200c0480500a00402801002004068050420140b80512e02c0b8050560141680502cc6402809012024048050120bc0080101201402805002014088010060140080700a00c0480b00a02c0280300a0340280500a0440180900a0040280d00a0140880100a03210 = true := by decide +kernel
theorem c360 : R 360 8 0x40180700601c0280700200c0080700600c0180100200c01803000cfc0086d00212c0084700a0e4008590020b16080700e01c0380700e01c0380700e01c0380700e0040380700603c0381500600c508030920088080267a00cf08130b200c1631900600c0180300600c0e80100a0040180103200c07803004cf40180301600c008030020340180f0060740180b0260040180101a00c0780b05200c0081100600c0781d01600c0080d0160a40080d0020640c33aa5200c0180301a00c0180300a0040080300603c068030060340180300200c008030020340180f00600c0280300200c0180f01a144288010060040680303e034208050060119c80d0020340080d01a102738030060340180300e00c0180300e014078030060040180100601c008010ee1dc018010420040b80066a0041b83266e0041c801058d140380700601c0380700e00c018030ea00c3880266600c1b803072004158033bc7ec0180300600c0080700600c0180300601c0180300200c0180101a01c0180f0060040080300e00c0780700600c0080301e00c0180301cd6c0280300a00c028070ee00c108166620dc5f8170560b0b0 = true := by decide +kernel
theorem c368 : R 368 8 0x8050120240280905e00404801012014028050020140880500200400805002014058050160140280500a0140280d00a0118180b00600c0380300a0340280100e01c0180100e0140280100a0140680100e02c1080b02c4441b80b07202c0b80b05602c1631900e01c0580300e00c018010020040088500212c0010f002084058390020ac0082c4220040080110a0040580105e0141780100a0bc0080101a08c0080067e014008050020140080501a00407805002014008050020141380101e02c0580b0160140880b03e0140280501a0140d805022014064fd00200c0180100201c0180700203c0380300a0040380100e0143a8050560142a80b16201415805056014802ab00a00400805012004048050060040180501a01400803002014008050060140580504e014028050060140080d00a011a3805008cbc0080300200c0080100201c0080468a0143a8053ca78c1c8050b20142c8050587ec00343004d043684a2160e4248590b20b084 = true := by decide +kernel
theorem c376 : R 376 8 0x100a02402801002014038050060040180501a014058030020140484500201401805002014028050060140281100a00406805008cbc0280500a084028010020141080500a02c028050060040180501a0140582900200c028050160140180b0020140282700a0140180500a04402803036014023df00a014008010020140280468a00c0080300a034028010060140080500a00c0280b00a0140280300a011a8805008b5c0380069e02c251170420e40b82b0560b08434f0060040034300e0040180501a01c0280500a0040280500202c1080b0944544b80a69a02c1c80b05602c162c101601c01803004d040380700200c0380300a01c0080500a0340080700a0140582101612889897014d2c058390160ac0582c632004008010060040080100600406803002014008050020040282100a0ac0285501605c0282b00a0ac0282c556014048050120140482f0020240080900a0140280100a0440280100201402801016014058050160141380500a0140280500a03402805008d21c3 = true := by decide +kernel
theorem c384 : R 384 8 0x80700e00c01807006011aa8070060040c8070060040180100200c0080300205c003590020840085500a0e40082b0020b18180301a00c0e8030060340180300200c008030020340180f0060340180d0060940182f00213c0082100208c0180d00600c0280300200c0080d00603c0580300200c0081900607c0280300a0f40181b0020340080ca7e01c0180f00600c0080100201c0380300601c0180501a01c00803006004068070060040082100205c003570021540295b0020ac0082c6b600c0135500600c0080300600c00803006004068030060040082100205c009b3002154028170020ac0082c55601c0380300e00c0235500e00c0081900e00c01801002004008006a60040b8010420042a80507200415801058b04008006a600400809012024048030120040080100601c02801002014088010020140880700203c0080100201c0480100e004078070120040180101cecc0180300200c0080b36600c0080504e00c0080101a00c0080d0020140080500a0040180101a004008030120240180900a00c0480100200400801018ecc00801006004018070060040380100a1d40285500a6c40a83900a79c029b100a0b108 = true := by decide +kernel
theorem c392 : R 392 8 0x200c0380300e00c0236300e00c0082500e00c018030060040080300600c008006c200436801092004238050720042c801058c640380300600c0180700e00c0380300a034038010060040380300600400821000d7c008ff0020dc028390020ac0082c5da00c0180300600c018010060040180300e0040082100205c008170020dc028170020ac0082c4a600400801012024048090060240080100a004028010020140880700203c0080100a00c0380100e0240080700203c0380900200c0080e6b6004008010060040080700200c0035d00e0040080500e03c0280100600c0d8010060141080502e0141b80b02e0140b8050560141634500a0240280100a0440480901200404805002014008046b600c038010020140380900a01c0281b00a0040081900a0040280502201c0281b00e0240280300a069fa80300e00c03803008d74038030020940380300600c0080100600c008006b60041080123a0041b8050720048e801058bb40180d0060740180d006034018250060bc0084f002084008230060340080d03600c0180d00600c0080300200c0080d00603c0180300a00c008030020340180f01600c008030020340180f00a00c0281100606c0080d002032c0 = true := by decide +kernel
theorem c400 : R 400 8 0x100200400801002029c5801002011c48010020040080100a014018010ba0040080100200c0080300a0040280070e0040085d002004003846e2001c18010022840080b0020bc0282305e0040282f00200412823014dc4008046da00402361002011c080101e014008050020140080504e0040780b0160bc0580b00a1240581e6fcdf40280500a06c1180504e0140637a6f16040380f00e01c0780700e01c0180300603c0380701e01c0080f00e00c0780700e01c0080700601c0280500601c0080701a1b40684901a11c0c9350b21640693c7ea00c06803006034018030060040080101a08c0180301e0740180d006014068030020340180101a00c07803006014018010060040680301e02c018010060040680303e031bb805006004068046ea0040680ca2600c0380300e00c0237300e00c0082500e00c018030060040080300600c008006e200436801092004238050720042c801058c640180700601c018046de01c0180104a01c0180300600c0080100600c008006da00436801092004238050720042c801058c0c0180700601c018046d601c0180101e00c0180104a01c0180300600c0080100600c01801000da40086d0021240084700a0e4008590020b1b880300e00c03803008d9c038030020940380300600c0180100200c01801000d940086d0021240084700a0e4008590020b181 = true := by decide +kernel
theorem c408 : R 408 8 0x80300601c0180f00600c018030020040180300600c01807006011b9807006004078030060041280700200436801092001cc80108e0141c8010b2004163c900600c01803006001c980300600c018030020040180300600c0080071600436801092004238050920042c801058b5c0238f00a00c01807006014128050060140380500a0040180100e0140780500e0140280500a0140280d00a01c0586d016120bf8470166d4058490161640582c7ea009c8803004e3401805004b840080300200c02373006001b7803000d8c01801004e5c0080300200c0280472a0140280100096c368490905f4238490921642c8490590840180300600c0180472600c0180300600c0080100600c01801000e240086d0021240084700a0e4008590021216080303200c0180300a00c0080300200c028250060041280300209401801006004018010060140280500a0040025914209c2482708e0a41c8270b209c243c900601c01807006011c88070060040c80700600c0180300600c00801002001c18010920043680108e0141c8010b20041630300600c0380271ce340180700600c0180302a00400815002284008710005ec00821092374008590020b14a = true := by decide +kernel
theorem c416 : R 416 8 0x80700e01c0780700e01c0381500e01c0380700e01c0381500e01c0184300e01c0380700e00c50803092009d780230e00c248130b200c16371006034018030060340680304200c008010420040180d0020340880301a00c0280d00600406803002034083ad00600c0280301a0040180101a0417580300200c0081900603c0280300a09c0181b0020340080ca5200c068030060340680300600c0080100200c0180f01a00c0680300a0340180101a00c0080d00603c0180301a011a28030020440180301e0317480300200c0080d00607c02803002034023ab0020340080ca2601c0380700e01c0380700e01c0380701cb9c01800750e9403803092008c280304200c1c8030921642c803058b040380f00e01c0780700e01c0180300601c0380f00e01c0780700203c0380301e01c0380700201c0180700a01c0180700201c0686d01a124068470320e42c85901a0b21080475201c018030020040280700a01401805006019a180300a0117280700a0041280700a0140180500a0040586d016120c1847014e9c058390161640582c7be00c06803004e94018010020040180f00200c0280d00600406803002034013a300600401801006011ca803008e840180101a0040886d022120c084673ce74088390220b21b80301a00c018030060340c8030020041480100600c0780d0060340180501a00c0080d0060040680301e00c018050060040180101a00c0780b0060040180303e03402803002034028270020340080d018e6a89 = true := by decide +kernel
theorem c424 : R 424 8 0x100601c0180300600c0380300600c0180700a01c008070020043a8010b20042c80108e0141c8010b2004162ab00e00c0780300600c018030020040380300e03c0180700601406807006004078030060040680700600c01801002084003b900205c0084700a0e40082b0020b1fa8030060340180300600c0180300a03401803002034018030020340180300600401801006004018030020041080102e0040b80108e0140b801056004163c90020040880100200400809012024048030120040581100200402811002004028110020040281100e00407801002014008050020140080300a0340380101e0040380900201c0080f00e0240080300203a7e80700603c0180300600c0180100200c0380300e00c023b700e00c0082500e00c018030020043680076a0042480108e0141c8010b2004163710060340180d03a00c0680301a00c1280305e004178010da0041180301a0040681b0060340180501a00c0080d0060040681100600c0280300200c0080d00603c0580300200c0080d00607c0280300a09c0181b0020340080cb0200c0380300e00c023b300e00c0081900e00c0180300600c01801002004003b10021240086d00211c028390021640082c60600c0680300a0340180101a00c0080d02095c0180d006034018250060bc0082f0021b4008230060340180300a00c008030020340180f01600c008030020340181f00a00c0283100606c0080d00203273 = true := by decide +kernel
theorem c432 : R 432 8 0x40180d00600c0680300600c0080100200c0180f03a00c0180d00600c0080300200c0080d00603c0180300a00c008030020340180f0a200c008030020340181f00a00c0080d00606c0080d0020326880700e0040180300608425836780f2c1c82b0584d40180300601c0180300200c00803002009e13c9006004108010960041b80077cf19e28010720041627f0060040180700e00c108ff06cef45f8170560b09a80300600c0180300600401801006004013c30020840084b0020dc003bb02e05c0082b0020b12980100200404809012024018090020040180700201c0080f00a0040280100a0040180501a01c0080f0120040380101e01c048010060040737100600c0180300e0240180300600c0017500600c018065de00401807002011e03bf00200c0180101a01c0180f00601c0180263200c0180100209c01800778eec0180100a09c018010020340180301e0040080100a01400803012004008042e60040381300200c00801002001c3 = true := by decide +kernel
theorem c440 : R 440 8 0x203c0780f11a03c0f80f01a0340684101e03c0737903603c0680f01a03c0d80e69203c0680e628b0c0c81f0220696b80300600c0180d00600c0080100200c0080d00603c0180d0060340180300200c008030020340883f00603c0180300a00c068010060740080d03604c018010060040680301e0140180101a0140880101a0040652901601c0380100a01c0380700e0140280701e01c0280301e01c0280500a01405821016058df837014f3c058390160ac0582c63202c028030060140680500a00c0380100e0140280500a01c05821016058de83701605c0582b01605c0589c55602c038070020140280700e01c0380500a00c0780700a01402805016084058163760dc053cd0162c40582b0164016b80700e01c0380703e01c0780703e01c0780300a00c0380700e07c0381b00e03c0381b00e03c0180700601c0381b00e03c0381b00e03c0580700601c0582900e07c0181900e07c0582900e07c0181900e07c05806a7e03c0780f01e07c0780d01a0340780f01cddc0d80f01a03c0680f03603c1380f01a03c1481f03207c0881a5560040080110a0040580100a0340080d00a0040680503e004008006ea0140080501a0040780501a0040280100a0040282700203c0280101e0140080b02e02c0f80b01602c058050220140d80500a06a73 = true := by decide +kernel
theorem c448 : R 448 8 0x102a0040580902a0540280b0160140080300e0140089300e02c0480b01601c0581f00a02c052af00a02c0580b05201c0480b00602c0f35b002004008011260040280100a0040086904e0040082700a0040280100a0040280d00203c1384100a0040280100a0040981302604c0281102607c1384100a0140282704e0140880501a09c204bb002004468010020040080100a014018010020040080100601c0280100a004028010020040280c54e0040380101e004008010060040735b02a02c0080904602c0080905e0240481500a024058050020140080300e0140080500204c0380b01202c1780b01602c0480b05e02c0580b00a0340380901600c0581e84201c0380700e01c0f80701e01c0f80701e00c0280300e01c0381f00e06c0380f00e06c0380f00601c0180700e06c0380f00e06c0380f01601c018070160a40381f0060640381f0160a40381f0060640381f01601a9f801002004f58010160041780505e13c0080507a0040080d05e0040037f00a0040280100a0040280d00203c0280100a0040280100a09c0080f01602c1780b0160140280503e0bc0281100a034088409ce03c0780f01e07c0781901a0340780f01cdf40d80f01a03c0680f03603c1380f01a03c1481f03207c0881a556004008013d2004058010220141183d0020141e80100203408801000dec0280100a0040280100a0340080f00a0040280100a0040287d00203c0580a54a02c0580502202c0f8110820140280503608a73 = true := by decide +kernel
theorem c456 : R 456 8 0x81501600405811016004058110160540a80501602c0280100a0040580500a0040280112605c0580b014ab40580b0160140880b014f6c0580b014abc0580b01602c0f80b01602c0580a7a929400801000f740080b0020440281107a0040283d00200406811002001c5805002014008050020140880101a01400805002014008050fa0040b80b014f7c0580b014f6c0884100a0140281102201408805022041e953f0020040088d00202c0081100a0441780100a0bc0080101a08c00800712014008050020140080502200406805002014008050020141380102e02c052ab01602c028110160a40888b00a01402811022014088110814fc00801002004008147ba0040080511a0040080100200c0080300a0140280300205c05801016001ec80100217400801000f418c80700e04c0380501605c0280a7b600c0380f00a02c148070160140180501a0140180501a0140580b00a00401801006004018010060140280504e0140280500a014138050091340180f00603c0185d00603c0280c7b605c0080d02222c0180f00600c013d90060140180d0020340880102200c0180270e0040180100600401801006004018010060140282700a0140080094a00c0780301e009eb80301e014063d47a600c0780101a04445803006009e880300a00c0680101a0440081100600c0138500200c0080300200c0080300200c0080300a0115480500a004004a50020040080102a0040480500201400803002004008010020440180700201c0280500a004028010060040b80900201c0080f00e02400803002039ce = true := by decide +kernel
theorem c464 : R 464 8 0x803004e3401803032004018010060040180100600401801006004023e900200c00803016029f380b016004008310e0740e583104205c0b8310560c4163c900600c0180b03200c018010020040280111a004388003920041080b1ba004158012e089c0380700602c0c80300e00c018010020040280111a0043880038e0049d80b1ba004a080105894c01803002054188010060040281700200400801276004023e50060040487d00a0140280100a0040580b00600400801000c0c0380700601c012bf042128e23e307205c1582c26a02c0180100a004018010060140280100a0115980100a02c1080b02c70c1b80b07202c0b80b05602c0b29500600c0180300600c0180300600c00801002054008750021c4001c1002084098dd0020ac0082c4d200400801002234008010020140280300200400801002001f08010060040080504e00c0280100a00402801006004072b100204c0085d00200400801000f59ef = true := by decide +kernel
theorem c472 : R 472 8 0x10160140180500a00c018030060040280500a0140280b04202c0b1df12e02c0b80b02e02c1580b0589fc058050060140280300a03402801006004018010060040180500a0140280500a014022b300a01405821016058ed8370162fc058170160ac0581673a00c0180303200c0280301a0040180100600c0139300200c0080300200c0080300200c0080300a011f780500a004008110420440b1d906e05c0b811056044743f500600c0180301600c0080300200c0180300600c06801002004018010060140025d00212c001d7000fb4058170020ac0082c63200c0180301600c0180300600c0180d0020040080300200c0088500212c001d5000fac058390020ac008e855600c01801006004053ed006004023eb006004028170020040080100202c0080100a0140080100a0040080502200c0080900a014018010020040039d00600c018030060040c80300600c00801002014003dd0021c4001cf002084058170020ac0082c4d0e3c0580100601c0080300e0040280300a0140880b00e00c0580301602c0c80702a058e91cd02a0840a8bf02a05c0a82b02a0b197 = true := by decide +kernel
theorem c480 : R 480 8 0x1008bf402805006014008070060840b4010aa2fc0b82b0585dc0580500201400801008bec02805002004018050020140180500e0140280500a00405821016058f5837014ffc058bf01605c0582c68a00c0180300600c0180100600401803006004008010020840081700205c0083700a05c0082b0020b13f8010020040180101a00401801006001fe8030020140080300606c0080300a0840281700a0dc0581700a05c0282b00a0b181803004d54018025ee00c01803004e5c0080300600406803006004003f700208400817000fec0085502e05c0082b0020b18180b00a00c028050020140180300a0040180300a1dc0280101a0140280500a0140280b04202c0b1e506e029fc80b02e02c1580b058d1400801008f9c32805002014002f500a001e180072a01400805002014008050ee011fb805002011fa8050089f40225f04205c0b1e306cfc9f881702e05c163df0160140280500200c0280d00a0040180500200c028044fa0140280500a0040280d016084058163c20dc058170160ac0589d016059a2 = true := by decide +kernel
theorem c488 : R 488 8 0x80300600c0180303200c0080504e0a4008030020640180f00600c0c80305e00c0580300200c0080d00603c0180301a02c098010060040680301e02c148030020440180301e074058030020340582900206400819031032b580700e00c0581900601c0180300200400805002234008710006b4008210163740082b0020b12980300e00c03803009024038030020940380300600c0180100200c0180300600c008007c20043680130e00423805072004a0801058d14008010020040080d00102a0380100201413801002014068010020040080500a0040180101a0040080100a044018010020116080100600400801000ecc00801002004613e3002014008050020140680101a0041380104e014008050020140080501a0a41f80101e014008050020340280100a09c1481302604c0980504e0040780500a014068050360141380501944c0580300601403801006004012bf042058f840b17e05c1582c31a00c01803006064018030020040180300600c0140900600c0080300200c0080280a00410801096000f780080e05c0b8010560041634500200202877002011f780100a0040280100a00400801008f7c0282100a058f683700900c0281700a0b14a = true := by decide +kernel
theorem c496 : R 496 8 0x220801002019d180300200c0280d0060040280500a0040280300a02c1080b09480c4b80a86202a1f80b07202c162d700600c0680300601c0180300600c0080d00600c0080d00600c008010ee1dc018010420040b80087a0041b83285e0041c801058cbc0580300a0040080100a01400801006014008050060140280900a0113f80500a0113e8010160840581640225c054290160e40589d016059b88010020121d43900a00402801036014003c9000e840280100a0040280100a1dc0280100a1dc023f500a0121b8044c20840b8163fe0da1542702e0e40b8167be0140280a8690cc0582f008af40580503202c0280b0220140b3c7008e7c0582f00a08c058050160140581100a034054310650bc058050160142842d00a05c053f27fcfc40582f0150aa144270160bc0527b01602c0b80b0210941580b02e02c084228407e3238230460ba0f41d05e08c3082f04607a0d3c5044e741782305e08c0f82305e08c1782283105c1727905d054174128220ba0731900600c0180301a00c0c803002004108010060040680301e00c0680301a00c018010060040180101a0441f80301e00c0181d00a00c1b8010060040681b02600c008030020340180f00a00c0085d00a0440080d002032aa80f01e03c0781f01e0340680d01e03c0739b03603c0680f01a03c0d80f04e03c0680f05207c0c81f02206955 = true := by decide +kernel
theorem c504 : R 504 8 0x20240480909e024048230460240480700a0240482f0120240482f01208c0480900e024048090120bc044590120222b8090120bc0480b0120bc0482f0120bc058108aa1040580905d1e1d480b00e0040180669e00c018050020040280b0160640580701602c0180b0160040a87042083c0a8210291340a95302a0ac0a82c68a0140380500600c0145304212c1b44b0720ac161350160140180300a00402803006014008030060143b80500a0340280500a0140280500a02c1080b02c8341b80a8a202c1c80b05602c0b35b02a02c028010160140580501602c0280b00a02c0280b0d602c1985100a02c053f901602c0545101602c0580b01602c0580b05602c0580b0160440580b0151390540b00a0140544c89602c0282f0160bc022bd0160140581900a031e580474e02c0280b05e0141180b00a02c0680501e02c0280a69a1a99b80b00a3e41380501e029903170160bc0528101602c0880b03d1240526f0160bc0581f05e02c0880b03111a22208c6200c013a500600c0c80100600401801005104018010060040180100a0040181b01a0040180a7ce00c0543b0060040c801062059032050620821a41f0620e41882c81600c018050060040180100600c018070061921c80300110c0082100212c00836865074008390020b13f = true := by decide +kernel
theorem c512 : R 512 8 0x4018030060740680300600c0080100200c0080d00603c068030060740684700600c0080300200c0080d00603c0181d0060140180104600c0180f038c8c018010060040680301e0140180101a0123780101a0040653f00a0140280700a00c01803004c6c1084a8da152358390560b0c680b006004028010060040180500a00402804576004028050160840581643a0dc0583901605c0582b0160595581500a014048050060140580b00a0240480300e02a3580b0111a40380b014c640480b01601c0581f01202c1780b014ae40580b01602c0c80b01201c0480b00602c0f21a86e00c0180d00600c0180700e00c018030060340280300200c0080300a00c004648c600c0082100212c004670023ea304590020e40082c6b602c0080500a014008048ca0140280500a02c1080b02c8641b80a8ba02c0b80b02e02c1623d0160040180500a0040246300a014028050160840581642e0dc0545b0160e4058170160591e8150120140280100a0140580901202c0280500202c0480a8c117c0080b0151740480b01516c0480b0160140581101602c0580b05602c0280b020849d9 = true := by decide +kernel
theorem c520 : R 520 8 0x8010011ec0080100a0440280700203c0280100200401803006004018070060040380706601c008064fe00c06803006034018030060040080100600c0780d00600c068030060040180100600c018050060040180301e0342880300200c0080d00607c02803002034024790020340080c8c60240480903a074048090120240480900603c0e80901202404809012024048010060240480901202404809012024048010120240480100a0040439d01200c0180300601c0180300600c0180300e00c0180300e0240280300200c28801006004068028ee00c012ab00a014008010020040288500a0040180100a00402803006004028510060123b8050060140080d00a0114a801002004188008e60040280d002094028010d201400801000eac0280100a0340080f00a034008050020140080504e0040780500203c028008ea05c2881e64e1414185100a0440281b00a0125d80900600c018070046ac0180300600c0380300601c0485100200c0380100914a2180100601c018af0051cc018025ae0240181d00600c018070046ac0480303a00c0180300e0240180903a00c04807010c740080300e0040246c8ce0040180700603c01471006009c3 = true := by decide +kernel
theorem c528 : R 528 8 0x80700e01c0380701e03c0384300e00c0182900601c0380701e01c0780f13601c0780700e00c0380300e01c0d80f00e01c0080700601c0081100e03c0180d00e03c0580700601c0080691e0140280502a0240280500a02c0080100a084028050160f4008010060140280900a00c0480b00202c0180900a0241180500a0140034500600c0680301a00c01803002004008030020340180f00600c06803006004018010060040681100600c0280300200c0080d00603c2880300200c0080d00603c028030020340181b0020340080c9a201c0380500e01a3e8210960da408390560b08f80b00e01c0080500e01c0380700a0140380f00e0140180f00e0140280500a02c1080b02c87c1b80a8fe02c1c80b05602c1631900600c0180300601c011a500600c0180300601c0180300601c0185100200c0080d00e0123e80100601c0181f0051ec01802632014028010020040080500a0040080300a004018050060040280500601405805002034028050060140233900a0116b80700e01c0381f00e01c0380f01601c0180700e01c0380700e01c0380700e01c0380700201c0180706600955 = true := by decide +kernel
theorem c536 : R 536 8 0x80100200446801016004028230020140080501a004068010021640280100a08c008050020140680101e014008050020140080504e0040780b0160bc0580b00a0440581f00a0140281b046014088050193f40380700602c0380300600c0280111a004d68004420043a80b1ba004158010587ec0180300600c0181904a00c008050520040180101a00c07819006009d7803006004018010060040680301e00c0e80301600c008030020340180f01600c0c8010060640180f03a02c0180103202c08801032004068190815ac008010020540480100200c0280d00600400801002044018070020040380500a02402823002014008030020340480100e02403809002009b880301a00c0180301a034018250060040093b00200c0680101a0440180301a00c018050060040180101a0441f803006014018010060040682301600c008030020640180f00a00c0282700606c0080d0020328980301a0340185d006004003e500200c0680102200c0180300a00c0080300200c0780303200c0c8010220041380102200c0680301e0342081500600401801006014018010060040047900200c008010420040080b0020040080100a00c018010020141380300200c0580300a00c008050220040080900a014018010020040080d002001ce8010020440880104e004028050420140081100a0441e80507a004008010160040280100a044178050020340a80100a00402831002034028010160040583d0020640280100a0440281100a0125d = true := by decide +kernel
theorem c544 : R 544 2 0x40180301a00c0e80d00600c018010020040180101a00c0780d0060340180d00600c0080300200c0080d02200c07803006074028550060041180300603c0e32b0060040180101a00c0f80500600406804906004068010195ac0580500e00c0280d00a00c038070020040380700a0140280500603c02807016084058164460dc058bf01605c0582b0160b18c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160))) (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (cs c192)))) (appendSafe (appendSafe (appendSafe (cs c200) (cs c208)) (appendSafe (cs c216) (cs c224))) (appendSafe (appendSafe (cs c232) (cs c240)) (appendSafe (cs c248) (appendSafe (cs c256) (cs c264))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c272) (cs c280)) (appendSafe (cs c288) (cs c296))) (appendSafe (appendSafe (cs c304) (cs c312)) (appendSafe (cs c320) (cs c328)))) (appendSafe (appendSafe (appendSafe (cs c336) (cs c344)) (appendSafe (cs c352) (cs c360))) (appendSafe (appendSafe (cs c368) (cs c376)) (appendSafe (cs c384) (appendSafe (cs c392) (cs c400)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c408) (cs c416)) (appendSafe (cs c424) (cs c432))) (appendSafe (appendSafe (cs c440) (cs c448)) (appendSafe (cs c456) (appendSafe (cs c464) (cs c472))))) (appendSafe (appendSafe (appendSafe (cs c480) (cs c488)) (appendSafe (cs c496) (cs c504))) (appendSafe (appendSafe (cs c512) (cs c520)) (appendSafe (cs c528) (appendSafe (cs c536) (cs c544))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 8 0x8010020041180106e0002e80100816c028630020140880101a014188000b20043180104618c68801002014008050020140880101a0143183a0ae0040c801046004118530e6004318050c60bc688010460140882f0f20040682311214c000550022543180506200412852076004290390a60ec028630a400c0283100a0c43189f00a0c40884d00a0c40884d15e00c0180303a00c4b8020a600c06803006000288010060041280209e00c4a80303a2544480301a00c06803006004018010060044a86209a00c0f80301a0744480301a0743080303a00c0e8530e600c4a80104600c0e8530760081980104a044268030860344d8531be00c008950c60041280308614c0180112a1480080104a0041281500600c0181d0060340180d00603401803002004008030020340180f0060340180d01a11c0180d01a1340180d006034018010060040180101a0402580301e00c0c81911200c0c80301a074448050e600c4a80102200c0e80507600c0680102200c068530060040180112a08c268050060044a80404a00406801019e9c0780f01e03c0781701e1042180f0481240680f01e0382380f136734e580f0de10c5b80f12a03c0680f0362643781b0de07c378351960340783502e03c4d80d09a03c4d835086094218350852ec0280500811402854086014058050160ec0280b0220102080b02e0101f8050760143983b08e02c0280b00a02c0280b0220140680b0760d01e8050c602c398050e602c3980507602c3980505e02c1d8730aa0140683b09a14c2985207614c290390a62540583b00a0d40583b03e02c1d80b07602c1d80b07a02c1d81109a02c1d83a06e0ac018030060740181900600c018190060340080500200c0081900606c018190060740c84700600c018190060340580300200c008190600d40181b0060740181d006064398970060340e8610161cc0283b0021cc0181d006254010330a614c00803002094018430020640884d00607c0c8830160ec0f80b07602c1d8010320040c7ff00a0140203100a0d81780501606402827016014058050140b40202b00a0ec0283b07611c058050160641a89f00a0340581100a02c0280b0760d0148050c602c1b80507602c1d8350aa02c1a80501a0ec2680b06a0141d85204e014068530a614c2980b0760101280b07602c0c80b01602c1d81109a02c1d80b075e98118260400780e01a03220c130170740541d0130c61880883b0c60ec5b00e01a18c2083b09a18c1d86201618c1d82b0aa0ec2a8630de0ec4b86201205c3189a00c0100100107619c1d8830760ea68 = true := by decide +kernel
theorem c8 : R 8 8 0x80d116034060df01a1186e80d02036c0880d022124060d912a1340683b09a0340884d01a044268661ae0644480d09a0e85080d09a0443380d1101e83386312a0442680c08e0ec0c81109a0e80881109a044265290183540688b01a0306980d0203440880d0220fc060cf01a1340688909a11c0c89f01a1340886701a1340886701a1340c80d0760340880d01a1bc440780ca18c4a81107e0344c83b0320441f83a19a0441f81107d4fc080cb0220d86481107831c1e811078314080c307a0441883702219c1a85502219c1e96502219c0884d0ce1183b06307618c1e86702012c1e81106a0c41e8670680a41e83507a19c1e86707a0f2680c017c2f05d0b816e1985a0b21602ac2609f09a19c2684d0921183a0600ac134330ae0780d4330ad0ce1995580300600c0c80303200c0180303200c0680100a0040180103200c0d80303200c0e81911200c068030060640180d0321340080300200c008190602ac0181b0060344a8890161cc0189500208c0181d0a600c008030020941184d00606c0583b00a18c008110060340181b01a264058030022540500b00206400818f4e014028041520142a0a700a02c0280b0220105280b00a02c158041460141d8050760e85080b00a02c0c8050160440280d076134058050160ec1a09f00a18c0587300a1cc0280d0763440587300a1cc298530160ec2909d0a614c0583b00a0d40580b0160ec0884d0160ec0583b0160640583b07426c0583b0160ebd30990242584a09306c240478130a423429810114220430850a4208408160fc1f4298370a61c83d8470a614c298530a60442980d0a614c290780ec1d42983b0a61cc298730a61cc298370a60ec398f50a60348184d0a61cc298730a6384638530a637c298350a60d4298530a60d4290070a40e4298190a60d40884d0a41cc1d0710a60d4298350ae00c0180303a00c1b8020de00c068030060003606b00200c008250041a401837006070338470060340180d00600c2980300200c000640c41840181f006034398970060340e8610061cc0181d0a61cc298370021cc0181d00017c0884d0040cc008350221340184301a26c298e118e0002a8030020d4018430a614c298350a4014008350020942b = true := by decide +kernel
theorem c16 : R 16 8 0x4018030060709b1350060dc0180d03200085801006004128021cc3e07280306e00c0e0dd08e00c0180303200c06801006004018001a43205e80303e00c0e80303a00c0c81d1aa00c068550a829c4b80306e00411803038240478030001740180104a00c218010204c89812e25a004088022560041281107e0089480d0dc10c0180102c0b80e80104a004128af0060340180d006034061270060740686100a0ec0180d0020340884d0060340080d0221340180f01a104018030060740180d0060340c801000424008030020340180f0060340181d01a11c0180300200c00803002034080bb00603c0181d006074028450060dc008230060740980300200c0081900603c028030020a40201b0020340080d08200400801046004088010020143183b00a004028110020340081100208c088470020040580100a0440080d00a004028110782e40080d0021cc008230161cc0283b00a044178790020340884d00a1cc008230a6004028110004940280100a0d4008250160040583b0160ec02811002064028110220fc0081903048c0281100a043ff80101a004068002421888f8011860341b11c2344608b80101a0108a83a2260040680502e0440b8010d20980b8010020008810e21a0046110b000424028630760141d80100a05c008681ec38c008370021186d84700a0040280100a004020d018c2dc0081700a0dc0085500a1540083700a25c008221181b03505a0a20140b8000920140280502e0100a80502e014088f10060340180d0060340610700607406861006030821030060340283b0060340080d02205c0180f01a1040180300607406101006034018030020040080d01a0040680301e0307080301a00c0e80d08e00c018010060040180101a0405a80301e00c0e80303a0142a80301a0041180303820c018010060040680301e0140180101a0100980101a004068830020040081b0203fc008110020040280500a0040080d0220fc00811002044088470020040280100a004028110783140080d00a0440080d0020c40081b0161540081100a0f40081b002034088361020040280100a0440080d00a0440080d016004028110140b4028110143f40281100a0440281100a043b280301a0342680301a00c0680c1f600c4a80301a0141d80104e0040880301a00c068030060340180d01a0dc010f9006004000f700200c0680101a0441f80301a00c0680d08e00c018010060040180101a0406180301e00c0c80301a0142a80301a004088030181fc018010060040680301e0140180101a0101580101a004067e901c3d4370f301e104070eb02c3c44c80f0803bc3386802e0341f80f0820387680f01c3ac070e81cc3940780d0d038c0680e1c203c070d903603c0680f01a03c0d80e14603c0680e0f81a02c04e07e06a7e = true := by decide +kernel
theorem c24 : R 24 8 0x20141e80505e014428050ea0541080509e02c2780507a02c1e84f1ee0141e80b02213c3c8050220f4108050085b405805016014058050160440280d0160f402811016014058050160140516b00a0340516900a05c0a81502859c0a8142ca0541280b07a0541a80b07a07c0583d0160f40583d0160f41e1470160f41e8670160f40883f0560141e80503e014468052520541080508602c178431ee0141e80b0860141e8050220f41080500858c05805016014058050160f4028110160440280d016014058050160140592900a05c0583d00a0340a81509e0540a80b07a0541a80b07a0541280b01602c1e82f0f202c1e80b07a02c1e80b021ce40d81b0362140d84303e1d40c83f1920646481109a0646481b036068b08430360641f81b0820f40d81903457c0f8182ba06c2015a2b20640d82502e108ab1550860942181907e07c4183d03d2ec0680d01a2140682501a0440881107e0fc0883f01a1040680c2a60640681101a0441f80d082044068190185440681029e034208110185341283102e090a58302920941e86703220c1e1470312ec0180d01a00c0e80c27e00c06803006004008010060040680301e0307680301a00c0e80d08e00c018010060040180101a0406a80301e00c0e80d0c200c0680d08e00c0c80301a0040880028a0040880301a0040681107e00c0780d0de00c0e80303a0142a80301a00411803038264018010060040680301e0140180101a0101180101a004068570060340180301a0343080226e00c0080021e0040180d0020340881700603c0180d006034060df0060340180d01a1340180300200c00803002034080c100603c01819006074020a9006034008110060740181900450c0081100218c008110060340180f0185004b80300200c0080d00603c02803002034020210020340080cfd20709f81d0384d40e8222204341181c2020687f80c1d60743081d0c04f4e781d03a0440e82303a0406580d03a3540e8550461e09d8d10461e40e8610183ac1b09503a08c0e8110381140e810062044114fd0060340180d0044e40180d00a0ec0180d0020440180d0020340881700600c0180d01a18401803002004008030020340180f0183a40180d0060340684700600c0080300200c0080d0202fc0180f0060640180d00a1540180d0020440180c12600c008030020340180f00a00c0080d00807c0080d002033b2 = true := by decide +kernel
theorem c32 : R 32 8 0x40682101a030d980d0406c41080d0221f41081101a08406817042034061af0320340880d0220340884d01a100d68db032030d580d022030c818a3106140883e350698b4819252198d21a30220fc0883e9fa00c0680301a00c0680d10a00c0680301a0341080304a00c068010220041080102200c0680301a00c068030060340180300200c008030020340180f0060640180d00a0f40180d0020440180d00600c0280300200c0080d0461340580300200c0080d00607c0280300a05c0181b0020340080ce4602c1080b09e05446851042050d082104202c2781508a02c108150221143c80b020678ce81508a02c1019b0146640a80b02a02c0a8110160340a80b02865c0583b02a02c0a19502a0f0c980d02a02ca419101605c0a82520a0540a93902a05c0a8343005c40a81502a0d40a1550285940a81902a0d41e86702863c0883f02a0d40a14d05600c1280309e00c2e80304200c1285c31a00c0684f0f200c2e80309e0042280b0760841080108a00c128030060940180d0060340180302a00c008030020940181f0060340180d00600c0a85100200c0018b00607c008250220fc018250020940883f00610c1215702a0948280106200c0082500610c0a81502a0d42781700610c008250020942b8010620041180104e0041080106209c1080109e0142280b0420141882f1da004188050220bc3c80101a0c41f8010020c40080100a0040280100a0440080d00a0c4008190020040a80100a0c400805022004068043120040c8150020c4008250620141880104a0c0b78142ce0040a16502a0f40a8350020940283100a0c41814900a0c40883f00a0c40883f15e00c1280303a00c2e80304200c1285c30e00c0684f0f200c2e80309e0042280b0420041180304a00c018250060340180d00600c0080300200c0082500607c0180d0060340180302a00c008030006140181f02a0f4018250020940883f00610c1214b02a4e40180104a0c40082500610c0a80302a0d40184300209400824fa600c1280309e00c2e80304200c1285d04200c2e80301a13c1f80108a02c1080104e00c12803006094018190060340180300200c008030020940181f0060640180d00600c0a80300200c0018300607c0a83d006094008110060940a181006004188030020940883f02a00c0a83500610c00825002093a781f03e108bf84302e0842182103e1041217d0420940f17b03c5e42188303e1042181f04a07c1281e2ec5d40f86f08607c1a17304a07c1a86708455c1283f08452c1a171086090b784306a10a5d = true := by decide +kernel
theorem c40 : R 40 8 0x80301a0341f80301a0743080301a00c0e80301a00c0680304a00c1780105e0041080104600c0680301a00c0680507a00c0680102200c0680101a0441f80301e034208030060340180d032004018010060040680301e00c018050060040180101a00c0780b0060040180101a00c0f8050060143180303600406801019ef40683f01a1840688501a094068110220440680d0821840680c38a0640681101a044068190186ec0681101a0442680d02c65c1283104a0441f8251320f40c81107e0644181107e0441f48f0060640181d00606401819006174018190060640e8d50060340c83f0021140282100208c0181900600c0c80301a00c018190060340c1c300200c008030020640181b0060340680b0060040180103200c0d8150060040180103200c2180b07a0141880102200c068010320441f80303e0644180b00602c1a8022be0040c801031ffc0180d0060740180d0187040180d03a1840180d006034018250060bc0084f002084008230060340180d0060340180301a00c018010060040180101a00c0780507a00c0680101a0441f80301a0040681107e00c0780d0de00c0680d00a00c008030020340180f01600c008030020640181f00a00c0283b00607c0080d002033f48050ea0141780510a0143a8150420142780b09e0141080b02213c7b8050220841080b09e0143a8050086fc058050160640280b022014061bd07e02c0280a3760143180b00a01406811016014051ab00a0ac0a8150160f40a82502a0540582b02a0d40580b0160ec0515b0145ac058190160ec1e8670146e40883f0160ec05150ffe00c0680303a00c0680d07e00c0680d04200c0680301a00c108030ea014178010420041780301a00c0680301a00c0180d00600c0080300200c0080d00603c01825006034008110060340080d0206dc0180f01a1040180300a0340880102200c0080d006038ca85100200c008170045cc0280500a18c021590020340080cfa600408801046004088010220041380102201427805042014178010220140882f0f20040681107e004008110020040280100a044008050220040681107e0140880101a0040080b0020440080d0360140880101a054008050620040281100209402811002094058010145ac0583d0160ec0081900a0440281100a0440883f00a0440883f056004088010220041181110a004088010420040880507a0149480507a0040880101a044108010020440080100a0040280100a0440080d00a0440080d0220fc00801016004028010020341184d2920040280100a0440018300a04400825016004059290020640583d0146d40281100a0440281100a043a7 = true := by decide +kernel
theorem c48 : R 48 8 0x40380700e01c0381f00e03c038070060140180700e01c0f80701e01c0780700e02c0380300e01c0780701e01c0380b02600c0380b05201c0181900e02c038250420940b03306e090f38250720d41582505944c0180d0060340180d01a1840185d00603400811000754008110060340180301a00c0680301a0341f803006004018010060040680301e00c018050060040180101a088d980301e00c0c803032004088010220040880301a00c0780d02e05401801006004068030860140180502e00c0d80101a0040674f0060340180d0060940180d00a0f40180d0020440180d002034081e50060340180d006034068610060840180d0020440087d0020440180d00600c06803006004018010060040680301e00c018050060040180101a00c0780d02e14401801006004068022fe014018050fa00c0d80101a004067230060940182500617401821006034128d500209c0582100209c0182500600c1280300600c0c80301a004018010060041280303e00c0180303200c068150060040180036200c0f81434200c008310060041281107e00c218010220541e1e23c20040880304a00c218243be0540181502e00c2180104a0041277b0020340080d0007740080d016040ed1d90020340281107875c0080d00a0441e867002044008110007540087d0160840081100a0441e86700a0f400811002000e8805002014008050020140880101a01400805002014008050fa0040b80b0160ec0580b00a0440517d00a0140281100a0440884d00a04402810f2200c0680303a00c0680301a00c0681d0c200c0680d27600c1080301a004178010420041180301a00c0680d00600c0080300200c0080d00603c0180300a00c008030020340180f0060640180d0020440180d0020440180d0020340884d00603c0689a33600c008030020340117b00a00c0286300606c0080d002033d380301a0341f80301a0743080301a0341080301a0743080301a00c0680304a00c1780105e0041080104600c0680301a0941f80301a0140683d07e00c0680101a0441f80301a0040681107e00c0780d08200c0680d0060640180d0020440180d0020440180d002034081c500603c0686f00600c0280300200c0080d00603c0580300200c0080d00607c0280300a18c0181b0020340080d2be030e980d0c20345080d0da0943680d142044501d10da0443c80d0da090e780c39872c06810392034081c701a1bc0c80c37e0340880d0206bc0684833209418825022124121782da060b18490305840884d02054a9f = true := by decide +kernel
theorem c56 : R 56 8 0x102a0040080b0060140580500200c0380500202c0380b016028f580b0147a403805016028fd80b00a0440580300a0340580a3f202c048150420540b04312e0541c81502e0541581513a0540b4bb00603c0180f0061740180f00a030fb1f500603c008110060340080d02222c0180f00600c011f30060140180d0020440180101a044018030047bc0080300200c0080300200c0080300200c0280500a014008010207c4088210220582083702e0e40882b0224032e801062004008010160040280100a09c0080501a000f780b04e004028270020141380100a09c0080f00a0040280100a0040282700203c0580b0160a40580b05202c0f80504e088b68a10761241d84706a1ec1d8590764f41d848b2e0040080100202c008050020140080501a0040680100209c0280100a0040280100a0340080f04e1040280100a0040680500202c0580b05202c0281101607c028042d61d41d8170761541a8390760ac1d82d07605a9f80500a028f680a3d6014058050160440280b0320140980505202c0280b00a02c0280b00a02c0280b02602c0280b05204c0580b05202c0581f05202c0581105202c05819022100b382106a0581d83706a1ec1a82b06a05c1a816b2e0140280b066028f48050160140582900a02c0680501a0a44581300a0a405805016014058050160340280f016014058130160140581102603c0580b05202c05829016028b282106a0581c83706a1ec1a82b06a2741a816ad601c0d80700e01c0380700e06c0380f0060040180700e06c0380703601c0780503601c0181b00e01c0380703601c0780500200c0380703e01c0f80b01600c0380504e08c0c8a10321640c84704a0e40c8590761640c82cad601c0380700e01c0380703601c0780300200c0380700e06c0380700e06c0380f0361040280700601c0380700a0040d80300e16c0381b00e07c0580700601c0282700a0440180d00e06c028070322140c82b03225c1a8390320ac1d82b0320b2f7 = true := by decide +kernel
theorem c64 : R 64 8 0x200c0181300601405213006014058290060140582900600c0780b00a0140280b00a02c148010060140680500200c028010060140282700a014028050020140680a42202c1080b02c16c1b80b0f602c1580b13a02c0b55500600c018030060640180100a09c00819006004018030060640180301600c0080300200c0180301604c008290060040180103200c0c80b05202c058290160c4d4831054154be83041e0d4158311c60c41551300e01c0380703e01c0380f00e01c0580700601c0380700e01c0380700e01c0380100e0cc038030048340182100605c0189700605c018390560ac0182c79201c0380708601c0380701e00c0220500601c1780700e07c0380f00e03c0380700601c0180700e03c0380f00e01c0580700601c0381f00e07c0180d01482c0180d00e07c0520100e00c0f81900e02c0382430e0940b05312e0940b8250720ac158250598c40380702601c0280a41200c0380f00a0290380700a02c14807016014052050060140280b0160140180300600c0080500a0140280501480c058210160582889701605c058390160ac0582c94a0140280b066029008050160140580505202c0281300a0a405805016014058050160140580501604c058130160140580b05202c0580b05202c9c9a706a05c6f97f06a1ec1a82b06a05c1a82c9760040080102a0040080100600c001f30020040080102200c0380100e014028050020140080300a0340180101a02c058070020240288500a1c4020450087fc0a87b00a0ac0289d00a05a4780100202c00805002004028110020040281100e004078010020040180300200c0380100c7b419807002024021fd00a1d40281700a1540b83900a0ac0289d00a05a05 = true := by decide +kernel
theorem c72 : R 72 8 0x201c1983300e1dc0980702601c038030160640380701e04c0581f00e00c0280301603c0380500602c0980301e04c0981247204c0985104214c3885248214c1b85244e14c1c85305614c164a500e01c0380700e07c0380f00e01c0180504e00c0380700e07c0380f00e03c0380701601c0180700e03c0380f00e01c0581300601c0581f05200c0c80701602c1282104a0582f8370488dc1283906a0ac128e4a5201c0380700e01c0380700e00c028270508fc0180700e01c0f80700e01c0f80701601c0180700e01c0380703602c0980300e00c0f80700601c0580b04a084129831c20dc1222504a4441a95d04a6027380500a0291e80a476014058050160141480b00a04c028290160140582900a02c0280b00a02c0280b0248e405813016014058290160a40580b0160a4059050ea0d4158c70aa0d4888350560d4158350593f40180300600c018250060640180300202c1d8010060041280303e00c018250060940181900600c0a80300200c0082500607c018350060640180302a14c008030020940183b002094182370060940a82506a0041880300610c1282b02a0540a83504a05c0082500209412234d6a0640c8244660940c8304608bc188190608b40c840456061148250320d40c8310320c41f8190820d40c83444e0d40c83107e0ec3783444a4441283041e0941282a4460d41a83502c8841883f0608790e21aa2600c018030060640180b00600c0081900600c0080d00e00c0780300600c0180300e00c0180700600c0380300e008f68330020010c8010420040b80106e0043d82b0560044e80102d1e4018030060940180100a0040c80300200c0781d00600c0c803006004018010060040180300602c0180103200c0080300202c0821642a0040181f0320040181f032104051eb006028f480b062084188160ba0dc188170560ac1889d0622c2ec = true := by decide +kernel
theorem c80 : R 80 8 0x4028324d2009338124ca04c028050260a401807016014058130160140580b02602c0680b02604c0981300c64c108530e21493185320614c3d85305614c0b85305902c0380700e0193080700e03c038070160cc0180700e01c0380702a01c0380700e01c0380301e01c0323d0060092f80304200c2580306e009198030720ac1580305902c0380700e10c0380700e07c0180504c95c0180700e01c0f80701e01c0780700e02c0380300e01c0780701e01c0380b06600c0380703e01c0f80301a02c0825a49e00c0680703e0291d8070060640380b00e090c68250941bc1b8244ba0941c82b0560941664700a01c0983300a0292d80300e03c0280a4b201c0280b0520140580501495c0180500a02c1480b00a00c0180500200c018050ee0140080d00a0140280500a01405255016084058160da0dc052310160e40582b0160b2aa80100094c3b8044a2061278010089340f80100892c008010020141481500a09c1480100a004188050520040980104e0140080500201400805002014008050020141380500a09c0224848e0ec1083b02c1ac1b83a45e0ec1c83b0596b40380700e01c0980700e01c0380700e01c0380f00e01c0780700e00c0980300e01c0180f00e01c098030060840184b0060dc012450048ac018390a60ac0182c7ea01c0f80700e01c0381f00e03c038070060141380300e01c0f80701e01c0f80701607c0380303e01c0380f00e03c0380702604c0180700607c0688700e07c0581f05200c0c80701602c128a104a120338470488a41283906a1641282cb8601c0380700e01c0780701e01c0380300600c0380700e03c0380f00e03c0788700e01c0080700601c0380701e0040180f00601c0381b00e07c008270060640180d00e03c0580700601c0080701a2140684b01a25c0624306a0e43182b01a0b2f7 = true := by decide +kernel
theorem c88 : R 88 8 0x4028045420cc0280a53e0140580500a02c1480500a0140583300a0294e8050160140280b02202c0280500a00c0026700a014028050020294d80a33e02c0b08b06e02c3d80b05602c0b80b0592ec0180f00603c0129900603c0280c52ca540180f0020440180d0020340888b00603c0180d006034012930061a40280c52200c0680102200c0680102200c068030049c40280300200c008030020040080300200c0280504e014028010020414781033a0440b08906e05c3d811056044166f700a01146833014a2c0280b00a02c148050260141480b00a02c0280b0520140680b00a02c0280b02602c088124ca02c0280b0520a40580b05202c0580b05202c082890420d40b08706e0d43d8350560d40b8351394fc0680c50e1a14228301a044068111160342e85c4de0a42e81101a0440682904e09c2e8270ba0a41423f0520a4088105020843381610a0dc0b87b0ce0ac3382c7ea0140281300a0140527f00a02c028050160a40380501e02c028030060140680500e0140180700201c0380500a0140380a4fa02c1080b02c20c1b80b0f602c1580b02e02c4e44d0160c93d80300604c2e80501600c0380100e02c0280b02600c0580d00e04c0780b00a01c09813026018cd8210a61c4298370a49e42987b0a60ac298170a60b1fa80507a0113b2750149cc0280b00a02c068044e20a13780b00a02c148050160a40280b0520140780b0520140581302604c0582702603c148870260140581f05202c0582901602c05829016068cc8a106a1203d84706a1ec1a85906a1241a82cbde0141926d02600c018130ba04c0281300601c058050160140980b00201c058130248e409813026018ca8210a61c42926b0a60dc2987b0a60ac298170a60b1ef = true := by decide +kernel
theorem c96 : R 96 8 0x80d01a034062ca5920e96381101a0441f80c58a0340684d0320340880d0220340884d01a1044a80d0761343380d02219c0680d0de131352410c62540883f12a2641d83b07426c2681107e0441f4d100600c0080300202961803002014138030020141380300603c008010020140280100a044018010020040180101a0040180900a014008050020040080d008b040282100a05c028970160e40282b00a0b402816a520140280b00a00c0180501a01401807014afc058050160140180b01a00c0280d0160140080700e0140280500e02c1080b1fe0295e09906e02c3d80b05602c0b80b0590840581501602c0a2af01600c0180a5260293b80b00a02c1480300e0040380b00a02c028030160340280457602c0280701602c0580702a2340a87012c2540a2b902a1ec0a82b02a05c0a82c94a0cc02833014adc0280b0660040582700e0cc0780b00a0540583300600c198684ea00c0380100e0191e83306601c282b50a2084288161260dc2887b0560ac288170a20b21b81500a00401805014a440580b00a02c0280300e02c0280a56602c0380701602c0580b016029588030160340580a52e02c0580b00e0541081502c2441b81517e0540b8150560540b81505929402805014abc1980b00a02c0280c53a02c0227b0089cc0580501601405805016014052ad0149b4052690160140580a554aa40580a54ca794a80b014a940580b0147a4051a104205c0b08f06e05c0b82b05605c0b8170595ac028050260cc0280a53e0140280b0520140580500a014058010060140680b00a004018010060140280500a004052a30160840581611a0dc0587b0160ac058170160b210 = true := by decide +kernel
theorem c104 : R 104 8 0x200400801002004052e70020140080100a09c0380101e0040180300201c0080700601c0080f00e00c0080700201c022e500a1d40282b00a1540583900a0ac0282b00a4021b801062004008005c4b8400805002014068005be0140081304e004028270020141380100a0040080f01a01400813026014138125ba04c0980500a014138050346fc5083b0b20e8508490720ec2c83b0b20ec16529002004008010160040280100a0340080d00a0040080104e02c0080504e0040280100a0040080f01a0140080b0160140880b03e02c0580500a014138050346f43a83b0560ec2a8350720ec1583b0560ec1651300e01c0380700e07c0380f00e01c0780300a00c0380700cb740380f00e03c0380701601c0180700e03c0380f00e06c0380b02600c0380b02201c0f80303e0342080703e02c148070060640380b00e0941082502c2744b8245b6094ad8350560941661b00e03c0380f00e03c0f84100e03c0180f01a1040380f00e01c0380f00e01c0380100600c0380700e03c0380700601c0180700e01c0080700601c1983300601c00807018b640682101a05c0683702e0e41582b01a0b2aa80700e07c0380700e01c0380700e01c0380700e07c0380700e06c0380701e00c0380700e01c018024da00c01801064b5c0180700608401817004b2c018370060e4018170560ac0182c91e01c0380700e06c0380701e01c032d500e01c008af00e01c018af00e01c0380700e00c0380700e01c0380300e01c01803004b4c018750061c4012c90060dc0187b0020ac0182c8c601c038030060340180701e00c0180f00e009682cf00e00c0085d00e00c0180d00600c01803002004018030060140180100600c008010ee00c002cd00208400871000b1c0083702e0e40082b0020b273 = true := by decide +kernel
theorem c112 : R 112 8 0x20340680d01a0940c8306060440681109a0342084d1b60340684d0320340880d0220340883f01a1044a84d1120341d80d0220340686f1120d41283104a0944c84d0760940883f07619c0883f0220fc268daa260040080100600c0080700601c0080f0020040030100a00402801006014068030020340280100e00c0080700201c0287500a12c022ff00a1540583900a0ac0282b00a0b21b8010020017c80100600c002eb002004008010020041380700601c0080f00e0040280500a00c0080d006014068030021740280100201c0080700a2140284b0082a4022fd02e0e40282b00a0ac0282c9ce0040080b0020140080500200400803006004002e300e00c0380101e01c0080100e004038045f60143a8050960142a817072014158050560141639c5f200400803008b840280100e00c0380b03e0140080700602c058070160140580a5ee00c0280d0160297a80501602c03815042054250a712e0541c81502e0541581505605416463002004008010020297980100201413801002004008050020140880300a004008010060040680300201400805002004022f100a0840282b00a1540583900a0ac0282b00a0b2268010020040080b002014008050020040080500201408805002004008030020340180300201400801008bbc0282100a12c028550160e40282b00a0ac0282c7be00c0780301e00c2e80301e0117680301e0040880301a0040880301e00c018025d600c0280301a0040880300204401803004b7c0080300200c0080300200c0080300200c0280500a01400801020ba4088210221285283702e0e40882b0220b2f7 = true := by decide +kernel
theorem c120 : R 120 8 0x40789b01e03c0781f01e0319080d01e07c4380f01a21c0781b01e09c0780d01e0a40f81903e09c0d1cb1421342484d08e27c1c8590b21341638701e26c0780f01e07c0780c63e0340781f10e03c1388701e21c0d80f04e03c0680f05207c0c81f04e068e48a109a1242684713e0e42c85909a0b1ce803004c740180701e01c0380300e00c0231b00e00c0085d00e00c0180300600c0080100600c0080300200c01803002004003190020840081700205c0083700a0e40082b0020b23180700e00403801014c5c0380100a0a40180701e0040282900e004008010060040680100a0140080300200c0031300600c0280100600c0d8010060118a8050420140b80506e02c1c80502e014158050593f40780f01e03c0f80f018c4c0680f01e03c4381f10e03c1380f01a03c0d80f04e03c0680f05207c0c81f04e068e182109a4742683713e0e48e91d09a0b1e480701e01c0780701e01c0780703e01c0780301a0098380301a01c0780701e01c0780700e03c0380700601c0180700e03c0380f00e07c0381b0060340180d0060340380f00e01c0080700601c0280700601c008070187040684b018c44068550320e41582b01a0b33980f01e03c0789b03603c0680f01a03c0780f03e06c0630f01a03c2180f06203c0680f07a07c0c81f06206c4581661a084458551920e41582b1160b1d980700e00c0130b00601c0780300e00c0230900e00c0085d00e00c0130700600c008030020040180300600401803002034018030060040030500208400817000c0c0085500a56c0082b0020b25d = true := by decide +kernel
theorem c128 : R 128 8 0x201c0780701e01c0f80701e0041380701e00c0680701e01c0780700e03c0780700e00c0180300e01c0780700203c0380301e01c0380701e001718070060340327500e00c0380100e031a580d0da0342580d08e1241c8590b2034165ad00e07c0380669201c0380f03600c0280300e01c0f80700e07c0380f01607c0380303e01c0380700e06c0380f03cd197080700601c0527300e00c0c80700603405810688d0c0180d00e07c0580704a1b4128481ba11c1283904a1242c85904a0b30280701e01c0780701e01c0780104e01c0780301e0344380701e01c0780700e01c0380f03600c0183100601c0380f00e0040780700603c0380700e0040380300e0140380300e0040380c6820345080d092034238190f60a42c80d0596b40180d00600c018030060042e82700200c0180d0060140d8030020340180f002034018030060140080101a00c0780100602c0180101a00c0f8010060140180101a00c0d8111420442c81108e0c41c83b0b20442c8110595ac0133f00603c0185d00603c0233c674ce40180f000cdc1333500603c013330060099880300a00c188010ba09c0082700601193803000c940180063e00c0080300200c0080300a0141380500a0040032e6587443684909036c238490721642c84905986c0380f00e03c0380f00e03c0380f03ccac0380f00209c0380f00e03c0380701e01c0380700600c0180f01e01c0780700203c0380301e01c0380700201c0180700a01c0180700201c0632901a1b40684901a11c0c8390b21640693cb5a03c4d80f01e03c0f80f018c9c0680f04e21c0788701a21c0781b01e09c0780d01e0a40f81903e09c0d1cf1421342484d08e27c1c8590b21341639d0020c40080100202c008050360019280501a0019180500202c1380100203c1380504e0040280100a09c0080f00a09c0080f00a0040582901607c0582901607c0580b00a09c0281b00a09c0281a39a2841d85907611c1a8390761641d8590760b302 = true := by decide +kernel
theorem c136 : R 136 8 0x201c0380700e01c0380700e01c0380700e01c0380703601c0380f00601c018064f600c018006d8dac018070060840184b0060dc013630060e4018170560ac0182c81601c038030061740380300e03c0180701e009b436700e00c0085d00e00c0180300600c0080100600c0080300200c00803026001b28010420042580106e001b0817072004158010591e40680d01a031b180d020d840880d0220fc0688701a0344484d0320340880d0220340884d0cc35c0c80d0760340880d0221345b27848a18c4a81109a0344d83b0320442681916e0441f81107d2ec0380f00e03c0380f00e01c0380300600c0380701e01c0080f00e00c0780700e03c0380f00e06c0380f0060340135f0060340380f00e01c0080700601c0280700601c0080701a0840684901a124068470320e42c85901a0b2c0803004d740180701e00c0380f00601c0780300e00c0235b00e00c0085d00e00c0180d00600c0180300600c0080100601406803006004068030060040680300600c0080300200c00803002001ac8010420040b80102e00423805072004158010598140380f01e01c0780701e01c0f80701e00c0680266600c0680701e01c0780700203c0380301e01c0380f00e03c0381f00e03c0180d004d5c0180d00e03c0380700201c0180700a01c0180700201c061d301a12c0635501a11c0c8390b21640682cc0a07c4d80f06226c0780d13603c0780f03e03c0635301a03c0d80f06203c0680f07a07c0c81f06206c458486a2284458471920e42c8591160b1c380701e01c0380f01e019a48070060099880300e03c0380f00e0040780700603c0380700e0040380f00601c0381b00cd3c0180d0061740180d00e0393b80700601c0080701a2840684b01837c0634d0920e42c85901a0b2b5 = true := by decide +kernel
theorem c144 : R 144 8 0x801022004088007420043e80b020e79ce8010220140883c73600408801002001cc801016004088050220f40283d0020040681109a0040032f00a0040280100a004028110020340280100a0040280100a1f4008170160292480b0160140880a72e041ca80500a0140881109a01408805022041c9739022041c888d0f8e3c0887507a1e47b81107a3dc088111161e1b235865a0f18c83d0220f40883d07e04420314608bc1662c10224a1c638b02ca892a24642080c1e816710e19c238307a0f41e8830f20f43383d07ce01bf56b00e01c0380701e01c0780701e01c0380300600c0380701e01c0780701e01c0780f10e01c0380300e00c0380700e0040380f00601c0780703601c0780104e01c0780301a01c0781300e00c0380100e0344280d0960308380c6fa05c1c8630560341661b00e01c0384300e01c0f80701e01c0f80701e00c0280303e01c0380703e01c0d80701e01c0d80701e00c0380300e01c0d80701e01c0d80701e02c0380300e0293f80703e00c0c80703e02c1480a6f600c0c80703e02c038250420940b10506e0945f82502e0ac15825139a7c0780f01e26c0781f01e0340680d08203c0780e65606c0780d01e0340781b01cb9c0780d01cde1bb81903e0440d83f0420fc0b10306e05c5882b0560fc803df00e03c0380700e03c0380f08626c0380100e03c0380701e01c0380f00e01c0180700601c0380700201c0180700e01c0180300603c0380b00e00c0380100e0344280d3a60308080d042094e89ab3560348051301a0340688501a094068110220441f87901a0342086101a0319481901a0440681101a0441f80d082064062e501a0440681107e0340b27d04a0c41281107e091ba83e6e60f40c81107e0f1b881107e0fa7e80701e01c0780701e01c0780703e01c0780301a01c0780301a01c0780701e01c0380f00e01c0380300600c0380700e03c0380700601c0180700e01c0080700601c1980700601c00807018dbc0693b01a12c0683702e0e41582b01a0b2e1 = true := by decide +kernel
theorem c152 : R 152 8 0x20140280a76215c052a700a0340c80b03e0140628511602c0280b008da40233b0160440231b01606c0280f01601405805014c5c023090160a1e780f014b4405805014a7c0581e4b20290980a40e02c1480a7989692780b05202c0f80b01476c1081702c4641b81717e05c0b82b05605c1670d01a031dc3af0d0a9c062830220340880c6ccd699c81079604406811018f21e32f259cb0c0629e788f09e03bf022040ec82102e0588b83702e05c1582b02e0b1fa80301a00c068030ba00c34805018ef1dd80301a00c0180275a00c0280301a0040681100204401803004cdc0080300200c0080300200c0080300200c0280449601402801002041cd8110420440b11506e05c1c8110560447458101a031db86874a0340880d0220342e85c66a0442e81101a044068290ba09c2e8270ba0a414829052044081d704219c0b11306e05c1c86705619c743b300e01c01807006029dc807006001db80700600c0180301600c0180100200c0180300600c0680100200401801006014003910007540084b000444003b50160e40082b0020b22680301e00c0180301e029d93b075e00c003ad00603c0180266200c013ab00200c0080300200c0080300200c008030020141380102200c0081100602c0582901602c008007322340b87021c431d482102e3741582b02e0b2b580700ce9c03805014a9c03805014e940380b0060140280b0160140080300200c0280500a004028044a20040280a71e02c1080b02c42c1b80b07202c0b80b05602c164210060340688b00600c0180274600c0080d02200c0080d02222c0180300600c0180501a0640180101a00c018030620140180100600401801002004018010060140283100a0140080102208408875022058848370521ec0882b0220b2d6 = true := by decide +kernel
theorem c160 : R 160 8 0x80700e01c2180700e07c0380f00e01c0180500607c0380700e07c0380f00e03c0380700601c0180700e03c0380f00e01c0580700601c0381f03e1040381f0160440381f014a940380303e0640380b00e0941082502c4ac4b82502e0941c82b0560940b63100e01c0380701e01c0780701e01c0d807006009d180300e01c0780701e01c0780701e03c4380700e00c0380300e01c0380f0020196a80300e01c0d8070360041380701e00c0680701e04c0380300e0040380d10a0342580c24e031f18170720ac1580d05991c0680d01a0341283f192034188110420440680d0820fc0680c6820940683101a0440681107e034208190320d16981101a0441f80d0de0d41283104a090ef83f07a0940883f07a19c0883f0220fc1f3e09fa01c0380700e01c0f80701e01c0f8070060141382900601c0380703e01c0780701e01c0f80701601c0180700e03c0380f00e01c0d80b02600c0380b02201c0f80303e0648d80703e02c148070060640380b00e0943a82502c4941b8247be0949f8350560941665d00600c0180301e009ea3d300600c0085d00600c01803004f74018030060040080300600c018027b600c0080300200c008024a6001d080104200425800242001ec8170720041580105923c0180300600c3480301e00c063a70060040180100600c2e8030ba00c0780301e17443801006004018010060040180100603c008030020a40180f00209c0180d00209c0180f02604c09813002000ee8850c612c3111f0c4f5c0b8390c60ac3182cc0a014023d50ae00c0280d00a029de8050160140180501a0140180501a0140580b00a00401801006004018010060140280449a0140280500a0112880500a029cf80b04202c0b11d06e02c5f80b02e02c1580b0594a40180d006034013d30061a40080d020eec0180d00600c013b30060140180d0020340880102200c0180267a004018010060040180100600401801006014023d100a01400801020e74088210220588d83702e05c0882b0220b2c0 = true := by decide +kernel
theorem c168 : R 168 8 0x201c0334900e01c2180700e01c0d80700601c0180700e01c0380701e0397c80700601c0380703e07c0380701e07c4d80301600c0381455e01c0182500e00c0a8307f8fcc018070860540385d02c4d89a85d0421741c85d02e0ac1585d0597640380700e01c0580700601c0380700e01c0380700e01c0383300600c003fa7e200c0380282600c1080309600c1b80307200c0b82b05600c1638700e01c0f80700e01c0780700e01c0380700e07c0380700e01c0580700601c0380700e06c012ad00600c0040c80e00c0380304200c2580282200c2a80307200c0b82b05600c1646300e01c0380f01e26c0380f00e03c0780700e01c0180300601c0380f00e03c0380701e039a380700e00c0380300e01c0f80701e0041380701e00c0680701e01c0d80700201c0180d00cacc0380300e0040380d0420342580c81e0342a8170720ac1580d05991c0a80700a0140080500a02c038070160140280101601c0540d0160040580a54e01c0580a81601c0580a556004058050160440580b0160140a82102a058998370290240a83902a05c0a82b02a0b2688010020041880100a0140080d01a014008010020440280100a00402811002034028010160040280100a0440040700a0040540500202a0180100a044028050220140883d0420f40b13106d001ff83d0720f40b83d05955402805014ff1fd80b03e0140680b00a06405811008944058046da011a280b01e0140780b00a02c0880501a02c0280b0ba0cc0780b00a0297b8325ae02c0280a788a594a80b03e029fc81111602c0f80a560aa40581901485c0580a3f602c081e304205c0b12f06cfd9fa8170720ac15817059c8c0680d030fc9f88104a204406841022031b580c6860440681101a044063ee7da04406811018f31e18187d4fa40c81042a040f082102e058968367ccf940b83902e0b210 = true := by decide +kernel
theorem c176 : R 176 8 0x200c06803006034068030ba00c008007520040180d0020340881700600c0680301a00c0680c86e00c018010060040180101a0421a80301e00c018050060040180101a088d980303200c0c8010220021980102200c068150060040180104a00c078050060140b80303600406801019b840682101a0340688b07e0941080d020ed41081101a084088170420340634d0320340880d0220340883e862754068410320317e80d022034081e506cae41283104a0c44f80c85c7fc0c42d0ce0644181107e0441f53f00e01c0780701e01c0780701e01c0380700600c0180700e01c0780700e00c0380300e01c0780701e01c0d80701e00c0680701e00c0680701e01c0380100e00c0383300e00c0380100e0341080d0960321580d06e05c1c82b056034165c300e01c0380701e02c0380300e01c0380700e01c0380700e01c0380700e0cc0180085200c0380284a00c1080309600c1b80307200c0b82b05600c163b300e01c0384300e01c0380f00e07c0380f0060140180700e01c0f80703601c0381b00e03c0180700601c0380701e01c0d80701e02c0380300e0295b8070060640380b04e02a1380301a01c0f80b00e0941082502c4e41b8250720940b82b0560941661b0020040580100e004078050020040080300600c0080300601c0380100e0040380100e012118050ea014258050aa05c1c80505601415805058e1c0180d00603401425006034024230060340081100603401803006034068030060040080100600c0780c1d200c0180d00600c0080300200c0080d00603c0180300a00c0080300603c068170a200c008030020340142100a00c0080d00907c0080d0020331880d01a0342688b01904c068110fa0440680c2822140680c6960640681101a0440681083a03420819018bec0681101a0340b41a5689790c20d0220fa0c8983fa0640883e82d0540883f0220fa5d = true := by decide +kernel
theorem c184 : R 184 7 0x201c0780f08201c0780700e03c0380f01e01c0380700600c0180700e03c0380f01e21c0381f00e03c0081100e03c0180d00e03c0380f00e03c0380700601c0180700e01c0780060201c0180d00cafc0380300e0040380d0420322180d096034238170720ac1580d059a240180f006034018030050f4018050060040680300200c0180f00603c0185d00603c0244100603c0081100603c018026be0040180101a00c0080300200c0080300200c02805062014028010020443a81087e044d61450aa05c1c811056044165ef01a0341f86101a2140682501a0440881101a0441f88301a0342481901a0440681101a0441f8a90320317f80d0220340884d01a1015e8250620940881701a26c1e81907a19c0c8830220fc0883e9a201c0380f00e01c0780f00e01c0180700601c0380701e03c0380701e03c2080703601c0180287a00c0380f00e01c0080700601c0380700600c0180701601c0180700201c0684b01a2140613f01a084128390560ac0682cad601c0780700e03c0780708601c0180275600c0380f00e01c0780700e0040380300e01c0380100e00c0380703601c0d80301a00c0680301a01c0780b00e00c0380100e0344280d0960309e80c86e0941c9412820341655500e01c0380f03626c0380f00e01c0381b03e01c0180104e00c0380701e01c0780700cd3c0380700601c0180700e03c0380f00a0a40380f00606c0c91b00e03c0381b00e0140380300e0140381b00601c0d80500e0643a81902e0621d1430aa0640b83b0560641667300601c018027ba00c0180b00600c0180700e00c018030060340180701601c00807006004008030020340080300a00c0088d0021c4004390004ec004330160e40082b0020b226 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 8 0x65828190318620c30520d06083507c2f85e0ba1720d05b0b50742cc1a83b06a0ec1a83f0761041a83b06a0ec1a0b106a1985786f06a0ec1a09a1320d41a08506a0d41a07506a2082582102e0580983702e1ec1582b02e05c0b82cb5a07c0f84215a1085581f08210c0f82415029c1281e14a0785184313607c2084303e0d40f82503e0d05081f0820d40f83413e0d40f82413a0fc6d8420de0d04d099048234218350681241081702c0441b09612a05c1c82b05605c165ad032064120930482440c83011e0c44f8190620fc0c84112a0644f8250320c40c8310320c41f8190820940c83512a0c44f8190620fc0c86f06a0904682513227c1a07704a0d03a8350cc11c1091502c03c1b9150f60ac1591513a4540b5c303e07c2108b0842240f84108607c1208704a07c6581f13210c4d81f08210c0f82503e0940f8430de07c2084303e0d46582503e0d4338420de0d04284304a2644f8350841141090f02c0344b90f02e43c1c82b05643c1656b022040410800fe0441e81107a19c0883d07e0403e8630c41ec1e86307a0441e81107a0fc0884106a18c1d8630760441d0790c61bc1a8350681dc1a8340ea0d44c83d0ce1e01f8752120580385502e1ec8482b21227484816b0206c0d81b03610c0f81f10606c208190220640d81b0341cc2181b03e20c0d84107a06c0c81b08607c0f0710361041d86303206c218990841bc1a83504a10c1e8670f2324468c9054014be817072324159090563241655507e0841f9c80da210358200d20841f8751521d03382115259c1f8200c8188308c80be2a41f8a907e2a02e83f2ac1682c0560a814c1f05009c1340b04a090118228a902c1082003f1900f40b8c80762a4798a80714f81b84c0680c81883605c0b0150291ac098128160440845383714e1180f8472b229c6b8a71ae29c6b01c0340645381602e0dc5385402a154538371ae25c539c60240400700d1ae0580500800c0146b8160040046b8171ae3cac0 = true := by decide +kernel
theorem c8 : R 8 8 0x40784110e36c0784101c4640788701e03c0f80f01845c0680f03e1bc4c8db01e1043186f0ce36c0784101a1bc1f8db01e1040786f0de06c5b80f0de0342680f0de0342680f0de06c0786301e0340783b03e0640f86303418c108a702e29c0b8a708e5641c82b05629c1669e22844c4311021c4308510820e130828982061b8800ff0de1307e86f1321b86e86f09a1b8590a313e2603d0720c22842484803e11c248390b21642482c79203c2080f08203c0780f01e07c0780c1f60340780f0de03c208630ce03c2080d07e03c2080f01e1bc0f86f1060640780d01e06c0786301e0340783b03e0640f86303417c108a702e29c0b8a706e5641c82b05629c1655503606c0d81b08606c0f8830361041a0f903206c0d81b13210c3781b03e20c0d86f1303dc4a81b03206c6586f0de0d4658190360d41a8250860d43383513e0641f81b1360d42105b04243c0b01706e43c1c90f02e0ac1590f05965c0780f01c3d44d0f301e1040780f03e06c0c0f101a03c0784101e1040780f0de06c0780d01e034078630ce03c2080d0de0fc6d80f08232c3786f0c603c0680f07607c0c81f0c60782c82114e05c530ef14e154ac95b0560ac5382cb583b4130ea1d039c1483a1ca0ec1f0e21c20e86f8630c43741d8630762dc3183b07e18c200db1b60ec318350c618c3784d07618c1a83507619c1a0d906a0d41d83b0741e41d8820ae1d41582a02a1540b8390560ac1582b0560b2cb80f01e03c2080e1ae03c070d41a61886880d01e03c3780f08203c0786f03603c0680f01a03c6589901e1040683f01e1046580f0c61bc2680d09a0385809f12a32c318620aa0845387114c33c5383702e0e41582b14e0b2b580d01a0340682501a0406681101a0441f80d0820340684d0320340880d0221340681107e0342084d1b60640683b01a134068410c20d41a83113e0940883f04a2641d8190741e41d8660a62146b8171ae25c8a8390560ac6b82d1ae05ae1 = true := by decide +kernel
theorem c16 : R 16 8 0x80e2ee03c07887136108af80f0184d89a80d01c4940780e22203c4d80f0805d46d81b01e0340780d01e06c070eb01e0340781b106078b980d07c5c42680d07e03c200c9086094210830341b4428170940d01916e2da05c1c82b05605c165d901c5ac078402d059c078402ca19c070d701a0fc0784101e03c078871345740780d0d20340780f01c43c0d80f01a03c0680f0360387480f01a038630ac1242284081a2c45803582102e1281883702e0e41582b02e0b2aa81f03e108af15d03e104418242660940f11f03c4342181f08620c0f84104a07c1281f08607c218822b4560730d504a078620c30860904884304a0f8ab1542a45441283f0845383f8420d20840b81605e0dc0b83902e05c1582b02e0b2e180f08203c2080e29a03c208110ce03c2080d0820fc6d80f08203c0780f01e07c208830320309880d01e03c0710b03e03c0c80f01a03c0d81b05034c0680f05207c0c81f02207c1f14b07e1d41f81605a0dc0b87b0560ac1f82cb2e0340680d01a0940c81109a19c0880d01a0308482501a0f40681107e0342081101a0d40c83b0c60441f80d0de0440683504a0441f8242920c41283d0320441f8191062a43a8a90540ac2a817072424158a90562a41655501a1040684028c514340d62845009f13d01a1040813b0cc4e40684101a0309b1350d04cc06131022134338110ce0308e11620e0407d81101a044060f81e0390680cd018300540a611c21c0881025c4b03382102e0581483702e0e41582b02e0b30280f08203c2080e25603c2081f0804a09380f0820443380f08203c0780e24a03c0f80f01a0340684108203c0710503603c0680f01a03c0d80e1be03c0680e16e07c0c81f02206c1f12307e0841f81604e0dc0b8390560ac1f900b2e03c0780f01e03c4d80e24047c0780c23a0340780f0de1bc0d80f01a03c0680f03603c3180f01a03c0d88301e1bc0683f01e1bc0683f01e1005a0a512a32c3181a0ca0845384b14e0dc5311b02e0e41582b14e0b29f = true := by decide +kernel
theorem c24 : R 24 1 0x80f0821040717701e07c0780d01a0340780f01c4640d80f01a03c0680f01e26c0717d03620c078b701a0fc0617b01a0fc078410360387680f01a0386581f03207c0881b07e0841f84b07c5e01b83702e0e41582b07e0b2b5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0x311b40b81602a050098128f20440800f01d28806c799571e65580c0160280480895601c0300500800c0100182102e0580083702e0e41582b02e0b1d9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [9, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12367917020337111040 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129088__k13

open PEqualNP.Outside.V_meta_129088__k13 in
theorem PEqualNP.Outside.V_meta_129088__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12367917020337111040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12367917020337111040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  · apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
