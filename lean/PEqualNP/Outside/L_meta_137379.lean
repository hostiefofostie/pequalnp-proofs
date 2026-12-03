import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137379_aux
open PEqualNP.AndCount AndCountCircuit

private theorem agreeSide {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (f g : Fin k → Bool) (h : ∀ j, j < i → f j = g j) :
    sideTrue U B F i f = sideTrue U B F i g := by
  unfold sideTrue
  apply decide_eq_decide.mpr
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, hj, lt, v⟩
    exact ⟨j, hj, lt, (h j lt).symm.trans v⟩
  · rintro ⟨j, hj, lt, v⟩
    exact ⟨j, hj, lt, (h j lt).trans v⟩

private theorem stableFuel {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (a b : ℕ) (i : Fin C.size) (ha : i.val < a) (hb : i.val < b) :
    C.gateValFuel U a i = C.gateValFuel U b i := by
  induction a generalizing b i with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have earlier (j : Fin C.size) (h : j < i) :
          C.gateValFuel U a j = C.gateValFuel U b j :=
        ih b j (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ ha))
          (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hb))
      simp only [gateValFuel]
      rw [agreeSide U (C.leftVars i) (C.leftGates i) i _ _ earlier,
        agreeSide U (C.rightVars i) (C.rightGates i) i _ _ earlier]

private theorem gateRule {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  calc
    C.gateVal U i = C.gateValFuel U (C.size + 1) i :=
      stableFuel C U C.size (C.size + 1) i i.isLt (Nat.lt_succ_of_lt i.isLt)
    _ = _ := rfl

private def signature {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) : Bool :=
  sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

private theorem splitSide {n k : ℕ} (U V W B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (f g h : Fin k → Bool) (covers : ∀ v ∈ U, v ∈ V ∨ v ∈ W)
    (earlier : ∀ j, j < i → f j = true → g j = true ∨ h j = true) :
    sideTrue U B F i f = true →
      sideTrue V B F i g = true ∨ sideTrue W B F i h = true := by
  simp only [sideTrue, decide_eq_true_eq]
  rintro (⟨v, vb, vu⟩ | ⟨j, jf, ji, v⟩)
  · rcases covers v vu with a | b
    · exact Or.inl (Or.inl ⟨v, vb, a⟩)
    · exact Or.inr (Or.inl ⟨v, vb, b⟩)
  · rcases earlier j ji v with a | b
    · exact Or.inl (Or.inr ⟨j, jf, ji, a⟩)
    · exact Or.inr (Or.inr ⟨j, jf, ji, b⟩)

private theorem splitEval {n : ℕ} (C : AndCountCircuit n) (U V W : Finset (Fin n))
    (covers : ∀ v ∈ U, v ∈ V ∨ v ∈ W) (eqs : signature C V = signature C W) :
    C.eval U = true → C.eval V = true ∨ C.eval W = true := by
  have gates (t : ℕ) : ∀ i : Fin C.size, i.val < t →
      C.gateVal U i = true → C.gateVal V i = true ∨ C.gateVal W i = true := by
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi gate
      have earlier (j : Fin C.size) (lt : j < i) := ih j (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
      rw [gateRule, Bool.and_eq_true] at gate
      have left := splitSide U V W (C.leftVars i) (C.leftGates i) i _ _ _ covers earlier gate.1
      have right := splitSide U V W (C.rightVars i) (C.rightGates i) i _ _ _ covers earlier gate.2
      have eqleft := congrFun eqs i
      change signature C V i = true ∨ signature C W i = true at left
      have lv : signature C V i = true := left.elim id (fun h => eqleft.trans h)
      have lw : signature C W i = true := eqleft.symm.trans lv
      rcases right with r | r
      · exact Or.inl ((gateRule C V i).trans (Bool.and_eq_true_iff.mpr ⟨lv, r⟩))
      · exact Or.inr ((gateRule C W i).trans (Bool.and_eq_true_iff.mpr ⟨lw, r⟩))
  simp only [eval, decide_eq_true_eq]
  rintro (⟨v, hv, vu⟩ | ⟨i, hi, val⟩)
  · rcases covers v vu with a | b
    · exact Or.inl (Or.inl ⟨v, hv, a⟩)
    · exact Or.inr (Or.inl ⟨v, hv, b⟩)
  · rcases gates C.size i i.isLt val with a | b
    · exact Or.inl (Or.inr ⟨i, hi, a⟩)
    · exact Or.inr (Or.inr ⟨i, hi, b⟩)

private def samples : Fin 9 → Finset (Fin 8) := ![{1, 2, 4}, {2, 3, 4}, {0, 1, 5}, {0, 3, 5}, {1, 4, 5}, {3, 4, 5}, {0, 6}, {2, 6}, {0, 1, 7}]

end PEqualNP.Outside.L_meta_137379_aux

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 2048 in
open PEqualNP.Outside.L_meta_137379_aux in
theorem PEqualNP.Outside.L_meta_137379 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by

  intro h
  rcases h with ⟨C, _, size, test⟩
  have rows : ∀ i : Fin 9, C.eval (samples i) = false ∧
      ∀ u : Fin 8, u ∉ samples i → C.eval (insert u (samples i)) = true := by
    intro i
    apply test
    fin_cases i <;> decide +kernel
  have different : ∀ a b : Fin 9, a ≠ b → ∃ u : Fin 8, u ∈ samples b ∧ u ∉ samples a := by
    decide +kernel
  let code (i : Fin 9) := signature C (samples i)
  have inj : Function.Injective code := by
    intro a b same
    by_contra distinct
    obtain ⟨u, ub, ua⟩ := different a b distinct
    have covers : ∀ v ∈ insert u (samples a), v ∈ samples a ∨ v ∈ samples b := by
      intro v hv
      rcases Finset.mem_insert.mp hv with eq | mem
      · exact Or.inr (eq ▸ ub)
      · exact Or.inl mem
    rcases splitEval C _ _ _ covers same ((rows a).2 u ua) with l | r
    · rw [(rows a).1] at l
      contradiction
    · rw [(rows b).1] at r
      contradiction
  have lower := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at lower
  have upper : 2 ^ C.size ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) size
  omega
