import Gaussian.Matrix.Diagonalise.PivotFunctions
import Gaussian.Matrix.Diagonalise.ApplyingPivot
import Mathlib.Data.Matrix.RowCol

namespace MatrixElimination

variable {α : Type} [Field α] [DecidableEq α]

variable {numVars numEqns : ℕ}

section ApplyDiagonalise

def n_thDiagonaliseMatrix
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    (n : Fin (numVars + 1))
    : Matrix (Fin numEqns) (Fin numVars) α :=
  Fin.foldl (n.1) (fun Mat num => pivotAtIndex Mat ⟨num.1, by omega⟩) M

lemma fold_apply
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    (n : Fin (numVars))
    : Fin.foldl (n + 1) (fun Mat num => pivotAtIndex Mat ⟨num, by omega⟩) M = pivotAtIndex (Fin.foldl (n) (fun Mat num => pivotAtIndex Mat ⟨num, by omega⟩) M) ⟨n, by omega⟩ := by
  rw [Fin.foldl_succ_last]
  rfl

lemma fold_apply_corr
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    (n : Fin (numVars))
    : n_thDiagonaliseMatrix M ⟨n + 1, by omega⟩ = pivotAtIndex (n_thDiagonaliseMatrix M ⟨n, by omega⟩) ⟨n, by omega⟩ := by
  apply fold_apply

lemma n_th_diagonal_after_n_thDiagonaliseMatrix
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    (n : Fin (numVars + 1))
    (n_lt_eqns : n.1 ≤ numEqns)
    : diagonalOutsideInnerBlock' (n_thDiagonaliseMatrix M n) n := by
  rw [n_thDiagonaliseMatrix]
  rcases n with ⟨n, hn⟩
  induction' n with n ih
  . apply diagonalOutsideInnerBlock_holds_for_zero
  . simp at *
    specialize ih (by omega) (by omega)
    rw [fold_apply M ⟨n, by omega⟩]
    set mid := Fin.foldl (n) (fun Mat num => pivotAtIndex Mat ⟨num.1, by omega⟩) M
    apply diagonalOutsideInnerBlock_increased_by_pivot'
    . simpa
    . simp
      have : (⟨n, by omega⟩ : Fin (numVars + 1)) = ↑n := by
        refine Fin.eq_of_val_eq ?_
        simp
        apply Eq.comm.mp
        apply Nat.mod_eq_of_lt
        omega
      simp_rw [← this]
      assumption

def entireFold
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    :=
    n_thDiagonaliseMatrix M ⟨(min numVars numEqns), by omega⟩

lemma entireFold_is_diagonal
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    : isDiagonal (entireFold M) := by
  set minn := (min numVars numEqns)
  rw [entireFold]
  set mid := n_thDiagonaliseMatrix M ⟨numVars ⊓ numEqns, by omega⟩
  apply (diagonalOutsideInnerBlock_same_as_isDiagonal' mid).mp
  apply n_th_diagonal_after_n_thDiagonaliseMatrix
  simp

def squashArrayOfTuples
    {β : Type}
    (as : Array (β × β))
    : Array β :=
  as.foldl (fun x y => (x.push y.1).push y.2) (#[])

def diagonalizeLeftUptok
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    (k : Fin ((min numVars numEqns) + 1))
    : Array (Matrix (Fin numEqns) (Fin numEqns) α) :=
  squashArrayOfTuples (Array.ofFn (fun n : Fin k => pivotAtIndexTuple (n_thDiagonaliseMatrix M ⟨n.1 - 1, by omega⟩) ⟨n.1, by omega⟩ |>.1))

def leftUpTo (M : Matrix (Fin numEqns) (Fin numVars) α) :
    (k : ℕ) → k ≤ numVars → Matrix (Fin numEqns) (Fin numEqns) α
  | 0, _ => 1
  | k+1, h =>
    let t := pivotAtIndexTuple (n_thDiagonaliseMatrix M ⟨k, by omega⟩) ⟨k, h⟩
    t.1.1 * t.1.2 * leftUpTo M k (by omega)

def rightUpTo (M : Matrix (Fin numEqns) (Fin numVars) α) :
    (k : ℕ) → k ≤ numVars → Matrix (Fin numVars) (Fin numVars) α
  | 0, _ => 1
  | k+1, h =>
    let t := pivotAtIndexTuple (n_thDiagonaliseMatrix M ⟨k, by omega⟩) ⟨k, h⟩
    rightUpTo M k (by omega) * t.2.1 * t.2.2

lemma makeNonZeroAtDiag_is_unit
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    (index : Fin numVars)
    : IsUnit (makeNonZeroAtDiag M index).1 ∧ IsUnit (makeNonZeroAtDiag M index).2 := by
    have hr (a b : Fin numEqns) : IsUnit (swapRowMatrix a b : Matrix _ _ α) :=
      isUnit_of_invertible (swapRowMatrix a b)
    have hc (a b : Fin numVars) : IsUnit (swapColMatrix a b : Matrix _ _ α) :=
      isUnit_of_invertible _
    unfold makeNonZeroAtDiag
    dsimp only
    split_ifs <;> simp [hr, hc]

lemma pivotTuple_isUnit (M : Matrix (Fin numEqns) (Fin numVars) α) (i : Fin numVars) :
    let t := pivotAtIndexTuple M i
    IsUnit (t.1.1 * t.1.2) ∧ IsUnit (t.2.1 * t.2.2) := by
  have hs := makeNonZeroAtDiag_is_unit M i
  unfold pivotAtIndexTuple
  dsimp only
  split_ifs
  · simp
  · simp
  · exact ⟨(isUnit_of_invertible _).mul hs.1, hs.2.mul (isUnit_of_invertible _)⟩

lemma leftUpTo_isUnit (M : Matrix (Fin numEqns) (Fin numVars) α) (k : ℕ) (h : k ≤ numVars) :
    IsUnit (leftUpTo M k h) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih => exact (pivotTuple_isUnit _ _).1.mul (ih (by omega))

lemma rightUpTo_isUnit (M : Matrix (Fin numEqns) (Fin numVars) α) (k : ℕ) (h : k ≤ numVars) :
    IsUnit (rightUpTo M k h) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih =>
    rw [rightUpTo, Matrix.mul_assoc]
    exact (ih (by omega)).mul (pivotTuple_isUnit _ _).2

lemma n_thDiagonaliseMatrix_eq_leftUpTo_mult_M_mult_rightUpTo
    (M : Matrix (Fin numEqns) (Fin numVars) α) (k : ℕ) (h : k ≤ numVars)
  : n_thDiagonaliseMatrix M ⟨k, by omega⟩ = leftUpTo M k (by omega) * M * rightUpTo M k (by omega) := by
  induction k with
  | zero =>
    unfold n_thDiagonaliseMatrix leftUpTo rightUpTo
    simp only [Int.reduceNeg, id_eq, Int.Nat.cast_ofNat_Int, Fin.zero_eta, Fin.val_zero,
      Fin.foldl_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    rw [fold_apply_corr M ⟨k, by omega⟩, pivotAtIndex_eq_pivotAtIndexTuple]
    unfold leftUpTo rightUpTo
    generalize pivotAtIndexTuple (n_thDiagonaliseMatrix M ⟨k, by omega⟩) ⟨k, by omega⟩ = t
    rw [ih (by omega)]
    simp only [Matrix.mul_assoc]

lemma check_diagonalize
    (M : Matrix (Fin numEqns) (Fin numVars) α)
    (k : ℕ)
    (hk : k = numVars ⊓ numEqns)
    : entireFold M =  (leftUpTo M k (by omega)) * M * (rightUpTo M k (by omega)) := by
    unfold entireFold
    simp only [← hk]
    apply n_thDiagonaliseMatrix_eq_leftUpTo_mult_M_mult_rightUpTo
    omega


def solve (system : LinearSystem numVars numEqns α) : Matrix (Fin numVars) (Fin 1) α :=
  let L := leftUpTo system.vars (min numVars numEqns) (min_le_left _ _)
  let R := rightUpTo system.vars (min numVars numEqns) (min_le_left _ _)
  R * getSolDiagonal ⟨L * system.vars * R, L * system.const⟩

theorem solve_correct (system : LinearSystem numVars numEqns α) (h : hasSolution system) :
    isSol system (solve system) := by
  have hL := leftUpTo_isUnit system.vars (min numVars numEqns) (min_le_left _ _)
  have hR := rightUpTo_isUnit system.vars (min numVars numEqns) (min_le_left _ _)
  letI := hL.invertible
  letI := hR.invertible
  refine check_solution system h _ _ ?_
  rw [← n_thDiagonaliseMatrix_eq_leftUpTo_mult_M_mult_rightUpTo]
  exact entireFold_is_diagonal system.vars
  omega

end ApplyDiagonalise
