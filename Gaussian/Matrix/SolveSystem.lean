import Gaussian.Matrix.Diagonalise.ApplyDiagonalise
import Gaussian.Matrix.SystemsOfLinearEquations

variable {α : Type} [Field α] [DecidableEq α]

variable {numVars numEqns : ℕ}

namespace MatrixElimination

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

#print axioms solve_correct
