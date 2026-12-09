import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.RingTheory.Polynomial.Resultant.Basic

open Matrix Finset Polynomial

/-!
The spectral definitions are adapted from TrureTuring's
D5.S3.Quantum.Dynamics.AverageMixingTraceMaximum (Apache-2.0).
The solution is pinned to revision 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5.
-/

/-- The orthogonal projector onto the adjacency eigenspace for θ. -/
noncomputable def GodsilAverageMixing.spectralProjector {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let hA : (G.adjMatrix ℝ).IsHermitian := isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  ∑ i with hA.eigenvalues i = θ, vecMulVec ⇑(hA.eigenvectorBasis i) ⇑(hA.eigenvectorBasis i)

/-- Godsil's average mixing matrix from Lemma 1.1, using each distinct eigenvalue once. -/
noncomputable def GodsilAverageMixing.averageMixing {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  let hA : (G.adjMatrix ℝ).IsHermitian := isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  ∑ θ ∈ univ.image hA.eigenvalues,
    GodsilAverageMixing.spectralProjector G θ ⊙ GodsilAverageMixing.spectralProjector G θ

/-- Godsil, arXiv:1103.2578v3, §11, Question 1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ∀ i j,
    ∃ z : ℤ, ((minpoly ℚ (G.adjMatrix ℚ)).discr : ℝ) *
      GodsilAverageMixing.averageMixing G i j = z
