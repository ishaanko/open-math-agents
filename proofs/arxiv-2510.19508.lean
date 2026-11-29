import OMAStatements.S_arxiv_2510_19508
import Mathlib

/-!
Disproof of Conjecture 3.2 of arXiv:2510.19508 at n = 3.

For n = 3 (n ≡ 3 mod 4) the conjectured maximizer is λ1 = λ2 = 6/26, λ3 = ... = λ9 = 2/26.
The first matrix of criterion (3) is then (1/26) [[4, -4, -4], [-4, 4, 0], [-4, 0, 4]],
and the vector (1, 1, 1) gives the quadratic form value -4/26 < 0, so the matrix is not
positive semidefinite and the conjectured maximizer is not an absolutely PPT spectrum.
-/

namespace OMA.Arxiv251019508Disproof

open OMA.S_arxiv_2510_19508

theorem not_psd : ¬ (hild1 3 (conjSpectrum 3)).PosSemidef := by
  intro h
  have := h.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  simp [hild1, conjSpectrum, topCount, shift, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
  norm_num at this

end OMA.Arxiv251019508Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_19508.main) := by
  intro h
  exact OMA.Arxiv251019508Disproof.not_psd ((h 3 (by norm_num)).2.1.2.2.2.1)
