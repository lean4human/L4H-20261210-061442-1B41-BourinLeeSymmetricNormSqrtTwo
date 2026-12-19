import Mathlib
import Target

open Matrix BourinLeeSymmetricNorm
open scoped ComplexOrder

namespace UniformBoundReduction

private noncomputable def halfRoot : ℝ := Real.sqrt 2 / 2

/-- Verifies the norm calculation from the positive-semidefinite majorant in
Bourin and Lee's proof of Corollary 2.5. -/
theorem bound_of_majorant {n : ℕ} {N : Mat n → ℝ} (hN : IsSymmetricNorm N)
    (positiveMonotone : ∀ A B, A.PosSemidef → (B - A).PosSemidef → N A ≤ N B)
    {S P : Mat n} (hS : S.PosSemidef) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hMajorant : ((halfRoot : ℂ) • P + ((halfRoot / 2 : ℝ) : ℂ) •
      ((U : Mat n) * P * (star U : Matrix.unitaryGroup (Fin n) ℂ) +
        (star U : Matrix.unitaryGroup (Fin n) ℂ) * P * (U : Mat n)) - S).PosSemidef) :
    N S ≤ Real.sqrt 2 * N P := by
  rcases hN with ⟨_, _, tri, smul, inv⟩
  have hβ : 0 ≤ halfRoot := by unfold halfRoot; positivity
  have normβ : ‖(halfRoot : ℂ)‖ = Real.sqrt 2 / 2 := Complex.norm_of_nonneg hβ
  have normβHalf : ‖((halfRoot / 2 : ℝ) : ℂ)‖ = Real.sqrt 2 / 4 := by
    rw [Complex.norm_of_nonneg (by positivity)]
    unfold halfRoot
    ring
  have majorant := positiveMonotone _ _ hS hMajorant
  refine majorant.trans ((tri _ _).trans ?_)
  rw [smul, smul, normβ, normβHalf]
  have hTri := tri
    ((U : Mat n) * P * (star U : Matrix.unitaryGroup (Fin n) ℂ))
    ((star U : Matrix.unitaryGroup (Fin n) ℂ) * P * (U : Mat n))
  rw [inv U (star U) P, inv (star U) U P] at hTri
  have hScale := mul_le_mul_of_nonneg_left hTri (show 0 ≤ Real.sqrt 2 / 4 by positivity)
  linarith

end UniformBoundReduction
