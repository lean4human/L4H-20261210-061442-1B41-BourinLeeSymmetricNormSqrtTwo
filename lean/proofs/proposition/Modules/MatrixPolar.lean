import Mathlib
import IsometricFactor

namespace MatrixPolar

open Matrix
open scoped ComplexInnerProductSpace

/-- A Hermitian right modulus with the same Gram matrix admits a
unitary polar factor, including when the right modulus is singular. -/
theorem unitary_factor {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℂ)
    (hH : P.IsHermitian) (hGram : P * P = Aᴴ * A) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, A = (U : Matrix (Fin n) (Fin n) ℂ) * P := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  let a := T A
  let p := T P
  have starP : Pᴴ = P := hH.eq
  have hOp : star p * p = star a * a := by
    have h' : Pᴴ * P = Aᴴ * A := by rw [starP, hGram]
    change star (T P) * T P = star (T A) * T A
    rw [← map_star, ← map_star, ← map_mul, ← map_mul]
    exact congrArg T h'
  have hNorm (x : EuclideanSpace ℂ (Fin n)) : ‖a x‖ = ‖p x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have innerEq : ⟪a x, a x⟫ = ⟪p x, p x⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right]
      change ⟪x, (star a * a) x⟫ = ⟪x, (star p * p) x⟫
      rw [hOp]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at innerEq
    apply Complex.ofReal_injective
    push_cast
    exact innerEq
  obtain ⟨V, hV⟩ := IsometricFactor.exists_isometry_equiv_comp
    a.toLinearMap p.toLinearMap hNorm
  let basis := EuclideanSpace.basisFun (Fin n) ℂ
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨V.toMatrix basis.toBasis basis.toBasis, V.toMatrix_mem_unitaryGroup basis basis⟩
  have applyU (x : EuclideanSpace ℂ (Fin n)) : T (U : Matrix (Fin n) (Fin n) ℂ) x = V x := by
    change Matrix.toLin basis.toBasis basis.toBasis (V.toMatrix basis.toBasis basis.toBasis) x = V x
    rw [Matrix.toLin_toMatrix]
    rfl
  refine ⟨U, T.injective ?_⟩
  rw [map_mul]
  ext x : 1
  change a x = T (U : Matrix (Fin n) (Fin n) ℂ) (p x)
  rw [applyU]
  exact (hV x).symm

end MatrixPolar
