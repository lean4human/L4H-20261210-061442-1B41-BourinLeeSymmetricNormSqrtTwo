import Mathlib
import Target

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix BourinLeeSymmetricNorm

namespace SharpWitness

private def u : Fin 3 → ℂ := ![1, 1, 1]
private def v : Fin 3 → ℂ := ![1, -1, -1]
private def x : Fin 3 → ℂ := ![-1, 1, -1]
private def y : Fin 3 → ℂ := ![1, 1, -1]

private def outer (p q : Fin 3 → ℂ) : Mat 3 := Matrix.vecMulVec p (star q)

private theorem psd_self (p : Fin 3 → ℂ) : (outer p p).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star p

private def A : Mat 3 := outer u v
private def B : Mat 3 := outer x y

private theorem A_right : IsModulus A (outer v v) := by
  refine ⟨psd_self _, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, outer, u, v, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec, dotProduct]

private theorem A_left : IsModulus Aᴴ (outer u u) := by
  refine ⟨psd_self _, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, outer, u, v, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec, dotProduct]

private theorem B_right : IsModulus B (outer y y) := by
  refine ⟨psd_self _, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, outer, x, y, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec, dotProduct]

private theorem B_left : IsModulus Bᴴ (outer x x) := by
  refine ⟨psd_self _, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, outer, x, y, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec, dotProduct]

private noncomputable def A_sym : Mat 3 := (1 / 2 : ℂ) • (outer v v + outer u u)
private noncomputable def B_sym : Mat 3 := (1 / 2 : ℂ) • (outer y y + outer x x)
private def S : Mat 3 := A + B
private noncomputable def rootTwo : ℂ := (Real.sqrt 2 : ℝ)
private noncomputable def SR : Mat 3 := (rootTwo / 4) • (Sᴴ * S)
private noncomputable def SL : Mat 3 := (rootTwo / 4) • (S * Sᴴ)

private theorem denom_eq : A_sym + B_sym = (2 : ℂ) • (1 : Mat 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A_sym, B_sym, outer, u, v, x, y, Matrix.vecMulVec, Matrix.one_apply]

private theorem root_sq : rootTwo ^ 2 = 2 := by
  unfold rootTwo
  exact_mod_cast (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))

private theorem S_gram_right : Sᴴ * S = !![4, 0, -4; 0, 8, 0; -4, 0, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S, A, B, outer, u, v, x, y, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec, dotProduct]

private theorem S_gram_left : S * Sᴴ = !![4, 0, 4; 0, 8, 0; 4, 0, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S, A, B, outer, u, v, x, y, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec, dotProduct]

private theorem coefficient_sq : rootTwo / 4 * (rootTwo / 4) = 1 / 8 := by
  calc
    _ = rootTwo ^ 2 / 16 := by ring
    _ = _ := by rw [root_sq]; norm_num

private theorem abs_right_sq : SR * SR = Sᴴ * S := by
  rw [SR, S_gram_right, smul_mul_smul, coefficient_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct]

private theorem abs_left_sq : SL * SL = S * Sᴴ := by
  rw [SL, S_gram_left, smul_mul_smul, coefficient_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct]

private noncomputable def numerator : Mat 3 := (1 / 2 : ℂ) • (SR + SL)

private theorem numerator_eq :
    numerator = diagonal ![rootTwo, 2 * rootTwo, rootTwo] := by
  rw [numerator, SR, SL, S_gram_right, S_gram_left]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_apply, smul_eq_mul] <;> ring

private theorem root_nonneg : 0 ≤ (Real.sqrt 2 : ℝ) := Real.sqrt_nonneg _

private theorem coefficient_nonneg : 0 ≤ rootTwo / 4 := by
  have h : (0 : ℂ) ≤ rootTwo := by unfold rootTwo; exact_mod_cast root_nonneg
  exact div_nonneg h (by norm_num)

private theorem numerator_is_symmetric : IsSymmetricModulus S numerator :=
  ⟨SR, SL,
    ⟨(posSemidef_conjTranspose_mul_self S).smul coefficient_nonneg, abs_right_sq⟩,
    ⟨(posSemidef_self_mul_conjTranspose S).smul coefficient_nonneg,
      by rw [conjTranspose_conjTranspose]; exact abs_left_sq⟩,
    rfl⟩

private theorem operator_is_symmetric : IsSymmetricNorm (n := 3) (fun Q => ‖Q‖) := by
  refine ⟨norm_nonneg, fun Q => norm_eq_zero, norm_add_le, norm_smul, ?_⟩
  intro U V Q
  change ‖(U : Mat 3) * Q * (V : Mat 3)‖ = ‖Q‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private theorem denominator_norm : ‖A_sym + B_sym‖ = 2 := by
  rw [denom_eq, norm_smul, norm_one]
  norm_num

private theorem numerator_norm : ‖numerator‖ = 2 * Real.sqrt 2 := by
  have rootNorm : ‖rootTwo‖ = Real.sqrt 2 := Complex.norm_of_nonneg root_nonneg
  have twice : ‖(2 : ℂ) * rootTwo‖ = 2 * Real.sqrt 2 := by
    rw [norm_mul, rootNorm]
    norm_num
  rw [numerator_eq, l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    fin_cases i <;> simp [rootNorm]
  · rw [← twice]
    exact norm_le_pi_norm (![rootTwo, 2 * rootTwo, rootTwo] : Fin 3 → ℂ) 1

/-- Zhang's three-by-three example, with both matrices scaled by three,
forces the sharp bound in the admitted definition. -/
theorem sqrt_two_le_of_uniform_bound {c : ℝ} (hc : IsUniformBound c) :
    Real.sqrt 2 ≤ c := by
  let matrices : Fin 2 → Mat 3 := ![A, B]
  let moduli : Fin 2 → Mat 3 := ![A_sym, B_sym]
  have hSum : ∑ i, matrices i = S := by simp [matrices, S, Fin.sum_univ_succ]
  have hMod (i : Fin 2) : IsSymmetricModulus (matrices i) (moduli i) := by
    fin_cases i
    · exact ⟨_, _, A_right, A_left, rfl⟩
    · exact ⟨_, _, B_right, B_left, rfl⟩
  have hUpper := hc 3 2 (by decide) (by decide) matrices (fun Q => ‖Q‖)
    operator_is_symmetric numerator moduli (hSum.symm ▸ numerator_is_symmetric) hMod
  have hModSum : ∑ i, moduli i = A_sym + B_sym := by simp [moduli, Fin.sum_univ_succ]
  rw [hModSum, denominator_norm, numerator_norm] at hUpper
  linarith

end SharpWitness
