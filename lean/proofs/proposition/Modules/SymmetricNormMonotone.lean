import Mathlib
import Target
import MatrixPolar

open Matrix BourinLeeSymmetricNorm
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Ring

namespace SymmetricNormMonotone

private theorem average_unitaries {n : ℕ} {D : Mat n} (hD : ‖D‖ ≤ 1) :
    ∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      D = (1 / 2 : ℂ) • ((U : Mat n) + (V : Mat n)) := by
  let P := CFC.sqrt (Dᴴ * D)
  have hP : P.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hSq : P * P = Dᴴ * D :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self D).nonneg
  obtain ⟨W, hW⟩ := MatrixPolar.unitary_factor D P hP.isHermitian hSq
  have hNorm : ‖P‖ ≤ 1 := by
    rw [hW, CStarRing.norm_coe_unitary_mul] at hD
    exact hD
  let p : selfAdjoint (Mat n) := ⟨P, hP.isHermitian⟩
  let Z := selfAdjoint.unitarySelfAddISMul p hNorm
  have hAvg : P = (1 / 2 : ℂ) • ((Z : Mat n) + (star Z : Mat n)) := by
    have hZ : (Z : Mat n) = P + Complex.I • CFC.sqrt (1 - P ^ 2) := rfl
    have hZstar : star (Z : Mat n) = P - Complex.I • CFC.sqrt (1 - P ^ 2) :=
      selfAdjoint.star_coe_unitarySelfAddISMul p hNorm
    change P = (1 / 2 : ℂ) • ((Z : Mat n) + star (Z : Mat n))
    rw [hZstar, hZ]
    module
  refine ⟨W * Z, W * star Z, ?_⟩
  rw [hW, hAvg, mul_smul_comm, mul_add]
  rfl

private theorem left_contraction {n : ℕ} {N : Mat n → ℝ} (hN : IsSymmetricNorm N)
    {D : Mat n} (hD : ‖D‖ ≤ 1) (B : Mat n) : N (D * B) ≤ N B := by
  rcases hN with ⟨_, _, tri, smul, inv⟩
  obtain ⟨U, V, h⟩ := average_unitaries hD
  have normHalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by rw [norm_div]; norm_num
  rw [h, smul_mul_assoc, smul, normHalf, add_mul]
  have hTri := tri ((U : Mat n) * B) ((V : Mat n) * B)
  have hu := inv U 1 B
  have hv := inv V 1 B
  simp only [Submonoid.coe_one, mul_one] at hu hv
  rw [hu, hv] at hTri
  linarith

private theorem right_contraction {n : ℕ} {N : Mat n → ℝ} (hN : IsSymmetricNorm N)
    {D : Mat n} (hD : ‖D‖ ≤ 1) (B : Mat n) : N (B * D) ≤ N B := by
  rcases hN with ⟨_, _, tri, smul, inv⟩
  obtain ⟨U, V, h⟩ := average_unitaries hD
  have normHalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by rw [norm_div]; norm_num
  rw [h, mul_smul_comm, smul, normHalf, mul_add]
  have hTri := tri (B * (U : Mat n)) (B * (V : Mat n))
  have hu := inv 1 U B
  have hv := inv 1 V B
  simp only [Submonoid.coe_one, one_mul] at hu hv
  rw [hu, hv] at hTri
  linarith

private theorem le_of_strictly_positive {n : ℕ} {N : Mat n → ℝ} (hN : IsSymmetricNorm N)
    {A B : Mat n} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : IsStrictlyPositive B) :
    N A ≤ N B := by
  lift B to (Mat n)ˣ using hB.isUnit
  let T := CFC.sqrt (A : Mat n)
  let Q := CFC.sqrt (↑B⁻¹ : Mat n)
  let D := T * Q
  have hNorm : ‖D‖ ≤ 1 := (le_iff_norm_sqrt_mul_sqrt_inv A B hA hB.nonneg).mp hAB
  have hNormStar : ‖Dᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hRestore : Q * (B : Mat n) * Q = 1 := by
    simpa only [CFC.conjSqrt_apply, Ring.inverse_unit] using
      CFC.conjSqrt_ringInverse_self (B : Mat n) hB
  have hQ : Qᴴ = Q := (CFC.sqrt_nonneg (↑B⁻¹ : Mat n)).posSemidef.isHermitian.eq
  have hT : Tᴴ = T := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hEq : D * (B : Mat n) * Dᴴ = A := by
    dsimp [D]
    rw [conjTranspose_mul, hQ, hT]
    calc
      _ = T * (Q * (B : Mat n) * Q) * T := by noncomm_ring
      _ = A := by rw [hRestore, mul_one]; exact CFC.sqrt_mul_sqrt_self A hA
  rw [← hEq]
  exact (right_contraction hN hNormStar _).trans (left_contraction hN hNorm _)

/-- Every norm invariant under independent left and right unitary
multiplication is monotone on positive semidefinite matrices. -/
theorem positive_monotone {n : ℕ} {N : Mat n → ℝ} (hN : IsSymmetricNorm N)
    (A B : Mat n) (hA : A.PosSemidef) (hAB : (B - A).PosSemidef) :
    N A ≤ N B := by
  have hLe : A ≤ B := hAB
  have hN1 := hN.1 (1 : Mat n)
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (N 1 + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let E : Mat n := (δ : ℂ) • 1
  have hδC : (0 : ℂ) < (δ : ℂ) := by exact_mod_cast hδ
  have hE : IsStrictlyPositive E := by
    refine ⟨(Matrix.PosSemidef.one.smul hδC.le).nonneg, ?_⟩
    rw [show E = algebraMap ℂ (Mat n) (δ : ℂ) by simp [E, Algebra.algebraMap_eq_smul_one]]
    exact (isUnit_iff_ne_zero.mpr hδC.ne').map (algebraMap ℂ (Mat n))
  have hb : 0 ≤ B := hA.nonneg.trans hLe
  have hB' : IsStrictlyPositive (B + E) := hE.nonneg_add hb
  have hab' : A ≤ B + E := hLe.trans ((le_add_iff_nonneg_right B).mpr hE.nonneg)
  have hBound := le_of_strictly_positive hN hA.nonneg hab' hB'
  have hΔ : δ * N 1 ≤ ε := by
    have hεEq : δ * (N 1 + 1) = ε := div_mul_cancel₀ _ (by linarith)
    linarith [hδ.le]
  have hTri := hN.2.2.1 B E
  have hNE : N E = δ * N 1 := by
    show N ((δ : ℂ) • (1 : Mat n)) = _
    rw [hN.2.2.2.1, Complex.norm_of_nonneg hδ.le]
  rw [hNE] at hTri
  linarith

end SymmetricNormMonotone
