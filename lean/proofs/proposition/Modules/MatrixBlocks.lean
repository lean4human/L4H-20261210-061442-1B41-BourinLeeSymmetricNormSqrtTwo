import Mathlib
import Target
import MatrixPolar

open Matrix BourinLeeSymmetricNorm
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace MatrixBlocks

theorem left_modulus_eq {n : ℕ} {A R L : Mat n}
    (hr : IsModulus A R) (hl : IsModulus Aᴴ L)
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hU : A = (U : Mat n) * R) :
    L = (U : Mat n) * R * (U : Mat n)ᴴ := by
  have hHerm : Rᴴ = R := hr.1.isHermitian.eq
  have hUnit : (U : Mat n)ᴴ * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
  let Q := (U : Mat n) * R * (U : Mat n)ᴴ
  have hQ : Q.PosSemidef := hr.1.mul_mul_conjTranspose_same (U : Mat n)
  have hSq : Q * Q = A * Aᴴ := by
    unfold Q
    rw [hU, conjTranspose_mul, hHerm]
    simp only [mul_assoc]
    rw [← mul_assoc (U : Mat n)ᴴ, hUnit, one_mul]
  have hL : L * L = A * Aᴴ := by simpa only [conjTranspose_conjTranspose] using hl.2
  have hp := posSemidef_self_mul_conjTranspose A
  have eql : CFC.sqrt (A * Aᴴ) = L :=
    (CFC.sqrt_eq_iff _ _ hp.nonneg hl.1.nonneg).mpr hL
  have eqr : CFC.sqrt (A * Aᴴ) = Q :=
    (CFC.sqrt_eq_iff _ _ hp.nonneg hQ.nonneg).mpr hSq
  exact eql.symm.trans eqr

/-- Each right and left modulus pair gives the positive block used by
Bourin and Lee. All square roots and unitary factors allow singular inputs. -/
theorem pos_block {n : ℕ} {A R L : Mat n}
    (hr : IsModulus A R) (hl : IsModulus Aᴴ L) :
    (fromBlocks R Aᴴ A L).PosSemidef := by
  obtain ⟨U, hU⟩ := MatrixPolar.unitary_factor A R hr.1.isHermitian hr.2
  let D := CFC.sqrt R
  have hD : D.PosSemidef := (CFC.sqrt_nonneg R).posSemidef
  have hHerm : Dᴴ = D := hD.isHermitian.eq
  have hD2 : D * D = R := CFC.sqrt_mul_sqrt_self R hr.1.nonneg
  let K := fromBlocks D (0 : Mat n) ((U : Mat n) * D) (0 : Mat n)
  have hK : K * Kᴴ = fromBlocks R Aᴴ A L := by
    have hl' := left_modulus_eq hr hl U hU
    rw [hU, hl', conjTranspose_mul, hr.1.isHermitian.eq]
    unfold K
    simp only [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_mul, hHerm,
      fromBlocks_multiply, Matrix.mul_zero, add_zero]
    rw [hD2, ← mul_assoc D D, hD2, mul_assoc (U : Mat n) D D, hD2]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc D D, hD2]
  exact hK ▸ posSemidef_self_mul_conjTranspose K

private noncomputable def b : ℝ := Real.sqrt 2 / 2
private noncomputable def t : ℝ := Real.sqrt b
private noncomputable def u : ℝ := t * b

private theorem b_nonneg : 0 ≤ b := by unfold b; positivity
private theorem b_sq : b ^ 2 = 1 / 2 := by
  unfold b
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem scalars :
    (t : ℂ) * t = b ∧ (t : ℂ) * u = 1 / 2 ∧ (u : ℂ) * u = (b / 2 : ℝ) := by
  have ht : t * t = b := by rw [← pow_two]; exact Real.sq_sqrt b_nonneg
  have htu : t * u = 1 / 2 := by
    unfold u
    rw [← mul_assoc, ht, ← pow_two, b_sq]
  have huu : u * u = b / 2 := calc
    _ = (t * u) * b := by unfold u; ring
    _ = _ := by rw [htu]; ring
  refine ⟨by exact_mod_cast ht, ?_, by exact_mod_cast huu⟩
  simpa using congrArg Complex.ofReal htu

private theorem compress {n : ℕ} {R L A P W : Mat n}
    (hBlock : (fromBlocks R Aᴴ A L).PosSemidef)
    (hA : A = W * P) (hPH : P.IsHermitian) (hW : Wᴴ * W = 1) :
    ((b : ℂ) • R + ((b / 2 : ℝ) : ℂ) • (Wᴴ * L * W) - P).PosSemidef := by
  let K := fromBlocks ((t : ℂ) • (1 : Mat n)) (0 : Mat n) ((-(u : ℂ)) • W) (0 : Mat n)
  have hS := (hBlock.conjTranspose_mul_mul_same K).submatrix (Sum.inl : Fin n → Fin n ⊕ Fin n)
  have hWright : Wᴴ * A = P := by rw [hA, ← mul_assoc, hW, one_mul]
  have hWleft : Aᴴ * W = P := by
    rw [hA, conjTranspose_mul, hPH.eq, mul_assoc, hW, mul_one]
  have hNorm :
      (Kᴴ * fromBlocks R Aᴴ A L * K).submatrix (Sum.inl : Fin n → Fin n ⊕ Fin n) Sum.inl =
      (b : ℂ) • R + ((b / 2 : ℝ) : ℂ) • (Wᴴ * L * W) - P := by
    change (Kᴴ * fromBlocks R Aᴴ A L * K).toBlocks₁₁ = _
    unfold K
    simp only [fromBlocks_conjTranspose, conjTranspose_smul, conjTranspose_one,
      conjTranspose_zero, fromBlocks_multiply, toBlocks_fromBlocks₁₁,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
    have htStar : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal _
    have huStar : star (u : ℂ) = (u : ℂ) := Complex.conj_ofReal _
    have hut : (u : ℂ) * t = 1 / 2 := (mul_comm _ _).trans scalars.2.1
    rw [htStar, star_neg, huStar]
    simp only [add_mul, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hWright, hWleft]
    simp only [smul_add, smul_smul, neg_mul, mul_neg, neg_neg,
      scalars.1, scalars.2.1, scalars.2.2, hut]
    module
  rwa [hNorm] at hS

open Finset

private theorem pos_sum_blocks {n m : ℕ} (X R L : Fin m → Mat n)
    (h : ∀ i, (fromBlocks (R i) (X i)ᴴ (X i) (L i)).PosSemidef) :
    (fromBlocks (∑ i, R i) (∑ i, X i)ᴴ (∑ i, X i) (∑ i, L i)).PosSemidef := by
  classical
  have hSum (s : Finset (Fin m)) :
      (fromBlocks (∑ i ∈ s, R i) (∑ i ∈ s, X i)ᴴ (∑ i ∈ s, X i)
        (∑ i ∈ s, L i)).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty, conjTranspose_zero, fromBlocks_zero]; exact .zero
    | insert i s hi ih =>
      simpa only [sum_insert hi, conjTranspose_add, ← fromBlocks_add] using (h i).add ih
  exact hSum univ

private theorem reindex_block {n : ℕ} (R X Y L : Mat n)
    (h : (fromBlocks R X Y L).PosSemidef) :
    (fromBlocks L Y X R).PosSemidef := by
  have h' := h.submatrix (Equiv.sumComm (Fin n) (Fin n))
  have he : (fromBlocks R X Y L).submatrix (Equiv.sumComm (Fin n) (Fin n))
    (Equiv.sumComm (Fin n) (Fin n)) = fromBlocks L Y X R := by
    ext (i | i) (j | j) <;> rfl
  exact he ▸ h'

private theorem finish_majorant {n : ℕ} {R L P SR SL S : Mat n}
    (hR : R.PosSemidef) (hL : L.PosSemidef)
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hP : P = (1 / 2 : ℂ) • (R + L)) (hS : S = (1 / 2 : ℂ) • (SR + SL))
    (h₁ : ((b : ℂ) • R + ((b / 2 : ℝ) : ℂ) • ((U : Mat n)ᴴ * L * (U : Mat n)) - SR).PosSemidef)
    (h₂ : ((b : ℂ) • L + ((b / 2 : ℝ) : ℂ) • ((U : Mat n) * R * (U : Mat n)ᴴ) - SL).PosSemidef) :
    ((b : ℂ) • P + ((b / 2 : ℝ) : ℂ) •
      ((U : Mat n) * P * (U : Mat n)ᴴ + (U : Mat n)ᴴ * P * (U : Mat n)) - S).PosSemidef := by
  have hR' := hR.conjTranspose_mul_mul_same (U : Mat n)
  have hL' := hL.mul_mul_conjTranspose_same (U : Mat n)
  have hcoef : (0 : ℂ) ≤ ((b / 4 : ℝ) : ℂ) := by exact_mod_cast (div_nonneg b_nonneg (by norm_num : (0 : ℝ) ≤ 4))
  have hHalf : (0 : ℂ) ≤ 1 / 2 := div_nonneg (by norm_num) (by norm_num)
  have hCombined := ((h₁.add h₂).smul hHalf).add ((hR'.add hL').smul hcoef)
  convert hCombined using 1
  rw [hP, hS]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  rw [Complex.ofReal_div, Complex.ofReal_div]
  norm_num only [Complex.ofReal_ofNat]
  module

theorem symmetric_majorant {n m : ℕ} (X : Fin m → Mat n)
    {S : Mat n} (P : Fin m → Mat n) (hs : IsSymmetricModulus (∑ i, X i) S)
    (hP : ∀ i, IsSymmetricModulus (X i) (P i)) :
    S.PosSemidef ∧ ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
    ((b : ℂ) • (∑ i, P i) + ((b / 2 : ℝ) : ℂ) •
      ((U : Mat n) * (∑ i, P i) * (U : Mat n)ᴴ +
       (U : Mat n)ᴴ * (∑ i, P i) * (U : Mat n)) - S).PosSemidef := by
  obtain ⟨SR, SL, hSR, hSL, hS⟩ := hs
  choose R L hR hL hSym using hP
  have hP' : ∑ i, P i = (1 / 2 : ℂ) • ((∑ i, R i) + ∑ i, L i) := by
    simp only [hSym, ← Finset.smul_sum, Finset.sum_add_distrib]
  have hPosS : S.PosSemidef := hS ▸ (hSR.1.add hSL.1).smul (div_nonneg (by norm_num) (by norm_num) : (0 : ℂ) ≤ 1 / 2)
  refine ⟨hPosS, ?_⟩
  obtain ⟨U, hU⟩ := MatrixPolar.unitary_factor (∑ i, X i) SR hSR.1.isHermitian hSR.2
  refine ⟨U, ?_⟩
  have hLeft := left_modulus_eq hSR hSL U hU
  have hStar : (∑ i, X i)ᴴ = (U : Mat n)ᴴ * SL := by
    have hUnit : (U : Mat n)ᴴ * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
    rw [hLeft, hU, conjTranspose_mul, hSR.1.isHermitian.eq, ← mul_assoc, ← mul_assoc _ _ SR,
      hUnit, one_mul]
  have hBlock := pos_sum_blocks X R L fun i => pos_block (hR i) (hL i)
  have hOther := reindex_block _ _ _ _ hBlock
  have rightBound := compress hBlock hU hSR.1.isHermitian (Unitary.coe_star_mul_self U)
  have leftBound := compress (by simpa only [conjTranspose_conjTranspose] using hOther)
    hStar hSL.1.isHermitian (by rw [conjTranspose_conjTranspose]; exact Unitary.coe_mul_star_self U)
  have leftBound' : ((b : ℂ) • (∑ i, L i) + ((b / 2 : ℝ) : ℂ) •
      ((U : Mat n) * (∑ i, R i) * (U : Mat n)ᴴ) - SL).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using leftBound
  refine finish_majorant ?_ ?_ U hP' hS rightBound leftBound'
  · exact Finset.sum_induction R PosSemidef (fun _ _ => PosSemidef.add) .zero fun i _ => (hR i).1
  · exact Finset.sum_induction L PosSemidef (fun _ _ => PosSemidef.add) .zero fun i _ => (hL i).1

end MatrixBlocks
