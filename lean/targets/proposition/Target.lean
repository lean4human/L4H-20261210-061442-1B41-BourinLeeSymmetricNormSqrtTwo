import Mathlib

open scoped BigOperators

abbrev BourinLeeSymmetricNorm.Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def BourinLeeSymmetricNorm.IsSymmetricNorm {n : ℕ} (N : BourinLeeSymmetricNorm.Mat n → ℝ) : Prop :=
  (∀ A, 0 ≤ N A) ∧
  (∀ A, N A = 0 ↔ A = 0) ∧
  (∀ A B, N (A + B) ≤ N A + N B) ∧
  (∀ (a : ℂ) A, N (a • A) = ‖a‖ * N A) ∧
  (∀ (U V : Matrix.unitaryGroup (Fin n) ℂ) A,
    N ((U : BourinLeeSymmetricNorm.Mat n) * A * (V : BourinLeeSymmetricNorm.Mat n)) = N A)

open scoped ComplexOrder in
def BourinLeeSymmetricNorm.IsModulus {n : ℕ} (X P : BourinLeeSymmetricNorm.Mat n) : Prop :=
  P.PosSemidef ∧ P * P = Matrix.conjTranspose X * X

def BourinLeeSymmetricNorm.IsSymmetricModulus {n : ℕ} (X P : BourinLeeSymmetricNorm.Mat n) : Prop :=
  ∃ R L : BourinLeeSymmetricNorm.Mat n,
    BourinLeeSymmetricNorm.IsModulus X R ∧
    BourinLeeSymmetricNorm.IsModulus (Matrix.conjTranspose X) L ∧
    P = (1 / 2 : ℂ) • (R + L)

def BourinLeeSymmetricNorm.IsUniformBound (c : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (X : Fin m → BourinLeeSymmetricNorm.Mat n) (N : BourinLeeSymmetricNorm.Mat n → ℝ),
      BourinLeeSymmetricNorm.IsSymmetricNorm N →
      ∀ (S : BourinLeeSymmetricNorm.Mat n) (P : Fin m → BourinLeeSymmetricNorm.Mat n),
        BourinLeeSymmetricNorm.IsSymmetricModulus (∑ k, X k) S →
        (∀ k, BourinLeeSymmetricNorm.IsSymmetricModulus (X k) (P k)) →
        N S ≤ c * N (∑ k, P k)

def wishpool_target_prop : Prop :=
  IsLeast {c : ℝ | BourinLeeSymmetricNorm.IsUniformBound c} (Real.sqrt 2)
