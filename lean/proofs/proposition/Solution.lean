import Target
import UniformBoundReduction
import MatrixBlocks
import SymmetricNormMonotone
import SharpWitness

open Matrix BourinLeeSymmetricNorm

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, fun _ h => SharpWitness.sqrt_two_le_of_uniform_bound h⟩
  intro n m _ _ X N hN S P hS hP
  obtain ⟨hSpos, U, hMajorant⟩ := MatrixBlocks.symmetric_majorant X P hS hP
  exact UniformBoundReduction.bound_of_majorant hN
    (SymmetricNormMonotone.positive_monotone hN) hSpos U hMajorant
