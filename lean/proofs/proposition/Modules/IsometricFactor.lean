import Mathlib

namespace IsometricFactor

/-- Two operators on a finite-dimensional inner-product space with the same
pointwise norm differ by a linear isometry of the entire space. -/
theorem exists_isometry_equiv_comp
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (A P : E →ₗ[𝕜] E)
    (hNorm : ∀ x, ‖A x‖ = ‖P x‖) :
    ∃ U : E ≃ₗᵢ[𝕜] E, ∀ x, U (P x) = A x := by
  classical
  have hEq (x y : E) (h : P x = P y) : A x = A y := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, hNorm, map_sub, h, sub_self, norm_zero]
  let preimage (s : P.range) : E :=
    Classical.choose (LinearMap.mem_range.mp s.property)
  have hPreimage (s : P.range) : P (preimage s) = s :=
    Classical.choose_spec (LinearMap.mem_range.mp s.property)
  let f : P.range →ₗ[𝕜] E :=
    { toFun := fun s => A (preimage s)
      map_add' := fun x y => by
        rw [← map_add]
        apply hEq
        simp only [map_add, hPreimage, Submodule.coe_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, ← map_smul]
        apply hEq
        simp only [map_smul, hPreimage, Submodule.coe_smul] }
  let iso : P.range →ₗᵢ[𝕜] E :=
    { toLinearMap := f
      norm_map' := fun s => by change ‖A (preimage s)‖ = ‖s‖; rw [hNorm, hPreimage]; rfl }
  have hSurjective : Function.Surjective iso.extend :=
    LinearMap.surjective_of_injective iso.extend.injective
  refine ⟨LinearIsometryEquiv.ofSurjective iso.extend hSurjective, ?_⟩
  intro x
  let rangeX : P.range := ⟨P x, ⟨x, rfl⟩⟩
  change (LinearIsometryEquiv.ofSurjective iso.extend hSurjective) (rangeX : E) = A x
  rw [LinearIsometryEquiv.coe_ofSurjective, LinearIsometry.extend_apply]
  exact hEq _ _ (hPreimage rangeX)

end IsometricFactor
