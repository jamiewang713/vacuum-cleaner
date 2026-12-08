import Paper62.CutoffIsotropy
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Independent resampling of the direction of an isotropic block endpoint. -/

noncomputable section
open MeasureTheory Set Metric Complex
open scoped RealInnerProductSpace

namespace Capacity.Paper62

private theorem isotropic_charFun {d : ℕ} {ν : Measure (Space d)} (hν : OrthogonallyInvariant ν)
    {v w : Space d} (h : ‖v‖ = ‖w‖) : charFun ν v = charFun ν w := by
  let T := (ℝ ∙ (v-w))ᗮ.reflection
  have hT : T v = w := Submodule.reflection_sub h
  calc
    charFun ν v = charFun (ν.map T) w := by
      rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop), ← hT]
      simp [T.inner_map_map]
    _ = _ := by rw [hν T]

/-- For any rotation-invariant probability law, replacing the direction by an
independent uniform direction preserves the entire endpoint law. This includes
a possible atom at the origin and arbitrary atoms in the radial law. -/
theorem isotropic_resample_direction {d : ℕ} (hd : 0 < d) {ν : Measure (Space d)}
    [IsProbabilityMeasure ν] (hν : OrthogonallyInvariant ν) :
    (ν.prod (uniformDirection d)).map (fun p => ‖p.1‖ • p.2.1) = ν := by
  let μ := uniformDirection d
  let : IsProbabilityMeasure μ := uniformDirection_probability hd
  let σ := μ.map (Subtype.val : sphere (0 : Space d) 1 → Space d)
  have hσ : OrthogonallyInvariant σ := by
    intro T
    have hm : Measurable (rotateDirection T) := by unfold rotateDirection; fun_prop
    change (μ.map Subtype.val).map T = μ.map Subtype.val
    rw [Measure.map_map T.continuous.measurable measurable_subtype_coe]
    change μ.map (Subtype.val ∘ rotateDirection T) = μ.map Subtype.val
    rw [← Measure.map_map measurable_subtype_coe hm, uniformDirection_rotation]
  have hchar (v : Space d) : charFun σ v =
      ∫ θ : sphere (0 : Space d) 1, exp (↑⟪θ.1,v⟫ * I) ∂μ := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  apply Measure.ext_of_charFun
  funext v
  let F := fun (x : Space d) (θ : sphere (0 : Space d) 1) => exp (↑⟪‖x‖ • θ.1,v⟫ * I)
  let G := fun (x : Space d) (θ : sphere (0 : Space d) 1) => exp (↑⟪x,‖v‖ • θ.1⟫ * I)
  have hF : Integrable (Function.uncurry F) (ν.prod μ) := by
    apply Integrable.of_bound (by dsimp [Function.uncurry,F]; fun_prop) 1
    simp [Function.uncurry,F]
  have hG : Integrable (Function.uncurry G) (ν.prod μ) := by
    apply Integrable.of_bound (by dsimp [Function.uncurry,G]; fun_prop) 1
    simp [Function.uncurry,G]
  have he (x : Space d) : ∫ θ, F x θ ∂μ = ∫ θ, G x θ ∂μ := by
    have h := isotropic_charFun hσ (v := ‖x‖ • v) (w := ‖v‖ • x)
      (by simp [norm_smul, mul_comm])
    rw [hchar, hchar] at h
    simpa only [F,G,real_inner_smul_right,real_inner_smul_left,real_inner_comm x] using h
  calc
    _ = ∫ p, Function.uncurry F p ∂ν.prod μ := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      rfl
    _ = ∫ x, ∫ θ, F x θ ∂μ ∂ν := integral_prod _ hF
    _ = ∫ x, ∫ θ, G x θ ∂μ ∂ν := integral_congr_ae (.of_forall he)
    _ = ∫ θ, charFun ν (‖v‖ • θ.1) ∂μ := integral_integral_swap hG
    _ = ∫ _ : sphere (0 : Space d) 1, charFun ν v ∂μ :=
      integral_congr_ae (.of_forall fun θ => isotropic_charFun hν (by simp [norm_smul]))
    _ = _ := by simp

end Capacity.Paper62
