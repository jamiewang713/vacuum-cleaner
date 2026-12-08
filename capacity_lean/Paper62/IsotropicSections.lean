import Paper62.FarSparseHit
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Regular

/-! Angular estimates for an isotropic endpoint that can have singular radial
law, as occurs for the fallback step of the cutoff process. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Paper62

/-- An open target whose positive-radius sections have surface fraction at
most `c` has probability at most `c` for every orthogonally invariant law.
Convolving with a uniform small ball permits use of the Lebesgue-density
argument on each compact subset of the target. -/
theorem isotropic_open_set_le_of_sections {d : ℕ} (hd : 0 < d)
    {ν : Measure (Space d)} [IsProbabilityMeasure ν] (hν : OrthogonallyInvariant ν)
    {A : Set (Space d)} (hA : IsOpen A) {c : ℝ≥0∞}
    (hs : ∀ r : ℝ, 0 < r → volume.toSphere {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A} ≤
      c * volume.toSphere (univ : Set (sphere (0 : Space d) 1))) : ν A ≤ c := by
  rw [hA.measure_eq_iSup_isCompact ν]
  refine iSup_le (fun K => iSup_le (fun hKA => iSup_le (fun hK => ?_)))
  obtain ⟨ε, hε, hinside⟩ := hK.exists_thickening_subset_open hA hKA
  let B := ball (0 : Space d) ε
  let β := (volume B)⁻¹ • volume.restrict B
  have hB : MeasurableSet B := measurableSet_ball
  have hmass : (volume B)⁻¹ * volume B = 1 := ENNReal.inv_mul_cancel
    (measure_ball_pos volume _ hε).ne' (measure_ball_lt_top ..).ne
  have hball : β B = 1 := by simp only [β, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
    inter_self, hmass]
  let : IsProbabilityMeasure β := ⟨by simpa [β, Measure.smul_apply] using hmass⟩
  have hβ : OrthogonallyInvariant β := by
    intro T
    have hpre : T ⁻¹' B = B := by
      simpa only [B, map_zero] using T.isometry.preimage_ball (0 : Space d) ε
    have he := Measure.restrict_map (μ := (volume : Measure (Space d))) T.continuous.measurable hB
    rw [hpre, T.measurePreserving.map_eq] at he
    dsimp only [β]
    rw [Measure.map_smul, ← he]
  have hconv : OrthogonallyInvariant (ν ∗ β) := by
    intro T
    change (ν ∗ β).map T.toContinuousLinearEquiv.toContinuousLinearMap = _
    rw [Measure.map_conv_continuousLinearMap]
    exact congrArg₂ (· ∗ ·) (hν T) (hβ T)
  have hac : β ≪ volume := by
    intro S hnull
    simp only [β, Measure.smul_apply, smul_eq_mul]
    rw [Measure.absolutelyContinuous_of_le Measure.restrict_le_self hnull, mul_zero]
  apply le_trans _ (hconv.measure_le_of_sphere_sections928 hd (Measure.conv_absolutelyContinuous hac)
    hA.measurableSet hs)
  have hsub : K ×ˢ B ⊆ (fun p : Space d × Space d => p.1+p.2) ⁻¹' A := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply hinside
    exact mem_thickening_iff.mpr ⟨x, hx, by simpa [B, mem_ball, dist_eq_norm] using hy⟩
  exact (show ν K = (ν.prod β) (K ×ˢ B) by rw [Measure.prod_prod, hball, mul_one]).le.trans
    ((measure_mono hsub).trans_eq (Measure.map_apply (by fun_prop) hA.measurableSet).symm)

/-- Angular contribution to a visit at a late lag in Lemma 2.2, including
isotropic laws concentrated on spheres. The radius is measured from the
fresh starting point and `W` uses absolute coordinates. -/
theorem isotropic_far_sparse_hit {d : ℕ} (hd : 5 ≤ d) {ν : Measure (Space d)}
    [IsProbabilityMeasure ν] (hν : OrthogonallyInvariant ν) (W : Path d)
    {N t : ℕ} (ht : t ≤ N) {a H : ℝ} (ha : 0 < a) (hs : sparsePositions a H W N)
    (hc : ∀ i < t, dist (W i) (W (i+1)) ≤ 1.05*a) (x : Space d) {s : ℝ} (hs₂ : 2 ≤ s) :
    ν {z | x+z ∈ openSearchHistory W t ∧ s*a < ‖z‖} ≤
      ENNReal.ofReal (16*H*(2.1 : ℝ)^(d-1)/s^(d-5)) := by
  have hF (n : ℕ) : IsOpen (openSearchHistory W n) := by
    induction n with
    | zero => exact isOpen_empty
    | succ n ih => exact ih.union isOpen_ball
  apply isotropic_open_set_le_of_sections (by omega) hν
    (((hF t).preimage (continuous_const.add continuous_id)).inter
      (isOpen_lt continuous_const continuous_norm))
  intro r hr
  by_cases hfar : s*a < r
  · have h := far_sparse_sphere_section hd W ht ha hs hc x hs₂ ((le_div_iff₀ ha).mpr hfar.le)
    rw [div_mul_cancel₀ r ha.ne'] at h
    exact (measure_mono (fun θ hθ => hθ.1)).trans h
  · have he : {θ : sphere (0 : Space d) 1 | x+r • θ.1 ∈ openSearchHistory W t ∧ s*a < ‖r • θ.1‖} = ∅ := by
      ext θ
      simp [norm_smul, abs_of_pos hr, hfar]
    change volume.toSphere {θ : sphere (0 : Space d) 1 | x+r • θ.1 ∈ openSearchHistory W t ∧ s*a < ‖r • θ.1‖} ≤ _
    rw [he, measure_empty]
    exact zero_le

end Capacity.Paper62
