import Capacity.IsotropicBallMass
import Capacity.PoissonEndpointBound
import Capacity.SparseSetAvoidance928
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! Radial-shell estimates for the thinly thickened history in the September draft.
The radial representation is derived from orthogonal invariance and absolute
continuity; it is not an extra hypothesis on the Poisson cleaner. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Classical
namespace Capacity

theorem OrthogonallyInvariant.closedBall_eq_of_norm_eq {d : ℕ}
    {ν : Measure (Space d)} (hν : OrthogonallyInvariant ν)
    {u v : Space d} (huv : ‖u‖ = ‖v‖) (r : ℝ) :
    ν (closedBall u r) = ν (closedBall v r) := by
  let T := (ℝ ∙ (u - v))ᗮ.reflection
  have hT : T u = v := Submodule.reflection_sub huv
  have hpre : T ⁻¹' closedBall v r = closedBall u r := by
    rw [← hT]
    exact T.isometry.preimage_closedBall u r
  calc
    _ = ν (T ⁻¹' closedBall v r) := congrArg ν hpre.symm
    _ = (ν.map T) (closedBall v r) :=
      (Measure.map_apply T.continuous.measurable measurableSet_closedBall).symm
    _ = _ := by rw [hν T]

def radialDensity928 {d : ℕ} (ν : Measure (Space d)) (x : Space d) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ν (closedBall x (1 / ((n : ℝ) + 1))) /
    volume (closedBall (0 : Space d) (1 / ((n : ℝ) + 1)))) atTop

theorem measurable_radialDensity928 {d : ℕ} (ν : Measure (Space d))
    [SFinite ν] : Measurable (radialDensity928 ν) := by
  apply Measurable.liminf
  intro n
  apply Measurable.div _ measurable_const
  exact measurable_measure_prodMk_left (show MeasurableSet
    {p : Space d × Space d | dist p.2 p.1 ≤ 1 / ((n : ℝ) + 1)} from
      measurableSet_le (by fun_prop) measurable_const)

theorem OrthogonallyInvariant.radialDensity928_eq {d : ℕ}
    {ν : Measure (Space d)} (hν : OrthogonallyInvariant ν)
    {u v : Space d} (huv : ‖u‖ = ‖v‖) :
    radialDensity928 ν u = radialDensity928 ν v := by
  unfold radialDensity928
  congr 1
  funext n
  rw [hν.closedBall_eq_of_norm_eq huv]

theorem radialDensity928_ae_eq {d : ℕ} (ν : Measure (Space d))
    [IsFiniteMeasure ν] : radialDensity928 ν =ᵐ[volume] ν.rnDeriv volume := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => by simp only [mem_Ioi]; positivity)⟩
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν (volume : Measure (Space d))] with x hx
  have h := (hx.comp ht).liminf_eq
  simpa only [radialDensity928, Function.comp_def,
    Measure.addHaar_closedBall_center volume x] using h

theorem withDensity_radialDensity928 {d : ℕ} (ν : Measure (Space d))
    [IsFiniteMeasure ν] (hν : ν ≪ volume) :
    volume.withDensity (radialDensity928 ν) = ν := by
  rw [withDensity_congr_ae (radialDensity928_ae_eq ν)]
  exact ν.withDensity_rnDeriv_eq volume hν

theorem lintegral_polar928 {d : ℕ} (hd : 0 < d)
    (f : Space d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ r : Ioi (0 : ℝ),
      ∫⁻ θ : sphere (0 : Space d) 1, f (r.1 • θ.1) ∂volume.toSphere
        ∂Measure.volumeIoiPow (d - 1) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let g := fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1)
  have hg : Measurable g := hf.comp (by fun_prop)
  calc
    _ = ∫⁻ x : ({(0 : Space d)}ᶜ : Set (Space d)), f x.1 ∂volume.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = ∫⁻ p, g p ∂volume.toSphere.prod (Measure.volumeIoiPow (d - 1)) := by
      have h := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
        |>.lintegral_comp_emb (Homeomorph.measurableEmbedding _) g
      simpa only [g, finrank_euclideanSpace_fin, ← homeomorphUnitSphereProd_symm_apply_coe,
        Homeomorph.symm_apply_apply] using h
    _ = _ := by
      rw [lintegral_prod g hg.aemeasurable]
      exact lintegral_lintegral_swap hg.aemeasurable

theorem polar_map928 {d : ℕ} (hd : 0 < d) :
    (volume.toSphere.prod (Measure.volumeIoiPow (d - 1))).map
      (fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => p.2.1 • p.1.1) = volume := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (by fun_prop) hA]
  have h := lintegral_polar928 hd (A.indicator (1 : Space d → ℝ≥0∞))
    (measurable_const.indicator hA)
  rw [lintegral_indicator_one hA] at h
  let E := (fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => p.2.1 • p.1.1) ⁻¹' A
  have hE : MeasurableSet E := hA.preimage (by fun_prop)
  have hf : Measurable (E.indicator (1 : sphere (0 : Space d) 1 × Ioi (0 : ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator hE
  change (volume.toSphere.prod (Measure.volumeIoiPow (d - 1))) E = volume A
  rw [← lintegral_indicator_one hE, lintegral_prod _ hf.aemeasurable]
  calc
    _ = ∫⁻ r : Ioi (0 : ℝ), ∫⁻ θ : sphere (0 : Space d) 1,
        E.indicator 1 (θ, r) ∂volume.toSphere ∂Measure.volumeIoiPow (d - 1) :=
      lintegral_lintegral_swap (f := fun θ r => E.indicator 1 (θ, r)) hf.aemeasurable
    _ = volume A := h.symm

theorem OrthogonallyInvariant.measure_le_of_sphere_sections928 {d : ℕ}
    (hd : 0 < d) {ν : Measure (Space d)} [IsProbabilityMeasure ν]
    (hν : OrthogonallyInvariant ν) (hac : ν ≪ volume)
    {A : Set (Space d)} (hA : MeasurableSet A) {c : ℝ≥0∞}
    (hsections : ∀ r : ℝ, 0 < r →
      volume.toSphere {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A} ≤
        c * volume.toSphere (univ : Set (sphere (0 : Space d) 1))) :
    ν A ≤ c := by
  let e : Space d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let f := radialDensity928 ν
  have hf : Measurable f := measurable_radialDensity928 ν
  have hrad (r : Ioi (0 : ℝ)) (θ : sphere (0 : Space d) 1) :
      f (r.1 • θ.1) = f (r.1 • e) := by
    apply hν.radialDensity928_eq
    simp only [norm_smul, Real.norm_eq_abs, he,
      show ‖θ.1‖ = 1 by simpa only [mem_sphere, dist_zero_right] using θ.2]
  have hformula (B : Set (Space d)) (hB : MeasurableSet B) :
      ν B = ∫⁻ r : Ioi (0 : ℝ), f (r.1 • e) *
        volume.toSphere {θ : sphere (0 : Space d) 1 | r.1 • θ.1 ∈ B}
        ∂Measure.volumeIoiPow (d - 1) := by
    conv_lhs => rw [← withDensity_radialDensity928 ν hac, withDensity_apply _ hB]
    rw [← lintegral_indicator hB, lintegral_polar928 hd _ (hf.indicator hB)]
    apply lintegral_congr
    intro r
    have hsec : MeasurableSet {θ : sphere (0 : Space d) 1 | r.1 • θ.1 ∈ B} :=
      hB.preimage (by fun_prop)
    calc
      _ = ∫⁻ θ : sphere (0 : Space d) 1,
          ({θ : sphere (0 : Space d) 1 | r.1 • θ.1 ∈ B}).indicator
            (fun _ => f (r.1 • e)) θ ∂volume.toSphere := by
        apply lintegral_congr
        intro θ
        by_cases hθ : r.1 • θ.1 ∈ B <;> simp [indicator, hθ, hrad]
      _ = _ := by rw [lintegral_indicator hsec]; simp
  have htotal : (∫⁻ r : Ioi (0 : ℝ), f (r.1 • e) *
      volume.toSphere (univ : Set (sphere (0 : Space d) 1))
        ∂Measure.volumeIoiPow (d - 1)) = 1 := by
    simpa using (hformula univ MeasurableSet.univ).symm
  rw [hformula A hA]
  calc
    _ ≤ ∫⁻ r : Ioi (0 : ℝ), c * (f (r.1 • e) *
        volume.toSphere (univ : Set (sphere (0 : Space d) 1)))
        ∂Measure.volumeIoiPow (d - 1) := by
      apply lintegral_mono
      intro r
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_left (hsections r.1 r.2) (f (r.1 • e))
    _ = c := by rw [lintegral_const_mul _ (by fun_prop), htotal, mul_one]

theorem sphere_section_shell_le928 {d : ℕ} (hd : 0 < d)
    {A : Set (Space d)} (hA : MeasurableSet A) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) :
    volume.toSphere {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A} *
      ENNReal.ofReal (((r + η) ^ d - r ^ d) / d) ≤
      volume (cthickening η A ∩ ball 0 (r + η)) := by
  let E := {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A}
  let a : Ioi (0 : ℝ) := ⟨r, hr⟩
  let b : Ioi (0 : ℝ) := ⟨r + η, by change 0 < r + η; positivity⟩
  let J : Set (Ioi (0 : ℝ)) := Iio b \ Iio a
  have hE : MeasurableSet E := hA.preimage (by fun_prop)
  have hJ : MeasurableSet J := measurableSet_Iio.diff measurableSet_Iio
  have hrad : Measure.volumeIoiPow (d - 1) J =
      ENNReal.ofReal (((r + η) ^ d - r ^ d) / d) := by
    have hab : a ≤ b := by change r ≤ r + η; linarith
    dsimp only [J]
    rw [measure_sdiff (Iio_subset_Iio hab)
      measurableSet_Iio.nullMeasurableSet]
    · rw [Measure.volumeIoiPow_apply_Iio, Measure.volumeIoiPow_apply_Iio,
        Nat.sub_add_cancel hd, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel,
        ← ENNReal.ofReal_sub _ (by dsimp [a]; positivity)]
      congr 1
      dsimp [a, b]
      ring
    · simp only [Measure.volumeIoiPow_apply_Iio, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true]
  have hsub : E ×ˢ J ⊆ (fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) =>
      p.2.1 • p.1.1) ⁻¹' (cthickening η A ∩ ball 0 (r + η)) := by
    rintro ⟨θ, s⟩ ⟨hθ, hs⟩
    have hsr : r ≤ s.1 := by exact not_lt.mp hs.2
    have hsu : s.1 < r + η := hs.1
    have hθn : ‖θ.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using θ.2
    refine ⟨mem_cthickening_of_dist_le _ (r • θ.1) η A hθ ?_, ?_⟩
    · rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hθn, mul_one,
        abs_of_nonneg (sub_nonneg.mpr hsr)]
      linarith
    · simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show 0 < s.1 from s.2), hθn, mul_one] using hsu
  have hF : MeasurableSet (cthickening η A ∩ ball (0 : Space d) (r + η)) :=
    isClosed_cthickening.measurableSet.inter measurableSet_ball
  calc
    _ = (volume.toSphere.prod (Measure.volumeIoiPow (d - 1))) (E ×ˢ J) := by
      rw [Measure.prod_prod, hrad]
    _ ≤ _ := by
      have h : (volume.toSphere.prod (Measure.volumeIoiPow (d - 1))) (E ×ˢ J) ≤
          (volume.toSphere.prod (Measure.volumeIoiPow (d - 1)))
            ((fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => p.2.1 • p.1.1) ⁻¹'
              (cthickening η A ∩ ball 0 (r + η))) := measure_mono hsub
      rw [← Measure.map_apply (by fun_prop) hF, polar_map928 hd] at h
      exact h

end Capacity
