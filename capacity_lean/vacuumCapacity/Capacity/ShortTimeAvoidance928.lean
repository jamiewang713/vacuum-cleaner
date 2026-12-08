import Capacity.RadialShell928
import Capacity.RadialShellArithmetic928
import Capacity.DemonRadialHistory

/-! Short-time avoidance from the draft's existing thin-thickening volume
bounds. Every stochastic input below is a proved property of the Poisson
cleaner. No H1 or H2 assumption is used. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity

theorem sphere_mass928 {d : ℕ} (hd : 0 < d) :
    volume.toSphere (univ : Set (sphere (0 : Space d) 1)) =
      ENNReal.ofReal ((d : ℝ) * unitBallCoefficient d) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball, Fintype.card_fin]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  rfl

theorem sphere_section_le_shellRate928 {d : ℕ} (hd : 2 ≤ d)
    {A : Set (Space d)} (hA : MeasurableSet A) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η)
    (hmass : ∀ s : ℝ, R < s →
      volume (cthickening η A ∩ ball 0 s) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * s ^ ((d : ℝ) / 2)))
    {r : ℝ} (hr : R ≤ r) :
    volume.toSphere {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A} ≤
      ENNReal.ofReal (shellRate928 d R η) *
        volume.toSphere (univ : Set (sphere (0 : Space d) 1)) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hr0 : 0 < r := hR.trans_le hr
  have hκ := unitBallCoefficient_pos d
  have hlower : η * r ^ (d - 1) ≤ ((r + η) ^ d - r ^ d) / d := by
    apply (le_div_iff₀ hdR).mpr
    nlinarith [shell_power_difference928 hd0 hr0 hη.le]
  have hbound : volume.toSphere {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A} *
      ENNReal.ofReal (η * r ^ (d - 1)) ≤
      ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * (r + η) ^ ((d : ℝ) / 2)) :=
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlower)).trans
      ((sphere_section_shell_le928 hd0 hA hr0 hη).trans (hmass _ (by linarith)))
  have hden : 0 < η * r ^ (d - 1) := by positivity
  have hdiv := (ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hden)))
    (Or.inl ENNReal.ofReal_ne_top)).mpr hbound
  rw [← ENNReal.ofReal_div_of_pos hden] at hdiv
  rw [sphere_mass928 hd0, ← ENNReal.ofReal_mul (shellRate928_nonneg d hR.le hη.le),
    shellRate928_mul_sphere_mass hd0 hR hη]
  apply hdiv.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (Real.sqrt (unitBallCoefficient d) / η) *
        ((r + η) ^ ((d : ℝ) / 2) / r ^ (d - 1)) := by ring
    _ ≤ (Real.sqrt (unitBallCoefficient d) / η) *
        ((R + η) ^ ((d : ℝ) / 2) / R ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left (shifted_rpow_div_pow_antitone928 hd hR hr hη.le)
        (div_nonneg (Real.sqrt_nonneg _) hη.le)
    _ = _ := by ring

theorem OrthogonallyInvariant.far_nonheavy_le928 {d : ℕ} (hd : 2 ≤ d)
    {ν : Measure (Space d)} [IsProbabilityMeasure ν]
    (hν : OrthogonallyInvariant ν) (hac : ν ≪ volume)
    {A : Set (Space d)} (hA : MeasurableSet A) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η)
    (hmass : ∀ s : ℝ, R < s →
      volume (cthickening η A ∩ ball 0 s) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * s ^ ((d : ℝ) / 2))) :
    ν (A \ ball 0 R) ≤ ENNReal.ofReal (shellRate928 d R η) := by
  apply hν.measure_le_of_sphere_sections928 (by omega) hac (hA.diff measurableSet_ball)
  intro r hr
  by_cases hrR : R ≤ r
  · apply (measure_mono (show {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A \ ball 0 R} ⊆
        {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A} from fun θ hθ => hθ.1)).trans
    exact sphere_section_le_shellRate928 hd hA hR hη hmass hrR
  · have he : {θ : sphere (0 : Space d) 1 | r • θ.1 ∈ A \ ball 0 R} = ∅ := by
      ext θ
      simp only [mem_ofPred_eq, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
      intro _ hnot
      apply hnot
      have hθ : ‖θ.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using θ.2
      simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hθ, mul_one] using lt_of_not_ge hrR
    rw [he, measure_empty]
    exact zero_le

def positiveVisit928 {d : ℕ} (A : Set (Space d)) (N : ℕ) : Set (Path d) :=
  {v | ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ v k ∈ A}

theorem measurableSet_positiveVisit928 {d : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) (N : ℕ) : MeasurableSet (positiveVisit928 A N) := by
  have he : positiveVisit928 A N = ⋃ k ∈ Finset.Icc 1 N, (fun v : Path d => v k) ⁻¹' A := by
    ext v
    simp [positiveVisit928, and_assoc, and_left_comm, and_comm]
  rw [he]
  exact MeasurableSet.biUnion (to_countable _) (fun k _ => hA.preimage (measurable_pi_apply k))

/-- Visits to a bounded old region are charged once to the original fresh
Poisson process, rather than once per time. -/
theorem UnitPoissonCountLaw.positive_visit_le_volume928 {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (N : ℕ) (E : PoissonWindow d) :
    poissonGreedyLaw μ config start (positiveVisit928 E.1 N) ≤ volume E.1 := by
  rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable
    (hProcess.greedyPath_aemeasurable start) (measurableSet_positiveVisit928 E.2.1 N)]
  apply le_trans (b := μ {ω | ¬ Disjoint (config ω).1 E.1})
  · apply measure_mono_ae
    filter_upwards [hProcess.ae_infinite hd] with ω hω
    rintro ⟨k, hk, _, hkE⟩ hvoid
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Set.disjoint_left.mp hvoid
      (greedyPath_step_spec (config ω).2 hω start j).1 hkE
  · exact hProcess.nonvoid_probability_le_volume E

theorem UnitPoissonCountLaw.transitionLaw_le_volume928 {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) {n : ℕ} (hn : 1 ≤ n) :
    transitionLaw (poissonGreedyLaw μ config) n start ≤ volume := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [transitionLaw_apply _ _ _ hA, poissonGreedyLaw,
    Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start)
      (hA.preimage (measurable_pi_apply n))]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hm : AEMeasurable (fun ω => greedyPath (config ω).1 start (j + 1)) μ :=
    (measurable_pi_apply (j + 1)).comp_aemeasurable (hProcess.greedyPath_aemeasurable start)
  have h := hProcess.greedy_endpoint_le_volume hd start j A
  rw [Measure.map_apply_of_aemeasurable hm hA] at h
  exact h

theorem UnitPoissonCountLaw.far_positive_visit_le928 {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 2 ≤ d)
    {A : Set (Space d)} (hA : MeasurableSet A) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η)
    (hmass : ∀ s : ℝ, R < s →
      volume (cthickening η A ∩ ball 0 s) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * s ^ ((d : ℝ) / 2)))
    (N : ℕ) :
    poissonGreedyLaw μ config 0 (positiveVisit928 (A \ ball 0 R) N) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (shellRate928 d R η) := by
  let := hProcess.greedyLaw_isProbabilityMeasure (0 : Space d)
  have he : positiveVisit928 (A \ ball 0 R) N =
      ⋃ k ∈ Finset.Icc 1 N, (fun v : Path d => v k) ⁻¹' (A \ ball 0 R) := by
    ext v
    simp [positiveVisit928, and_assoc, and_left_comm, and_comm]
  rw [he]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 N,
        poissonGreedyLaw μ config 0 ((fun v : Path d => v k) ⁻¹' (A \ ball 0 R)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, ENNReal.ofReal (shellRate928 d R η) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      let : IsProbabilityMeasure (transitionLaw (poissonGreedyLaw μ config) k 0) :=
        Measure.isProbabilityMeasure_map (measurable_pi_apply k).aemeasurable
      rw [← transitionLaw_apply _ _ _ (hA.diff measurableSet_ball)]
      exact (hProcess.transitionLaw_orthogonallyInvariant (by omega) k).far_nonheavy_le928 hd
        (Measure.absolutelyContinuous_of_le (hProcess.transitionLaw_le_volume928 (by omega) 0 hk1))
        hA hR hη hmass
    _ = _ := by simp [Nat.card_Icc]

theorem UnitPoissonCountLaw.nonheavy_positive_visit_le928 {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 2 ≤ d)
    {A : Set (Space d)} (hA : MeasurableSet A) {R η ε : ℝ}
    (hR : 0 < R) (hη : 0 < η)
    (hnear : volume (cthickening η A ∩ ball 0 R) ≤ ENNReal.ofReal ε)
    (hfar : ∀ s : ℝ, R < s →
      volume (cthickening η A ∩ ball 0 s) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * s ^ ((d : ℝ) / 2)))
    (N : ℕ) :
    poissonGreedyLaw μ config 0 (positiveVisit928 A N) ≤
      ENNReal.ofReal ε + (N : ℝ≥0∞) * ENNReal.ofReal (shellRate928 d R η) := by
  let E : PoissonWindow d := ⟨A ∩ ball 0 R, hA.inter measurableSet_ball,
    isBounded_ball.subset inter_subset_right⟩
  have hsub : positiveVisit928 A N ⊆ positiveVisit928 E.1 N ∪
      positiveVisit928 (A \ ball 0 R) N := by
    rintro v ⟨k, hk1, hkN, hkA⟩
    by_cases hkR : v k ∈ ball 0 R
    · exact Or.inl ⟨k, hk1, hkN, hkA, hkR⟩
    · exact Or.inr ⟨k, hk1, hkN, hkA, hkR⟩
  have hvol : volume E.1 ≤ ENNReal.ofReal ε := by
    apply (measure_mono (inter_subset_inter_left _ (self_subset_cthickening A))).trans hnear
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((hProcess.positive_visit_le_volume928 (by omega) 0 N E).trans hvol)
    (hProcess.far_positive_visit_le928 hd hA hR hη hfar N)))

theorem UnitPoissonCountLaw.nonheavy_positive_visit_from_le928 {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 2 ≤ d)
    (u : Space d) {A : Set (Space d)} (hA : MeasurableSet A) {R η ε : ℝ}
    (hR : 0 < R) (hη : 0 < η)
    (hnear : volume (cthickening η A ∩ ball u R) ≤ ENNReal.ofReal ε)
    (hfar : ∀ s : ℝ, R < s →
      volume (cthickening η A ∩ ball u s) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * s ^ ((d : ℝ) / 2)))
    (N : ℕ) :
    poissonGreedyLaw μ config u (positiveVisit928 A N) ≤
      ENNReal.ofReal ε + (N : ℝ≥0∞) * ENNReal.ofReal (shellRate928 d R η) := by
  let B := (fun z => u + z) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (by fun_prop)
  have hbnear : volume (cthickening η B ∩ ball 0 R) ≤ ENNReal.ofReal ε := by
    simpa only [B, thickened_volume_preimage_add] using hnear
  have hbfar : ∀ s : ℝ, R < s → volume (cthickening η B ∩ ball 0 s) ≤
      ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * s ^ ((d : ℝ) / 2)) := by
    intro s hs
    simpa only [B, thickened_volume_preimage_add] using hfar s hs
  have h := hProcess.nonheavy_positive_visit_le928 hd hB hR hη hbnear hbfar N
  have hlaw : poissonGreedyLaw μ config u =
      (poissonGreedyLaw μ config 0).map (fun v : Path d => fun n => u + v n) :=
    congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw u
  rw [hlaw, Measure.map_apply (by fun_prop) (measurableSet_positiveVisit928 hA N)]
  exact h

/-- The exact first-d-steps bound in the manuscript, with its existing radius
0.3 sqrt(d), thickness eta_d, and heavy-volume thresholds. -/
theorem UnitPoissonCountLaw.short_time_nonheavy_avoidance928 {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 2 ≤ d)
    (u : Space d) {A : Set (Space d)} (hA : MeasurableSet A) (c_h : ℝ)
    (hnear : volume (cthickening (sparseEta d) A ∩ ball u ((3 / 10 : ℝ) * Real.sqrt d)) ≤
      ENNReal.ofReal (Real.exp (-c_h * d)))
    (hfar : ∀ s : ℝ, (3 / 10 : ℝ) * Real.sqrt d < s →
      volume (cthickening (sparseEta d) A ∩ ball u s) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * s ^ ((d : ℝ) / 2))) :
    poissonGreedyLaw μ config u (positiveVisit928 A d) ≤ ENNReal.ofReal
      (Real.exp (-c_h * d) +
        (((3 / 10 : ℝ) * Real.sqrt d) / sparseEta d) *
          (1 + sparseEta d / ((3 / 10 : ℝ) * Real.sqrt d)) ^ ((d : ℝ) / 2) /
            Real.sqrt (unitBallCoefficient d * ((3 / 10 : ℝ) * Real.sqrt d) ^ d)) := by
  have hd0 : 0 < d := by omega
  have hR : 0 < (3 / 10 : ℝ) * Real.sqrt d := by positivity
  have hη := sparseEta_pos hd0
  have h := hProcess.nonheavy_positive_visit_from_le928 hd u hA hR hη hnear hfar d
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ← ENNReal.ofReal_add (Real.exp_pos _).le, shellRate928_dimension_mul hd0 hR hη] at h
  · exact h
  · exact mul_nonneg (Nat.cast_nonneg d) (shellRate928_nonneg d hR.le hη.le)

end Capacity
