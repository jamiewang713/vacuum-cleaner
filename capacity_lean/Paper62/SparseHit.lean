import Paper62.SparseOverlap
import Capacity.FirstLargeJump

/-! Fresh-walk entrance into a deterministic sparse prefix, in physical units. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Capacity.Paper62

private theorem landingDensity_le_one {d : ℕ} (j : ℕ) (v : Path d) (z : Space d) :
    landingDensity j v z ≤ 1 := by
  by_cases hz : z ∈ (openSearchHistory v j)ᶜ
  · rw [landingDensity, indicator_of_mem hz]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
  · simp [landingDensity, hz]

theorem capped_entrance_of_overlap {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (j : ℕ) {F A : Set (Space d)} (hF : MeasurableSet F)
    (hA : MeasurableSet A) (r : ℝ) (p : ℝ≥0∞) (overlap : ∀ x ∉ F, volume (ball x r ∩ A) ≤ p) :
    μ {ω | greedyPath (config ω).1 start j ∉ F ∧ greedyPath (config ω).1 start (j+1) ∈ A ∧
      dist (greedyPath (config ω).1 start (j+1)) (greedyPath (config ω).1 start j) ≤ r} ≤ p := by
  let B := {p : Path d × Space d | p.1 j ∉ F ∧ p.2 ∈ A ∧ dist p.2 (p.1 j) ≤ r}
  have hv : Measurable (fun p : Path d × Space d => p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hB : MeasurableSet B := (hF.compl.preimage hv).inter ((hA.preimage measurable_snd).inter
    (measurableSet_le (measurable_snd.dist hv) measurable_const))
  let := hp.isProbabilityMeasure
  let : IsProbabilityMeasure (μ.map (fun ω => greedyPrefix start j (config ω))) :=
    Measure.isProbabilityMeasure_map
    ((measurable_freezePath j).comp_aemeasurable (hp.greedyPath_aemeasurable start))
  have h := next_landing_density hp hd start j hB
  simp only [B, mem_ofPred_eq, greedyPrefix, min_self] at h
  rw [h]
  have hslice (v : Path d) : (∫⁻ z in (fun y => (v,y)) ⁻¹' B, landingDensity j v z ∂volume) ≤ p := by
    by_cases hvF : v j ∈ F
    · simp [B, hvF]
    · have hsec : (fun y => (v,y)) ⁻¹' B = closedBall (v j) r ∩ A := by
        ext y
        simp [B, hvF, and_comm]
      change (∫⁻ z in (fun y => (v,y)) ⁻¹' B, landingDensity j v z ∂volume) ≤ _
      rw [hsec]
      calc
        _ ≤ ∫⁻ _ in closedBall (v j) r ∩ A, (1 : ℝ≥0∞) ∂volume :=
          lintegral_mono (landingDensity_le_one j v)
        _ = volume (ball (v j) r ∩ A) := by simp [marked_closedBall_volume_eq_ball hd]
        _ ≤ _ := overlap (v j) hvF
  exact (lintegral_mono hslice).trans (by simp)

/-- At a deterministic old history, the fresh walk can first enter either on a
capped step or on a long step. The two terms bound these events through any
horizon satisfying the stated geometric inequality. -/
theorem fresh_hit_sparse_history_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (W : Path d) {N t : ℕ} (ht : t ≤ N)
    {H : ℝ} (hs : sparsePositions (unitVolumeRadius d) H W N)
    (hc : ∀ i < t, dist (W i) (W (i+1)) ≤ 1.05 * unitVolumeRadius d)
    (start : Space d) (hout : start ∉ openSearchHistory W t) (m : ℕ)
    (hm : (m : ℝ) * (Real.sqrt 3 / 2)^d ≤ 1/2) :
    μ {ω | ∃ j < m, greedyPath (config ω).1 start (j+1) ∈ openSearchHistory W t} ≤
      (m : ℝ≥0∞) * ENNReal.ofReal (H * (2.1 : ℝ)^4 * (1.05 * Real.sqrt 3 / 2)^d) +
      (m : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(1.05 : ℝ)^d / 2)) := by
  classical
  let F := openSearchHistory W t
  let r := 1.05 * unitVolumeRadius d
  let V (ω : Ω) := greedyPath (config ω).1 start
  let E (i : ℕ) := {ω | V ω i ∉ F ∧ V ω (i+1) ∈ F ∧ dist (V ω (i+1)) (V ω i) ≤ r}
  have hsub : {ω | ∃ j < m, V ω (j+1) ∈ F} ⊆
      (⋃ i ∈ Finset.range m, E i) ∪ V ⁻¹' finiteJumpEvent m r := by
    rintro ω ⟨j, hj, hhit⟩
    have hex : ∃ i, V ω (i+1) ∈ F := ⟨j, hhit⟩
    let i := Nat.find hex
    have hi : i < m := (Nat.find_min' hex hhit).trans_lt hj
    have hbefore : V ω i ∉ F := by
      cases he : i with
      | zero => simpa [V, F, greedyPath, walkState] using hout
      | succ k => exact Nat.find_min hex (show k < i by omega)
    by_cases hlong : r ≤ dist (V ω i) (V ω (i+1))
    · exact Or.inr ⟨i, hi, hlong⟩
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hbefore, Nat.find_spec hex,
        (dist_comm _ _).trans_le (le_of_not_ge hlong)⟩)
  have mF : MeasurableSet F := (measurableSet_openSearchHistory t).preimage (measurable_const.prodMk measurable_id)
  have hcap := (measure_biUnion_finset_le (μ := μ) (Finset.range m) E).trans
    (Finset.sum_le_sum (fun i _ => capped_entrance_of_overlap hp hd start i mF mF r _
      (sparse_ball_overlap_le hd W ht hs hc)))
  have hbig := hp.first_large_jump_tail hd start m
    (mul_pos (by norm_num : (0 : ℝ) < 1.05) (unitVolumeRadius_pos d)) hm
  rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable start)
    (measurableSet_finiteJumpEvent _ _), Measure.addHaar_ball_mul_of_pos volume _
    (by norm_num : (0 : ℝ) < 1.05), finrank_euclideanSpace_fin, volume_ball_unitVolumeRadius hd,
    mul_one, ENNReal.toReal_ofReal (by positivity)] at hbig
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add (by simpa [nsmul_eq_mul] using hcap) hbig)

theorem eventually_scaled_polynomial_le {b K : ℝ} (hb : 1 < b) (hK : 0 < K) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, K * (d : ℝ)^k ≤ b^d := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k hb).bound
    (inv_pos.mpr hK)] with d hd
  have h : (d : ℝ)^k ≤ K⁻¹ * b^d := by
    simpa only [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg d) k),
      Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hb.le) d)] using hd
  calc
    _ ≤ K * (K⁻¹ * b^d) := mul_le_mul_of_nonneg_left h hK.le
    _ = _ := by field_simp

/-- The short-lag part of the sparse-history hitting estimate on page 12.
The dimension threshold and the exponential rate are uniform in the history,
the starting point outside it, and every horizon through `d^100`. -/
theorem short_time_sparse_hit :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ h₁ : ℝ, h₁ ≤ h₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config → ∀ (W : Path d) {N t : ℕ}, t ≤ N →
      sparsePositions (unitVolumeRadius d) (Real.exp (h₁*d)) W N →
      (∀ i < t, dist (W i) (W (i+1)) ≤ 1.05 * unitVolumeRadius d) →
      ∀ start ∉ openSearchHistory W t, ∀ m ≤ d^100,
      μ {ω | ∃ j < m, greedyPath (config ω).1 start (j+1) ∈ openSearchHistory W t} ≤
        ENNReal.ofReal (Real.exp (-c*d)) := by
  refine ⟨-Real.log 0.95, Real.log 1.01, neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)),
    Real.log_pos (by norm_num), ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_scaled_polynomial_le (by norm_num : (1 : ℝ) < 1.01)
      (by norm_num : (0 : ℝ) < 2*2.1^4) 100,
    eventually_scaled_polynomial_le (by norm_num : (1 : ℝ) < 1.05)
      (by norm_num : (0 : ℝ) < 2) 1] with d hd hpoly hgrowth
  intro h₁ hh Ω _ μ config hp W N t ht hs hc start hout m hm
  have hm' : (m : ℝ) ≤ (d : ℝ)^100 := by exact_mod_cast hm
  have hK : 2*2.1^4*(m : ℝ) ≤ (1.01 : ℝ)^d :=
    (mul_le_mul_of_nonneg_left hm' (by norm_num)).trans hpoly
  have hM : 2*(m : ℝ) ≤ 1.01^d := by linarith only [hK, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hroot : Real.sqrt 3 ≤ 1.74 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_nonneg (Real.sqrt 3 - 1.74)]
  have hgeom : (m : ℝ)*(Real.sqrt 3 / 2)^d ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right hM (pow_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2) d)
    rw [← mul_pow] at h
    have hb : (1.01 : ℝ) * (Real.sqrt 3 / 2) ≤ 1 := by linarith
    have hg := pow_le_pow_left₀ (by positivity) hb d
    rw [one_pow] at hg
    linarith
  apply (fresh_hit_sparse_history_le hp hd W ht hs hc start hout m hgeom).trans
  have hH : Real.exp (h₁*d) ≤ (1.01 : ℝ)^d := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 1.01)] using Real.exp_le_exp.mpr hh
  have hA : 2*((m : ℝ)*(Real.exp (h₁*d)*2.1^4*(1.05*Real.sqrt 3/2)^d)) ≤ 0.95^d := by
    calc
      _ = (2*2.1^4*m) * Real.exp (h₁*d) * (1.05*Real.sqrt 3/2)^d := by ring
      _ ≤ 1.01^d * 1.01^d * (1.05*Real.sqrt 3/2)^d := by gcongr
      _ = ((1.01 : ℝ)*1.01*(1.05*Real.sqrt 3/2))^d := by rw [mul_pow, mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have he' : Real.exp (-(1.05 : ℝ)^d / 2) ≤ (1/2 : ℝ)^d := by
    calc
      _ ≤ Real.exp ((d : ℝ) * (-1)) := Real.exp_le_exp.mpr (by
        rw [pow_one] at hgrowth
        linarith)
      _ = (Real.exp (-1))^d := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _
  have hB : 2*((m : ℝ)*Real.exp (-(1.05 : ℝ)^d / 2)) ≤ 0.95^d := by
    rw [← mul_assoc]
    calc
      _ ≤ 1.01^d * (1/2 : ℝ)^d := by gcongr
      _ = ((1.01 : ℝ)*(1/2))^d := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by norm_num),
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hA, hB]

end Capacity.Paper62
