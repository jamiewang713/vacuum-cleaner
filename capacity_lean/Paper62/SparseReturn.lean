import Paper62.FarSparseHit
import Paper62.SparseHit
import Paper62.OverlapTail
import Mathlib.Analysis.PSeries

/-! Summation of late visits to a sparse history, with the radial return
estimate from Proposition 2.1 kept as an explicit hypothesis. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Capacity.Paper62

/-- Summable majorants at a normalized radius of the fourth root of the lag,
shared by the angular bounds for the ordinary and cutoff walks. -/
theorem fourth_root_sparse_bounds {d j : ℕ} (hd : 32 ≤ d) (hj : 65536 ≤ j)
    {H : ℝ} (hH : H ≤ (1.01 : ℝ)^d) :
    let s := (j : ℝ)^(1/4 : ℝ)
    2 ≤ s ∧ (j : ℝ)^(-(d : ℝ)/8) ≤ (1/2 : ℝ)^d * ((j : ℝ)^2)⁻¹ ∧
      16*H*(2.1 : ℝ)^(d-1)/s^(d-5) ≤ 16*0.55^d * ((j : ℝ)^2)⁻¹ := by
  let z := (j : ℝ)^(1/16 : ℝ)
  let s := (j : ℝ)^(1/4 : ℝ)
  have hj₀ : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz : 2 ≤ z := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2^16) (show (2 : ℝ)^16 ≤ j by
      norm_num
      exact_mod_cast hj) (by norm_num : (0 : ℝ) ≤ 1/16)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hz₁ : 1 ≤ z := by linarith
  have hz₀ : 0 < z := by linarith
  have hpow (k : ℕ) : z^k = (j : ℝ)^((1/16 : ℝ)*k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj₀.le]
  have h32 : z^32 = (j : ℝ)^2 := by norm_num [hpow]
  have h4 : z^4 = s := by norm_num [hpow, s]
  have hs₂ : 2 ≤ s := by
    rw [← h4]
    have h := pow_le_pow_left₀ (by norm_num) hz 4
    norm_num at h
    linarith
  have hsmall : (j : ℝ)^(-(d : ℝ)/8) ≤ (1/2 : ℝ)^d * ((j : ℝ)^2)⁻¹ := by
    have hprod : (2 : ℝ)^d * (j : ℝ)^2 ≤ z^(2*d) := by
      rw [← h32]
      calc
        _ ≤ z^d * z^32 := by gcongr
        _ = z^(d+32) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hz₁ (by omega)
    have he : (j : ℝ)^(-(d : ℝ)/8) = (z^(2*d))⁻¹ := by
      rw [hpow, ← Real.rpow_neg hj₀.le]
      push_cast
      congr 1
      ring
    rw [he, one_div, inv_pow, ← mul_inv_rev]
    rw [mul_comm ((j : ℝ)^2)]
    exact inv_anti₀ (by positivity) hprod
  have hang : 16*H*(2.1 : ℝ)^(d-1)/s^(d-5) ≤ 16*0.55^d * ((j : ℝ)^2)⁻¹ := by
    have hden : (4 : ℝ)^d * (j : ℝ)^2 ≤ s^(d-5) := by
      rw [← h32, ← h4, ← pow_mul]
      have htwo : (4 : ℝ) ≤ z^2 := by nlinarith [sq_nonneg (z-2)]
      calc
        _ ≤ (z^2)^d * z^32 := by gcongr
        _ = z^(2*d+32) := by rw [pow_add, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hz₁ (by omega)
    have hnum : 16*H*2.1^(d-1) ≤ 16*((1.01 : ℝ)*2.1)^d := by
      rw [mul_pow, ← mul_assoc]
      apply mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity) (by positivity)
    calc
      _ ≤ 16*(1.01*2.1)^d / (4^d * (j : ℝ)^2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 16*((1.01*2.1)/4)^d * ((j : ℝ)^2)⁻¹ := by rw [div_pow]; ring
      _ ≤ _ := by gcongr; norm_num
  exact ⟨hs₂,hsmall,hang⟩

private theorem late_sparse_hit_at {d j : ℕ} (hd : 32 ≤ d) (hj : 65536 ≤ j)
    (W : Path d) {N t : ℕ} (ht : t ≤ N) {H : ℝ} (hH : H ≤ (1.01 : ℝ)^d)
    (hs : sparsePositions (unitVolumeRadius d) H W N)
    (hc : ∀ i < t, dist (W i) (W (i+1)) ≤ 1.05 * unitVolumeRadius d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (x : Space d)
    (hret : transitionLaw (poissonGreedyLaw μ config) j x
      (closedBall x (unitVolumeRadius d * (j : ℝ)^(1/4 : ℝ))) ≤ ENNReal.ofReal ((j : ℝ)^(-(d : ℝ)/8))) :
    transitionLaw (poissonGreedyLaw μ config) j x (openSearchHistory W t) ≤
      ENNReal.ofReal (17 * (0.55 : ℝ)^d * ((j : ℝ)^2)⁻¹) := by
  let s := (j : ℝ)^(1/4 : ℝ)
  obtain ⟨hs₂,hsmall,hang⟩ := fourth_root_sparse_bounds hd hj hH
  let ν := transitionLaw (poissonGreedyLaw μ config) j x
  let F := openSearchHistory W t
  let r := s * unitVolumeRadius d
  have hfar := far_sparse_endpoint_le (by omega : 5 ≤ d) hp W ht (unitVolumeRadius_pos d) hs hc
    x (by omega : 1 ≤ j) hs₂
  have hnear : ν (closedBall x r) ≤ ENNReal.ofReal ((j : ℝ)^(-(d : ℝ)/8)) := by
    simpa only [r, s, mul_comm (unitVolumeRadius d)] using hret
  have hsub : F ⊆ closedBall x r ∪ (F \ ball x r) := by
    intro y hy
    by_cases h : y ∈ ball x r
    · exact Or.inl (ball_subset_closedBall h)
    · exact Or.inr ⟨hy, h⟩
  apply ((measure_mono (μ := ν) hsub).trans (measure_union_le _ _)).trans
  apply (add_le_add (hnear.trans (ENNReal.ofReal_le_ofReal hsmall))
    (hfar.trans (ENNReal.ofReal_le_ofReal hang))).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hhalf : (1/2 : ℝ)^d ≤ 0.55^d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  nlinarith only [mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ ((j : ℝ)^2)⁻¹)]

/-- The full fresh-hit estimate of §4.1 follows from the radial return clause
of Proposition 2.1. Only returns strictly after `d^100` through the actual
horizon are needed. The constants and dimension threshold precede all horizons. -/
theorem sparse_history_hit_of_return.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ h₁ : ℝ, h₁ ≤ h₀ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config → ∀ (W : Path d) {N t : ℕ}, t ≤ N →
      sparsePositions (unitVolumeRadius d) (Real.exp (h₁*d)) W N →
      (∀ i < t, dist (W i) (W (i+1)) ≤ 1.05 * unitVolumeRadius d) →
      ∀ start ∉ openSearchHistory W t, ∀ m : ℕ,
      (∀ j, d^100 < j → j ≤ m → transitionLaw (poissonGreedyLaw μ config) j start
        (closedBall start (unitVolumeRadius d * (j : ℝ)^(1/4 : ℝ))) ≤
          ENNReal.ofReal ((j : ℝ)^(-(d : ℝ)/8))) →
      μ {ω | ∃ j < m, greedyPath (config ω).1 start (j+1) ∈ openSearchHistory W t} ≤
        ENNReal.ofReal (Real.exp (-c*d)) := by
  classical
  obtain ⟨b, h, hb, hh, hshort⟩ := short_time_sparse_hit.{u}
  let K := ∑' j : ℕ, ((j : ℝ)^2)⁻¹
  have hK : 0 ≤ K := tsum_nonneg fun _ => by positivity
  let q := max (Real.exp (-b)) 0.55
  let p := (1+q)/2
  have hq₀ : 0 < q := (Real.exp_pos _).trans_le (le_max_left _ _)
  have hq : q < 1 := max_lt (Real.exp_lt_one_iff.mpr (by linarith)) (by norm_num)
  have hp₀ : 0 < p := by dsimp [p]; positivity
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hqp : q < p := by dsimp [p]; linarith
  refine ⟨-Real.log p, min h (Real.log 1.01), neg_pos.mpr (Real.log_neg hp₀ hp₁),
    lt_min hh (Real.log_pos (by norm_num)), ?_⟩
  filter_upwards [hshort, eventually_ge_atTop 32,
    (isLittleO_pow_pow_of_lt_left hq₀.le hqp).bound
      (inv_pos.mpr (by positivity : 0 < 1+17*K))] with d hshort hd hdom
  intro h₁ hh₁ Ω _ μ config hprocess W N t ht hs hc x hout m hret
  let F := openSearchHistory W t
  let E (j : ℕ) := {ω | greedyPath (config ω).1 x j ∈ F}
  let J := Finset.Ioc (d^100) m
  have hm₀ : 65536 ≤ d^100 :=
    (by norm_num : 65536 ≤ 32^100).trans (Nat.pow_le_pow_left hd 100)
  have hH : Real.exp (h₁*d) ≤ (1.01 : ℝ)^d := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 1.01)] using
      Real.exp_le_exp.mpr (hh₁.trans (min_le_right _ _))
  have hF : MeasurableSet F := (measurableSet_openSearchHistory t).preimage
    (measurable_const.prodMk measurable_id)
  have hlate (j : ℕ) (hj : j ∈ J) : μ (E j) ≤ ENNReal.ofReal (17*0.55^d*((j : ℝ)^2)⁻¹) := by
    obtain ⟨h₁j, hjm⟩ := Finset.mem_Ioc.mp hj
    have hbound := late_sparse_hit_at hd (hm₀.trans h₁j.le) W ht hH hs hc hprocess x
      (hret j h₁j hjm)
    rwa [transitionLaw_apply _ _ _ hF, poissonGreedyLaw, Measure.map_apply_of_aemeasurable
      (hprocess.greedyPath_aemeasurable x) (hF.preimage (measurable_pi_apply j))] at hbound
  have hsum := (measure_biUnion_finset_le (μ := μ) J E).trans (Finset.sum_le_sum hlate)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum] at hsum
  have hsum' : μ (⋃ j ∈ J, E j) ≤ ENNReal.ofReal (17*q^d*K) := by
    apply hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    have hQ : (0.55 : ℝ)^d ≤ q^d := pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
    apply mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num)) _ (by positivity) (by positivity)
    exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum J
      (fun _ _ => by positivity)
  have hsub : {ω | ∃ j < m, greedyPath (config ω).1 x (j+1) ∈ F} ⊆
      {ω | ∃ j < d^100, greedyPath (config ω).1 x (j+1) ∈ F} ∪ ⋃ j ∈ J, E j := by
    rintro ω ⟨j, hj, hhit⟩
    by_cases he : j < d^100
    · exact Or.inl ⟨j, he, hhit⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨j+1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hhit⟩)
  have hearly := hshort h₁ (hh₁.trans (min_le_left _ _)) hprocess W ht hs hc x hout (d^100) le_rfl
  apply ((measure_mono (μ := μ) hsub).trans (measure_union_le _ _)).trans
  apply (add_le_add hearly hsum').trans
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), neg_neg, mul_comm (Real.log p),
    Real.exp_nat_mul, Real.exp_log hp₀, mul_comm (-b), Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal
  have h := pow_le_pow_left₀ (Real.exp_pos (-b)).le (le_max_left _ (0.55 : ℝ)) d
  have hdom' : q^d ≤ (1+17*K)⁻¹ * p^d := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hq₀.le _),
      Real.norm_of_nonneg (pow_nonneg hp₀.le _)] using hdom
  calc
    _ ≤ (1+17*K)*q^d := by change (Real.exp (-b))^d ≤ q^d at h; linarith only [h]
    _ ≤ (1+17*K)*((1+17*K)⁻¹*p^d) := mul_le_mul_of_nonneg_left hdom' (by positivity)
    _ = _ := by field_simp

/-- The one-unit trial under the actual exterior continuation law, with its
exact change-of-measure factor. The only probabilistic input left in the
bound is the radial return estimate at the indicated late lags. -/
theorem sparse_overlap_trial_of_return.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ h₁ : ℝ, h₁ ≤ h₀ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config → ∀ (W : Path d) {N t : ℕ}, t ≤ N →
      sparsePositions (unitVolumeRadius d) (Real.exp (h₁*d)) W N →
      (∀ i < t, dist (W i) (W (i+1)) ≤ 1.05 * unitVolumeRadius d) →
      ∀ x ∉ openSearchHistory W t, ∀ m : ℕ,
      (∀ j, d^100 < j → j ≤ m → transitionLaw (poissonGreedyLaw μ config) j x
        (closedBall x (unitVolumeRadius d * (j : ℝ)^(1/4 : ℝ))) ≤
          ENNReal.ofReal ((j : ℝ)^(-(d : ℝ)/8))) →
      (1 - ENNReal.ofReal (Real.exp (-1))) *
        (μ.map (fun ω => greedyPrefix x m (restrictConfiguration (openSearchHistory W t)ᶜ (config ω))))
          {w | 1 ≤ volume.real (openSearchHistory W t ∩ openSearchHistory w m)} ≤
        ENNReal.ofReal (Real.exp (-c*d)) := by
  obtain ⟨c, h₀, hc₀, hh₀, hhit⟩ := sparse_history_hit_of_return.{u}
  refine ⟨c, h₀, hc₀, hh₀, ?_⟩
  filter_upwards [hhit, eventually_ge_atTop 1] with d hhit hd
  intro h₁ hh₁ Ω _ μ config hp W N t ht hs hc x hout m hret
  let F := openSearchHistory W t
  have hF : MeasurableSet F := (measurableSet_openSearchHistory t).preimage
    (measurable_const.prodMk measurable_id)
  have hbounded (n : ℕ) : Bornology.IsBounded (openSearchHistory W n) := by
    induction n with
    | zero => exact Bornology.isBounded_empty
    | succ n ih => exact ih.union isBounded_ball
  have h := overlap_tail_le_fresh_hit hp hd x m ⟨F, hF, hbounded t⟩ 1
  apply h.trans
  have hE := (measurableSet_eligibleLandings hF m).compl
  rw [Measure.map_apply (measurable_freezePath m) hE, poissonGreedyLaw,
    Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable x) (hE.preimage (measurable_freezePath m))]
  apply (measure_mono ?_).trans (hhit h₁ hh₁ hp W ht hs hc x hout m hret)
  intro ω hω
  change ¬(∀ i < m, greedyPath (config ω).1 x (min (i+1) m) ∉ F) at hω
  push Not at hω
  obtain ⟨i, hi, hin⟩ := hω
  exact ⟨i, hi, by simpa only [min_eq_left (Nat.succ_le_of_lt hi)] using hin⟩

end Capacity.Paper62
