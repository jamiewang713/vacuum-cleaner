import Paper62.DyadicBrownianGrid

/-! Continuous extension of the Brownian grid by limits of left endpoints.
The sample-space map is defined everywhere and is measurable at each time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace Capacity.Paper62

def RegularDyadicGrid (x : ℕ → ℝ) : Prop :=
  (∀ n k, dyadicReading x (n+1) (2*k) = dyadicReading x n k) ∧
    ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k < K*2^n,
      |dyadicReading x n (k+1)-dyadicReading x n k| ≤ (9/10 : ℝ)^n

def dyadicIndex (n : ℕ) (t : ℝ≥0) := ⌊(t : ℝ)*(2:ℝ)^n⌋₊

private def sample (x : ℕ → ℝ) (t : ℝ≥0) (n : ℕ) := dyadicReading x n (dyadicIndex n t)

private theorem index_refine (n : ℕ) (t : ℝ≥0) :
    dyadicIndex (n+1) t = 2*dyadicIndex n t ∨ dyadicIndex (n+1) t = 2*dyadicIndex n t+1 := by
  have h := Nat.floor_le (show 0 ≤ (t:ℝ)*2^n by positivity)
  have h' := Nat.lt_floor_add_one ((t:ℝ)*2^n)
  have hlo : 2*dyadicIndex n t ≤ dyadicIndex (n+1) t := by
    apply Nat.le_floor
    push_cast
    dsimp [dyadicIndex] at *
    rw [pow_succ]
    linarith
  have hhi : dyadicIndex (n+1) t < 2*dyadicIndex n t+2 := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    dsimp [dyadicIndex] at *
    rw [pow_succ]
    linarith
  omega

private theorem index_lt {t : ℝ≥0} {K : ℕ} (ht : t < K) (n : ℕ) :
    dyadicIndex n t < K*2^n := by
  apply (Nat.floor_lt (by positivity)).mpr
  push_cast
  exact mul_lt_mul_of_pos_right (by exact_mod_cast ht) (by positivity)

private theorem refined_dist {x : ℕ → ℝ} (hx : RegularDyadicGrid x) {K N : ℕ}
    (hN : ∀ n ≥ N, ∀ k < K*2^n,
      |dyadicReading x n (k+1)-dyadicReading x n k| ≤ (9/10 : ℝ)^n)
    {t : ℝ≥0} (ht : t < K) {n : ℕ} (hn : N ≤ n+1) :
    dist (sample x t n) (sample x t (n+1)) ≤ (9/10 : ℝ)^n := by
  rcases index_refine n t with he | he
  · simp [sample,he,hx.1]
    positivity
  · have hk := index_lt ht (n+1)
    rw [he] at hk
    rw [sample,sample,he,← hx.1 n (dyadicIndex n t),dist_comm,Real.dist_eq]
    exact (hN _ hn _ (by omega)).trans (by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 9/10) n])

private theorem shifted_dist {x : ℕ → ℝ} (hx : RegularDyadicGrid x) {K N : ℕ}
    (hN : ∀ n ≥ N, ∀ k < K*2^n,
      |dyadicReading x n (k+1)-dyadicReading x n k| ≤ (9/10 : ℝ)^n)
    {t : ℝ≥0} (ht : t < K) {n : ℕ} (hn : N ≤ n) (i : ℕ) :
    dist (sample x t (i+n)) (sample x t ((i+1)+n)) ≤ (9/10 : ℝ)^n*(9/10 : ℝ)^i := by
  rw [show i+1+n = (i+n)+1 by omega,← pow_add,Nat.add_comm n i]
  exact refined_dist hx hN ht (by omega)

private theorem sample_tendsto {x : ℕ → ℝ} (hx : RegularDyadicGrid x) (t : ℝ≥0) :
    Tendsto (sample x t) atTop (𝓝 (limUnder atTop (sample x t))) := by
  obtain ⟨K,hK⟩ := exists_nat_gt t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.2 K)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (9/10 : ℝ) < 1) (shifted_dist hx hN hK (le_refl N)))
  have h := (tendsto_add_atTop_iff_nat N).mp ha
  exact h.limUnder_eq.symm ▸ h

private theorem sample_error {x : ℕ → ℝ} (hx : RegularDyadicGrid x) {K N : ℕ}
    (hN : ∀ n ≥ N, ∀ k < K*2^n,
      |dyadicReading x n (k+1)-dyadicReading x n k| ≤ (9/10 : ℝ)^n)
    {t : ℝ≥0} (ht : t < K) {n : ℕ} (hn : N ≤ n) :
    dist (sample x t n) (limUnder atTop (sample x t)) ≤ 10*(9/10 : ℝ)^n := by
  have h := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num : (9/10 : ℝ) < 1)
    (shifted_dist hx hN ht hn) ((tendsto_add_atTop_iff_nat n).mpr (sample_tendsto hx t))
  simpa only [zero_add,show ∀ y : ℝ, y/(1-9/10) = 10*y by intro y; ring] using h

private theorem sample_near {x : ℕ → ℝ} {K n : ℕ}
    (h : ∀ k < K*2^n, |dyadicReading x n (k+1)-dyadicReading x n k| ≤ (9/10 : ℝ)^n)
    {s t : ℝ≥0} (hs : s < K) (hst : s ≤ t) (hd : dist s t < (2^n : ℝ)⁻¹) :
    dist (sample x s n) (sample x t n) ≤ (9/10 : ℝ)^n := by
  have hs' : (s:ℝ) ≤ t := hst
  have hd' : ((t:ℝ)-(s:ℝ)) * 2^n < 1 := by
    change |(s:ℝ)-(t:ℝ)| < _ at hd
    rw [abs_of_nonpos (sub_nonpos.mpr hs'),neg_sub,inv_eq_one_div] at hd
    exact (lt_div_iff₀ (by positivity)).mp hd
  have hlo : dyadicIndex n s ≤ dyadicIndex n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hs' (by positivity))
  have hhi : dyadicIndex n t < dyadicIndex n s + 2 := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    have hb := Nat.lt_floor_add_one ((s:ℝ)*2^n)
    dsimp [dyadicIndex]
    linarith
  rcases (show dyadicIndex n t = dyadicIndex n s ∨ dyadicIndex n t = dyadicIndex n s+1 by omega) with he | he
  · simp [sample,he]
    positivity
  · rw [sample,sample,he,dist_comm,Real.dist_eq]
    exact h _ (index_lt hs n)

private theorem continuous_grid_limit {x : ℕ → ℝ} (hx : RegularDyadicGrid x) :
    Continuous (fun t => limUnder atTop (sample x t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (t+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.2 K)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (hpow.eventually_lt_const (by positivity : 0 < ε/21))).exists
  refine ⟨min 1 (2^n : ℝ)⁻¹,lt_min (by norm_num) (by positivity),?_⟩
  intro s hs
  have hst := lt_of_lt_of_le hs (min_le_right ..)
  have hsK : s < K := by
    have hd := lt_of_lt_of_le hs (min_le_left ..)
    change |(s:ℝ)-(t:ℝ)| < 1 at hd
    have hk : (t:ℝ)+1 < K := by exact_mod_cast hK
    exact_mod_cast (show (s:ℝ) < K by linarith [(abs_lt.mp hd).2])
  have htK : t < K := lt_trans (lt_add_one t) hK
  have hnear : dist (sample x s n) (sample x t n) ≤ (9/10 : ℝ)^n := by
    rcases le_total s t with h | h
    · exact sample_near (hN n hn) hsK h hst
    · rw [dist_comm] at hst ⊢
      exact sample_near (hN n hn) htK h hst
  have htri := dist_triangle4_right (limUnder atTop (sample x s)) (limUnder atTop (sample x t))
    (sample x s n) (sample x t n)
  have h₁ := sample_error hx hN hsK hn
  have h₂ := sample_error hx hN htK hn
  rw [dist_comm] at h₁ h₂
  change dist (limUnder atTop (sample x s)) (limUnder atTop (sample x t)) < ε
  linarith

theorem measurableSet_regularDyadicGrid : MeasurableSet {x | RegularDyadicGrid x} := by
  simp only [RegularDyadicGrid,eventually_atTop,ofPred_and,ofPred_forall,ofPred_exists]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  · refine MeasurableSet.iInter fun K => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (((measurable_pi_apply (Nat.pair n (k+1))).sub
      (measurable_pi_apply (Nat.pair n k))).abs) measurable_const

/-- Each good array is extended by the limit of its left-endpoint readings.
On the exceptional set we choose the zero trajectory. -/
def dyadicExtension (x : ℕ → ℝ) : C(ℝ≥0, ℝ) := by
  classical
  exact if h : RegularDyadicGrid x then ⟨_,continuous_grid_limit h⟩ else 0

theorem dyadicExtension_tendsto {x : ℕ → ℝ} (hx : RegularDyadicGrid x) (t : ℝ≥0) :
    Tendsto (fun n => dyadicReading x n (dyadicIndex n t)) atTop (𝓝 (dyadicExtension x t)) := by
  simp only [dyadicExtension,dif_pos hx,ContinuousMap.coe_mk]
  exact sample_tendsto hx t

theorem measurable_dyadicExtension_eval (t : ℝ≥0) : Measurable (fun x => dyadicExtension x t) := by
  classical
  let f (n : ℕ) (x : ℕ → ℝ) := if RegularDyadicGrid x then sample x t n else 0
  apply measurable_of_tendsto_metrizable (f := f)
  · intro n
    exact Measurable.ite measurableSet_regularDyadicGrid (measurable_pi_apply _) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro x
    by_cases h : RegularDyadicGrid x
    · simpa only [f,if_pos h,sample] using dyadicExtension_tendsto h t
    · simp [f,h,dyadicExtension]

theorem dyadicIndex_time (n k : ℕ) : dyadicIndex n (dyadicTime n k) = k := by
  simp [dyadicIndex,dyadicTime,one_div,inv_pow]

theorem dyadicExtension_at_grid {x : ℕ → ℝ} (hx : RegularDyadicGrid x) (n k : ℕ) :
    dyadicExtension x (dyadicTime n k) = dyadicReading x n k := by
  have he (j : ℕ) : dyadicTime (n+j) (2^j*k) = dyadicTime n k ∧
      dyadicReading x (n+j) (2^j*k) = dyadicReading x n k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,show 2^j*2*k = 2*(2^j*k) by ring,Nat.add_succ,
        dyadicTime_refine,hx.1]
      exact ih
  apply tendsto_nhds_unique (dyadicExtension_tendsto hx _)
  apply (tendsto_add_atTop_iff_nat n).mp
  convert! (tendsto_const_nhds (x := dyadicReading x n k) (f := atTop (α := ℕ))) using 1
  funext j
  rw [Nat.add_comm j n,← (he j).1,dyadicIndex_time]
  exact (he j).2

end Capacity.Paper62
