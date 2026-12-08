import Paper62.BrownianBallClock

/-! Passage from bounded stops to the first hit of the upper boundary
by a nonnegative continuous process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace Capacity.Paper62

private theorem interior_cap_min {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (pos : ∀ t w, 0≤S t w)
    (T : ℝ≥0) (w : Ω) : (brownianIntervalExit S 1 2 T w : ℝ≥0∞)=min (hittingAfter S (Ici 1) 0 w : ℝ≥0∞) (T:ℝ≥0∞) := by
  apply eq_of_forall_gt_iff
  intro z
  induction z using ENNReal.recTopCoe with
  | top => exact iff_of_true ENNReal.coe_lt_top ((min_le_right ..).trans_lt ENNReal.coe_lt_top)
  | coe z =>
    by_cases hz : z≤T
    · have no : ¬(T:ℝ≥0∞)<(z:ℝ≥0∞) := not_lt.mpr (ENNReal.coe_le_coe.mpr hz)
      refine ENNReal.coe_lt_coe.trans (Iff.trans ?_ (min_lt_iff.trans (or_iff_left no)).symm)
      unfold brownianIntervalExit
      refine (hittingBtwn_lt_iff z hz).trans (Iff.trans ?_ (hittingAfter_lt_iff (u:=S) (s:=Ici 1) (n:=0) (i:=z) (ω:=w)).symm)
      apply exists_congr; intro j; apply and_congr_right; intro _
      change (¬(0<1+S j w ∧ 1+S j w<2)) ↔ 1≤S j w
      constructor
      · intro h; by_contra! small; exact h ⟨by linarith only [pos j w],by linarith only [small]⟩
      · rintro h ⟨_,lt⟩; linarith
    · have hT := lt_of_not_ge hz
      exact iff_of_true (WithTop.coe_lt_coe.mpr ((brownianIntervalExit_le 1 2 T w).trans_lt hT))
        ((min_le_right ..).trans_lt (WithTop.coe_lt_coe.mpr hT))

theorem interior_exit_mean_of_capped_identities {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ) (pos : ∀ t w, 0≤S t w)
    (meas : ∀ t, Measurable (S t)) (cont : ∀ w, Continuous (fun t => S t w))
    {b : ℝ} (b0 : 0≤b) (inside : b<1) (start : ∀ᵐ w ∂P, S 0 w=b)
    (means : ∀ n : ℕ, let τ := brownianIntervalExit S 1 2 n
      Integrable (fun w => (τ w:ℝ)) P ∧ Integrable (fun w => S (τ w) w) P ∧
      (∫ w, S (τ w) w ∂P)=(∫ w, (τ w:ℝ) ∂P)+b) :
    let σ : Ω → ℝ≥0∞ := hittingAfter S (Ici 1) 0
    AEMeasurable σ P ∧ Integrable (fun w => (σ w).toReal) P ∧
      (∫ w, (σ w).toReal ∂P)=1-b ∧ ∀ᵐ w ∂P, σ w<∞ := by
  intro σ
  let τ (n : ℕ) := brownianIntervalExit S 1 2 n
  have cap (n : ℕ) (w : Ω) : (τ n w:ℝ≥0∞)=min (σ w) (n:ℝ≥0) := interior_cap_min S pos _ w
  have sup (w : Ω) : σ w=⨆ n : ℕ, (τ n w:ℝ≥0∞) := by
    simp_rw [cap]; simp only [ENNReal.coe_natCast]; rw [← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  have mτ (n : ℕ) : Measurable (fun w => (τ n w:ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (brownianIntervalExit_measurable meas cont _ _ _)
  have mσ : Measurable σ := by rw [funext sup]; exact Measurable.iSup mτ
  have mono : Monotone (fun n w => (τ n w:ℝ≥0∞)) := by
    intro n m nm w
    change (τ n w:ℝ≥0∞)≤(τ m w:ℝ≥0∞)
    rw [cap,cap]; exact min_le_min_left _ (by exact_mod_cast nm)
  have bound : ∀ᵐ w ∂P, ∀ n : ℕ, S (τ n w) w≤1 ∧ (τ n w<n → S (τ n w) w=1) := by
    filter_upwards [start] with w sw n
    have beginAt : 1+S 0 w∈Ioo 0 2 := by rw [sw]; exact ⟨by linarith,by linarith⟩
    have le := (brownianIntervalExit_terminal_mem_Icc cont 1 2 n w beginAt).2
    refine ⟨by change 1+S (τ n w) w≤2 at le; linarith only [le],?_⟩
    intro hit
    rcases brownianIntervalExit_terminal_boundary cont 1 2 n w beginAt hit with low|high
    · change 1+S (τ n w) w=0 at low; linarith only [low,pos (τ n w) w]
    · change 1+S (τ n w) w=2 at high; linarith only [high]
  have finite : (∫⁻ w, σ w ∂P)<∞ := by
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=1))
    simp_rw [sup]; rw [lintegral_iSup mτ mono]
    apply iSup_le; intro n
    rw [lintegral_coe_eq_integral (τ n) (means n).1]
    apply ENNReal.ofReal_le_ofReal
    have hi := integral_mono_ae (means n).2.1 (integrable_const (1:ℝ)) (bound.mono fun w h => (h n).1)
    have eq := (means n).2.2
    change (∫ w, S (τ n w) w ∂P)=(∫ w, (τ n w:ℝ) ∂P)+b at eq
    simp only [integral_const,probReal_univ,one_smul] at hi
    linarith only [hi,eq,b0]
  have aeFin := ae_lt_top mσ finite.ne
  have int := integrable_toReal_of_lintegral_ne_top mσ.aemeasurable finite.ne
  have settle (w : Ω) (hw : σ w<∞) : ∀ᶠ n : ℕ in atTop, τ n w=(σ w).toNNReal ∧ τ n w<(n:ℝ≥0) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (σ w).toNNReal
    filter_upwards [eventually_ge_atTop n] with m hm
    have hlt := hn.trans_le (Nat.cast_le.mpr hm)
    have enn := ENNReal.coe_lt_coe.mpr hlt
    rw [ENNReal.coe_toNNReal hw.ne] at enn
    have eq := cap m w
    rw [min_eq_left enn.le,← ENNReal.coe_toNNReal hw.ne] at eq
    exact ⟨ENNReal.coe_inj.mp eq,(ENNReal.coe_inj.mp eq).trans_lt hlt⟩
  have space := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    (fun n => (means n).2.1.aestronglyMeasurable) (integrable_const _)
    (fun n => bound.mono fun w h => by rw [Real.norm_of_nonneg (pos _ _)]; exact (h n).1)
    (f:=fun _ => (1:ℝ)) (by
      filter_upwards [aeFin,bound] with w hw good
      apply tendsto_const_nhds.congr'
      filter_upwards [settle w hw] with n hn
      exact ((good n).2 hn.2).symm)
  have clock := tendsto_integral_of_dominated_convergence (fun w => (σ w).toReal)
    (fun n => (means n).1.aestronglyMeasurable) int (fun n => by
      filter_upwards [aeFin] with w hw
      rw [Real.norm_of_nonneg (τ n w).coe_nonneg]
      exact ENNReal.toReal_mono hw.ne ((cap n w).le.trans (min_le_left ..)))
    (f:=fun w => (σ w).toReal) (by
      filter_upwards [aeFin] with w hw
      apply tendsto_const_nhds.congr'
      filter_upwards [settle w hw] with n hn
      change _=(τ n w:ℝ); rw [hn.1,ENNReal.coe_toNNReal_eq_toReal])
  have eq := tendsto_nhds_unique (clock.add_const b) (space.congr' (.of_forall fun n => (means n).2.2))
  simp only [integral_const,probReal_univ,one_smul] at eq
  exact ⟨mσ.aemeasurable,int,by linarith only [eq],aeFin⟩

end Capacity.Paper62
