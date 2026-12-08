import Paper62.SparseHistoryCoupling

/-! The delayed-return trial for the occupation estimate of Lemma 2.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- At a visit while the list is sparse, the chance of a further visit to
the same ball after the prescribed delay is at most one quarter. The ball
can have any real normalized radius at least one. Starting at a positive
visit leaves at most `n-1` future steps in the induction. -/
theorem sparse_cutoff_delayed_return.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ h₁ : ℝ, h₁ ≤ h₀ → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ n : ℕ, let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ {s : Space d × Set (Space d)}, SparseCutoffState a (Real.exp (h₁*d)) s →
      ∀ (y : Space d) (u : ℝ), 1 ≤ u → s.1 ∈ ball y (u*a) → ∀ m ≤ n-1,
      π {w | ∃ j ∈ Finset.Icc ⌈(d : ℝ)^100+(2*u+1)^4⌉₊ m, (Y s w j).1 ∈ ball y (u*a)} ≤
        (1/4 : ℝ≥0∞) := by
  obtain ⟨h₀,hpos,hcouple⟩ := sparse_history_cutoff_coupling.{u}
  let K := ∑' j : ℕ, ((j : ℝ)^2)⁻¹
  have hK : 0 ≤ K := tsum_nonneg fun _ => by positivity
  have hlim : Tendsto (fun d : ℕ => ((d : ℝ)^100)⁻¹*K) atTop (𝓝 0) := by
    have h : Tendsto (fun d : ℕ => ((d : ℝ)^100)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 100 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using h.mul_const K
  refine ⟨h₀,hpos,?_⟩
  filter_upwards [hcouple, hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/8)] with d hcoup hsmall
  intro hd h₁ hh Ω _ μ _ config hp hc n a Y π hret s hs y u hu hstart m hm
  let J := Finset.Icc ⌈(d : ℝ)^100 + (2*u+1)^4⌉₊ m
  let G := {w | ∀ i < m, (Y s w (i+1)).1 - (Y s w i).1 =
    (Y (s.1,∅) w (i+1)).1 - (Y (s.1,∅) w i).1}
  let R (j : ℕ) := {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)}
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => μ.prod (uniformDirection d))))
  have hY (st : Space d × Set (Space d)) (hF : MeasurableSet st.2) (i : ℕ) :
      Measurable (fun w => (Y st w i).1) := (cutoffRun_measurable a st.1 hF
        (fun k => hc.comp (measurable_fst.comp (measurable_pi_apply k)))
        (fun k => measurable_snd.comp (measurable_pi_apply k)) i).1
  have hG : MeasurableSet G := by
    simp only [G, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun ((hY s hs.measurableHistory _).sub (hY s hs.measurableHistory _))
      ((hY (s.1,∅) MeasurableSet.empty _).sub (hY (s.1,∅) MeasurableSet.empty _))
  have hr (z : ℕ) : ENNReal.ofReal ((z : ℝ)/8) = (z : ℝ≥0∞)/8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have h78 : ENNReal.ofReal (7/8 : ℝ) = (7/8 : ℝ≥0∞) := by simpa using hr 7
  have hbad : π Gᶜ ≤ ENNReal.ofReal (1/8 : ℝ) := by
    rw [prob_compl_eq_one_sub hG]
    apply (tsub_le_tsub_left (hcoup hd h₁ hh hp hc n hret hs m hm) 1).trans
    rw [← h78, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hlag {j : ℕ} (hj : j ∈ J) : (d : ℝ)^100 + (2*u+1)^4 ≤ j :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1)
  have hsub : {w | ∃ j ∈ J, (Y s w j).1 ∈ ball y (u*a)} ⊆ Gᶜ ∪ ⋃ j ∈ J, R j := by
    rintro w ⟨j,hj,hhit⟩
    by_cases hw : w ∈ G
    · have he (i : ℕ) (hi : i ≤ m) : (Y s w i).1 = (Y (s.1,∅) w i).1 := by
        induction i with
        | zero => rfl
        | succ i ih =>
          have h := hw i (by omega)
          rw [ih (by omega)] at h
          exact sub_left_inj.mp h
      have hjm := (Finset.mem_Icc.mp hj).2
      rw [he j hjm] at hhit
      have hshift : (Y (s.1,∅) w j).1 = s.1 + (Y (0,∅) w j).1 :=
        congrArg Prod.fst (fresh_cutoff_translate a s.1 (fun k => config (w k).1) (fun k => (w k).2) j)
      have hdist : ‖(Y (0,∅) w j).1‖ ≤ 2*u*a := by
        have h := dist_triangle (Y (s.1,∅) w j).1 y s.1
        rw [dist_comm y s.1] at h
        have heq : dist (Y (s.1,∅) w j).1 s.1 = ‖(Y (0,∅) w j).1‖ := by simp [hshift,dist_eq_norm]
        rw [heq] at h
        linarith only [h,mem_ball.mp hstart,mem_ball.mp hhit]
      have h4 : (2*u)^4 ≤ (j : ℝ) := by
        have h := pow_le_pow_left₀ (by linarith : 0 ≤ 2*u) (by linarith : 2*u ≤ 2*u+1) 4
        linarith only [h,hlag hj,pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 100]
      have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ (2*u)^4) h4 (by norm_num : (0 : ℝ) ≤ 1/4)
      rw [show (1/4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast (by linarith) (by decide)] at hroot
      apply Or.inr (mem_iUnion₂.mpr ⟨j,hj,?_⟩)
      change ‖(Y (0,∅) w j).1‖ ≤ _
      rw [mul_comm a]
      exact hdist.trans (mul_le_mul_of_nonneg_right (by norm_num [one_div] at hroot ⊢; exact hroot)
        (unitVolumeRadius_pos d).le)
    · exact Or.inl hw
  have hterm (j : ℕ) (hj : j ∈ J) : π (R j) ≤ ENNReal.ofReal (((d : ℝ)^100)⁻¹ * ((j : ℝ)^2)⁻¹) := by
    have hdj : (d : ℝ)^100 ≤ j := by
      linarith only [hlag hj, show 0 ≤ (2*u+1)^4 by positivity]
    have hdj' : d^100 ≤ j := by exact_mod_cast hdj
    have hj₀ : 0 < j := lt_of_lt_of_le (pow_pos hd _) hdj'
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj₀
    have h8 : (d : ℝ)^100 ≤ (j : ℝ)^8 := hdj.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hj₁ (by norm_num : 1 ≤ 8))
    apply (hret j hdj' (by have := (Finset.mem_Icc.mp hj).2; omega)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_inv_rev, show (j : ℝ)^10 = (j : ℝ)^2*j^8 by ring]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h8 (by positivity))
  have hsum := (measure_biUnion_finset_le (μ := π) J R).trans (Finset.sum_le_sum hterm)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum] at hsum
  have hlate : π (⋃ j ∈ J, R j) ≤ ENNReal.ofReal (1/8 : ℝ) :=
    hsum.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum J (fun _ _ => by positivity))
      (by positivity)).trans hsmall.le))
  apply ((measure_mono (μ := π) hsub).trans (measure_union_le _ _)).trans
  apply (add_le_add hbad hlate).trans
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1/8+1/8 : ℝ) = 1/4 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end Capacity.Paper62
