import Paper62.RelaxedMaximalJoin
import Paper62.RelaxedJoinScales
import Paper62.IntervalJoin

/-! The maximal join tail in Proposition 5.1, including empty split pieces. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private theorem join_event_on_stream (cfg : Ω → Configuration d) (start a T : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    {ω | ∃ j ≤ T, z < ‖intervalJoin cfg start a j ω‖} ⊆
      noiseTail start ⁻¹' ((Demon.streamPrefixPair cfg univ 0 a) ⁻¹' prefixDiscrepancy a (a+T) (fun _ => z)) := by
  rintro ω ⟨j,hj,bad⟩
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · have hzero : intervalEndpoint cfg (start+a) 0 ω = 0 := rfl
    simp only [intervalJoin,Nat.add_zero,sub_self,hzero,norm_zero] at bad
    exact False.elim (bad.not_ge hz)
  · refine ⟨a+j,by omega,?_⟩
    rw [prefixJoin_eq_suffix _ _ pos]
    have eq : ‖intervalJoin cfg start a j ω‖ = dist ((Demon.streamPrefixPair cfg univ 0 a (noiseTail start ω)).1 (a+j))
        ((Demon.streamPrefixPair cfg univ 0 a (noiseTail start ω)).1 a + (Demon.streamPrefixPair cfg univ 0 a (noiseTail start ω)).2 j) := by
      simp only [dist_eq_norm,intervalJoin,intervalEndpoint,intervalPath,Demon.streamPrefixPair,Demon.referenceSample,
        Nat.add_assoc,sub_add_eq_sub_sub]
      rfl
    exact eq ▸ bad

private theorem retry_count_log_tail (x : ℝ) :
    (1/4:ℝ≥0∞)^⌈x^2⌉₊ ≤ ENNReal.ofReal (Real.exp (-x^2/20)) := by
  let k := ⌈x^2⌉₊
  have power : (1/4:ℝ)^k ≤ (Real.exp (-1/20))^k :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1/20:ℝ)]) _
  have dec : (1/4:ℝ)^k ≤ Real.exp (-x^2/20) := by
    rw [← Real.exp_nat_mul] at power
    exact power.trans (Real.exp_le_exp.mpr (by have := Nat.le_ceil (x^2); change x^2 ≤ (k:ℝ) at this; linarith))
  have e := ENNReal.ofReal_le_ofReal dec
  simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/4),ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4),
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using e

/-- The supremum runs over every prefix of the second interval, on the
original relative proposals. H1 is used strictly below the total length, and
H2 only at the one earlier core index. -/
theorem induction_maximal_join_tail.{u} {α A B h : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : 0 < h) (gap : 6*h < Real.log 1.02) :
    ∀ᶠ d : ℕ in atTop, ∀ (start a T : ℕ), baseHorizon α d < a+T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let n := a+T
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*(d+1))
      let b := ⌊Real.sqrt n/30⌋₊
      let L := ⌈(b:ℝ)^ε⌉₊
      let s₀ := Real.exp (h*d)
      (∀ j ∈ Finset.Ioc (d^100) (min T (n-1)), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (Real.exp (2*A*d) ≤ b → 100*b^2 < n →
        ∀ (o : Space d) (π : ProtectedPolicy d (ball o (4*(b:ℝ))) (Configuration d))
        (ν : Measure (Configuration d)) [IsProbabilityMeasure ν],
        (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedCoreWindow o b s₀ δ L} ≤
          ENNReal.ofReal (Real.exp (-(Real.log b)^2))) →
      (Measure.infinitePi (fun _ : ℕ => μ)) {ω | ∃ j ≤ T, (n:ℝ)^(2*ε) < ‖intervalJoin cfg start a j ω‖} ≤
        9*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) := by
  have hsmall : h ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02)]
  filter_upwards [maximal_join_at_retry_scale.{u} hα hA hh gap,retry_threshold_le_join_scale hα hB hsmall] with d join scale
  intro start a T hn Ω _ μ _ cfg hp hc n ε δ b L s₀ h₁ h₂
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have zn : 0 ≤ (n:ℝ)^(2*ε) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  by_cases ha : a = 0
  · have empty : {ω | ∃ j ≤ T, (n:ℝ)^(2*ε) < ‖intervalJoin cfg start a j ω‖} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨j,_,bad⟩
      have hz : intervalEndpoint cfg start 0 ω = 0 := rfl
      simp only [intervalJoin,ha,Nat.zero_add,Nat.add_zero,hz,sub_zero,sub_self,norm_zero] at bad
      exact bad.not_ge zn
    rw [empty,measure_empty]; exact bot_le
  let K := ⌈(Real.log n)^2⌉₊
  let z := 2*(4*max s₀ (⌈(b:ℝ)^δ⌉₊:ℝ))*((K:ℝ)+1)*((L:ℝ)+1)
  have zpos : 0 ≤ z := by dsimp [z,s₀]; positivity
  let E := (Demon.streamPrefixPair cfg univ 0 a) ⁻¹' prefixDiscrepancy a n (fun _ => z)
  have mE := (measurableSet_prefixDiscrepancy a n (fun _ => z)).preimage
    (Demon.measurable_streamPrefixPair hc MeasurableSet.univ 0 a)
  have sub : {ω | ∃ j ≤ T, (n:ℝ)^(2*ε) < ‖intervalJoin cfg start a j ω‖} ⊆ noiseTail start ⁻¹' E := by
    apply Subset.trans _ (join_event_on_stream cfg start a T zpos)
    rintro ω ⟨j,hj,hbig⟩
    exact ⟨j,hj,(scale n hn).trans_lt hbig⟩
  apply (measure_mono sub).trans
  rw [← Measure.map_apply (measurable_noiseTail start) mE,noiseTail_law]
  have eps : ε ≤ 1 := by
    dsimp [ε]; apply (div_le_iff₀ (by positivity)).mpr; linarith [Nat.cast_nonneg (α:=ℝ) d]
  apply (join a T (by omega) hn hp hc ε δ eps h₁ h₂ K 0).trans
  change (1/4:ℝ≥0∞)^K + 8*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) ≤ _
  apply (add_le_add (retry_count_log_tail (Real.log n)) le_rfl).trans
  exact le_of_eq (by ring)

end Capacity.Paper62
