import Paper62.CutoffBlockFamily
import Paper62.CutoffEscape
import Paper62.IndependentBlockSum

/-! The independent-block and successive-join bounds on a deterministic partition. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology Function

namespace Capacity.Paper62

/-- The estimate leading to (2.5), before choosing the block count. The three
terms pay for the joins, a group with only short endpoints, and the small-ball
probability conditional on the lengths. All probabilities concern the cutoff walk. -/
theorem cutoff_partition_smallBall.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ 2*Real.exp (Real.exp (α*d)) → ∀ n ≤ N,
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ k m : ℕ, 1 ≤ m → ∀ t : ℕ → ℕ, Monotone t → t 0 = 0 → t k = n →
      (∀ i < k, m ≤ t (i+1)-t i) →
      ∀ G : Fin 4 → Finset (Fin k), Pairwise (Disjoint on G) →
      ∀ s : ℝ, 0 ≤ s → ∀ x : Space d,
      π {w | (Y (0,∅) w n).1 ∈ ball x s} ≤
        k*((1/2 : ℝ≥0∞)^k + 2*ENNReal.ofReal (Real.exp (-2*(Real.log (4*N))^8))) +
        (∑ j, (535/536 : ℝ≥0∞)^(G j).card) +
        ENNReal.ofReal ((4*(s+k*(2*(1.05*a)*k))/(a*Real.sqrt m/6))^d) := by
  obtain ⟨h₁',hp₁,he⟩ := cutoff_diffusive_escape.{u}
  obtain ⟨h₂',hp₂,hj⟩ := cutoff_join_tail.{u}
  refine ⟨min h₁' h₂', lt_min hp₁ hp₂, ?_⟩
  intro h₁ hpos hsmall α hα hαh
  filter_upwards [he h₁ hpos (hsmall.trans (min_le_left ..)) α hα hαh,
    hj h₁ hpos (hsmall.trans (min_le_right ..)) α hα hαh, eventually_ge_atTop 4] with d he hj hd₄
  intro hd Ω _ μ _ config hp hc N hN hmax n hn a Y π hret k m hm t ht h₀ hlast hlen G hG s hs x
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi fun _ : ℕ => μ.prod (uniformDirection d)))
  let X := fun (i : Fin k) w => (cutoffBlockState a config (t i) w (t (i.val+1))).1
  let ν := fun i => π.map (X i)
  have hX (i : Fin k) : Measurable (X i) := cutoffBlockState_measurable a hc _ _
  let (i : Fin k) : IsProbabilityMeasure (ν i) := Measure.isProbabilityMeasure_map (hX i).aemeasurable
  have hν (i : Fin k) : OrthogonallyInvariant (ν i) := cutoffBlock_endpoint_isotropic hd a hp hc _ _
  let u := a*Real.sqrt m/6
  let r := 2*(1.05*a)*k
  have ha : 0 < a := unitVolumeRadius_pos d
  have hu : 0 < u := by dsimp [u]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hq (i : Fin k) : ν i {z | ‖z‖ < u} ≤ 535/536 := by
    let l := t (i.val+1)-t i
    have hle : m ≤ l := hlen _ i.isLt
    have hsum : t i + l = t (i.val+1) := Nat.add_sub_of_le (ht (Nat.le_succ _))
    have hend : t (i.val+1) ≤ n := hlast ▸ ht i.isLt
    have hesc := he hd hp hc N hN hmax n hn hret (t i) l (hm.trans hle) (by omega)
    rw [hsum] at hesc
    have hsize : u ≤ a*Real.sqrt l/6 := by dsimp [u]; gcongr
    have hlarge : (1/536 : ℝ) ≤ π.real {w | u ≤ ‖X i w‖} :=
      hesc.trans (measureReal_mono (fun w hw => hsize.trans hw))
    have hmeas : MeasurableSet {w | u ≤ ‖X i w‖} := measurableSet_le measurable_const (hX i).norm
    change π.map (X i) _ ≤ _
    rw [Measure.map_apply (hX i) (measurableSet_lt measurable_norm measurable_const)]
    have hset : X i ⁻¹' {z | ‖z‖ < u} = {w | u ≤ ‖X i w‖}ᶜ := by ext; simp
    rw [hset, prob_compl_eq_one_sub hmeas]
    have he' := ENNReal.ofReal_le_ofReal hlarge
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top π _)] at he'
    apply (tsub_le_tsub_left he' 1).trans
    rw [tsub_le_iff_right, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_add (a := (535/536 : ℝ≥0∞)) (b := ENNReal.ofReal (1/536))
      (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by norm_num)]
    norm_num [ENNReal.toReal_div]
  have hdis : Pairwise (Disjoint on (fun i : Fin k => Finset.Ico (t i) (t (i.val+1)))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Finset.disjoint_left.mpr fun v hv hv' =>
        (Finset.mem_Ico.mp hv).2.not_ge ((ht h).trans (Finset.mem_Ico.mp hv').1)
    · exact Finset.disjoint_left.mpr fun v hv hv' =>
        (Finset.mem_Ico.mp hv').2.not_ge ((ht h).trans (Finset.mem_Ico.mp hv).1)
  have hind : iIndepFun X π := cutoffBlock_family_independent hd μ a hc _ _ hdis
  have hlaw := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mp hind
  let D := {w | k*r < ‖(cutoffBlockState a config 0 w (t k)).1 -
    ∑ i ∈ Finset.range k, (cutoffBlockState a config (t i) w (t (i+1))).1‖}
  have hD := cutoff_block_telescope_tail a config t ht h₀ k π r _ (fun i hi =>
    hj hd hp hc N hN hmax n hn hret 0 (t i) (t (i+1)-t i) (by
      rw [Nat.add_sub_of_le (ht (Nat.le_succ i)), ← hlast]; exact ht hi) k)
  let A := {z : Fin k → Space d | (∑ i, z i) ∈ ball x (s+k*r)}
  have hA : MeasurableSet A := measurableSet_ball.preimage (by fun_prop)
  have hsub : {w | (Y (0,∅) w n).1 ∈ ball x s} ⊆ D ∪ (fun w i => X i w) ⁻¹' A := by
    intro w hw
    by_cases hbad : w ∈ D
    · exact Or.inl hbad
    right
    have htip : (cutoffBlockState a config 0 w (t k)).1 = (Y (0,∅) w n).1 := by
      have hw₀ : noiseTail 0 w = w := by funext i; simp [noiseTail]
      simp [cutoffBlockState, hlast, Y, hw₀]
    have hdist : dist (Y (0,∅) w n).1 (∑ i, X i w) ≤ k*r := by
      change ¬ k*r < _ at hbad
      rw [dist_eq_norm, ← htip]
      dsimp only [X]
      rw [Fin.sum_univ_eq_sum_range (fun i => (cutoffBlockState a config (t i) w (t (i+1))).1)]
      exact le_of_not_gt hbad
    apply mem_ball.mpr
    calc
      _ ≤ dist (∑ i, X i w) (Y (0,∅) w n).1 + dist (Y (0,∅) w n).1 x := dist_triangle ..
      _ < s+k*r := by rw [dist_comm (∑ i, X i w)]; linarith [mem_ball.mp hw]
  have hsum := independent_isotropic_block_sum hd₄ ν hν hu (add_nonneg hs (mul_nonneg (Nat.cast_nonneg k) hr)) x
  have hshort := fewer_than_four_long_blocks ν u G hG _ hq
  apply ((measure_mono hsub).trans (measure_union_le ..)).trans
  rw [← Measure.map_apply (measurable_pi_lambda _ hX) hA, hlaw]
  exact (add_le_add hD (hsum.trans (add_le_add_left hshort _))).trans_eq (add_assoc ..).symm

end Capacity.Paper62
