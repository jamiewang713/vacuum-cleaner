import Capacity.CandidateRouteTransfer
import Capacity.BufferedExitCount
import Capacity.TerminalPrefixLaw
import Capacity.Grid

/-! Charge a selected buffered exit to the original cell escape weights.
The candidate event uses the actual common route. Coupling and terminal
failures are outside the cell union and are paid once per deterministic split.
No conditional discrepancy estimate or additional model premise is used. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity

theorem Parameters.exists_mem_cell {d : ℕ} (p : Parameters d)
    (hδ : 0 < p.delta) (z : Space d) : ∃ k : GridIndex d, z ∈ p.cell k := by
  refine ⟨fun i => ⌊z i / p.delta + 1 / 2⌋, ?_⟩
  intro i
  have hlo := Int.floor_le (z i / p.delta + 1 / 2)
  have hhi := Int.lt_floor_add_one (z i / p.delta + 1 / 2)
  have hl := mul_le_mul_of_nonneg_left hlo hδ.le
  have hh := mul_lt_mul_of_pos_left hhi hδ
  have hz : p.delta * (z i / p.delta) = z i := by field_simp
  change |z i - p.delta * (⌊z i / p.delta + 1 / 2⌋ : ℤ)| ≤ p.delta / 2
  apply abs_le.mpr
  constructor <;> nlinarith

theorem PrefixConcatenationLaw.poisson_escape_cell_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) {start : Space d} {t : ℕ}
    {γ : Measure (Path d × Path d)}
    (hγ : PrefixConcatenationLaw (poissonGreedyLaw μ config) start t γ)
    (A : Set (Space d)) (k : GridIndex d) :
    γ {uv | uv.1 t ∈ p.cell k ∧ (fun n => uv.1 t + uv.2 n) ∈
      p.escapeEvent (p.obstacle A)} ≤
        p.escapeWeight (poissonGreedyLaw μ config) A k *
          poissonGreedyLaw μ config start {v | v t ∈ p.cell k} := by
  let law := poissonGreedyLaw μ config
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  let S : Set (Path d) := {v | v t ∈ p.cell k}
  let E : Set (Path d × Path d) :=
    {uv | (fun n => uv.1 t + uv.2 n) ∈ p.escapeEvent (p.obstacle A)}
  have hS : MeasurableSet S := (p.cell_measurable k).preimage (measurable_pi_apply t)
  have hEvent := p.measurableSet_escapeEvent (E := p.obstacle A) isClosed_cthickening.measurableSet
  have hE : MeasurableSet E := hEvent.preimage (by fun_prop)
  apply hγ.fresh_step_upper hS hE
    (fun v => by simp only [S, mem_ofPred_eq, freezePath, min_self])
    (fun u v => by simp only [E, mem_ofPred_eq, freezePath, min_self])
  intro u hu
  have hweight : law (u t) (p.escapeEvent (p.obstacle A)) ≤ p.escapeWeight law A k :=
    le_iSup_of_le (u t) (le_iSup_of_le hu le_rfl)
  have hlaw : law (u t) = (law 0).map (fun v : Path d => fun n => u t + v n) :=
    congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw (u t)
  rw [hlaw, Measure.map_apply (by fun_prop) hEvent] at hweight
  exact hweight

namespace Parameters

/-- A time is counted once even if more than one buffered level exits there.
The later pathwise count proves that the selected levels have distinct times. -/
def bufferedRouteExit {d : ℕ} (p : Parameters d) (A : Set (Space d))
    (t : ℕ) : Set (Path d) :=
  {v | v t ∈ cthickening p.L A \ p.obstacle A ∧
    v t ∈ ball p.x (2 * p.r) ∧ v ∉ p.bufferedClearanceFailure A ∧
    v ∈ commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊ ∧
    ∃ j : Fin p.bufferedExitCount,
      lastExitWithin v (cthickening (p.bufferedExitLevel j) A) ⌊3 * p.R ^ 2⌋₊ = t}

theorem measurableSet_bufferedRouteExit {d : ℕ} (p : Parameters d)
    (A : Set (Space d)) (t : ℕ) : MeasurableSet (p.bufferedRouteExit A t) := by
  have hAnn : MeasurableSet (cthickening p.L A \ p.obstacle A) :=
    isClosed_cthickening.measurableSet.diff isClosed_cthickening.measurableSet
  unfold bufferedRouteExit
  simp only [Set.ofPred_and, Set.ofPred_exists]
  refine (hAnn.preimage (measurable_pi_apply t)).inter
    ((measurableSet_ball.preimage (measurable_pi_apply t)).inter ?_)
  refine (p.bufferedClearanceFailure_measurable A).compl.inter ?_
  refine (measurableSet_commonCleanerRoute _ _ _ _ _).inter ?_
  exact MeasurableSet.iUnion fun j => measurableSet_eq_fun
      (measurable_lastExitWithin isClosed_cthickening.measurableSet _) measurable_const

theorem poisson_buffered_route_exit_charge
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    {Cc cc C : ℝ}
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (hC : 0 ≤ C) (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    (start : Space d) (A : Set (Space d)) (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ p.localExitTime) :
    poissonGreedyLaw μ config start (p.bufferedRouteExit A t) ≤
      (∑ k ∈ (p.annular_cells_finite (p.delta_pos_of_admissible hp) A).toFinset,
        p.escapeWeight (poissonGreedyLaw μ config) A k *
          poissonGreedyLaw μ config start {v | v t ∈ p.cell k}) +
        ENNReal.ofReal (Cc * Real.exp (-cc * Real.log (t : ℝ) ^ 2)) +
        ENNReal.ofReal (C * p.r ^ (-(d : ℝ) / 8)) := by
  let law := poissonGreedyLaw μ config
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let J := ⌊3 * p.R ^ 2⌋₊
  have htJ : t ≤ J := by
    simpa only [Nat.add_zero] using p.local_split_covers_escape_avoidance hp ht (s := 0)
      (by simp only [Nat.cast_zero]; positivity)
  obtain ⟨γ, hγ, hbad⟩ := hConcat start t (J - t) ht1 (by dsimp [J]; omega)
  have hsum : t + (J - t) = J := Nat.add_sub_of_le htJ
  rw [hsum] at hbad
  let bad := prefixDiscrepancy (d := d) t J (fun k => ((t : ℝ) + k) ^ (3 * p.xi))
  let terminal : Set (Path d × Path d) :=
    {uv | (fun n => uv.1 t + uv.2 n) ∈ p.terminalClearanceFailure (p.obstacle A) t}
  let E : GridIndex d → Set (Path d × Path d) := fun k =>
    {uv | uv.1 t ∈ p.cell k ∧ (fun n => uv.1 t + uv.2 n) ∈ p.escapeEvent (p.obstacle A)}
  let cells := (p.annular_cells_finite (p.delta_pos_of_admissible hp) A).toFinset
  have ha0 : 0 ≤ p.a := by rw [ha]; exact (p.chosen_buffer_bounds hp).1.le
  have haD : p.a ≤ p.L / (d : ℝ) := by
    rw [ha]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    apply div_le_div_of_nonneg_left (by linarith [(p.admissible_scale_bounds hp).2.1]) hd0
    nlinarith
  have haL : p.a ≤ p.L := by
    apply haD.trans
    exact div_le_self (by linarith [(p.admissible_scale_bounds hp).2.1]) (by exact_mod_cast (show 1 ≤ d by omega))
  have hsub : {uv : Path d × Path d | uv.1 ∈ p.bufferedRouteExit A t} ⊆
      ((⋃ k ∈ cells, E k) ∪ bad) ∪ terminal := by
    intro uv hv
    by_cases hb : uv ∈ bad
    · exact Or.inl (Or.inr hb)
    by_cases hterm : uv ∈ terminal
    · exact Or.inr hterm
    obtain ⟨hann, hlocal, hbuffer, hroute, j, hexit⟩ := hv
    have htrunc := p.buffered_common_route_truncated_escape hp hd ha hscale uv.1
      (fun n => uv.1 t + uv.2 n) A (p.bufferedExitLevel_bounds hp hd ha j.isLt).1
      hexit.le ht hbuffer hroute (fun n hn hnJ => by
        have hh := le_of_not_gt (fun h => hb ⟨t + n, hnJ, h⟩)
        rwa [prefixJoin_eq_suffix t uv hn] at hh)
    have hfull : (fun n => uv.1 t + uv.2 n) ∈ p.escapeEvent (p.obstacle A) := by
      rw [p.escapeEvent_eq_truncated_diff_terminal (p.obstacle A) t]
      exact ⟨htrunc, hterm⟩
    obtain ⟨k, hk⟩ := p.exists_mem_cell (p.delta_pos_of_admissible hp) (uv.1 t)
    have hkc : k ∈ cells := by
      simpa only [cells, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
        p.annularUsable_of_mem_annulus haD hk hlocal hann
    exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkc, hk, hfull⟩⟩))
  have hterm := hγ.poisson_terminal_suffix_prefix_bound hProcess p hp hd ha0 haL hC hH1 hA hn
    (S := Set.univ) MeasurableSet.univ (fun _ => Iff.rfl)
  simp only [Set.mem_univ, true_and, measure_univ, mul_one] at hterm
  conv_lhs => rw [← hγ.actual_law, Measure.map_apply measurable_fst (p.measurableSet_bufferedRouteExit A t)]
  calc
    _ ≤ γ (((⋃ k ∈ cells, E k) ∪ bad) ∪ terminal) := measure_mono hsub
    _ ≤ (γ (⋃ k ∈ cells, E k) + γ bad) + γ terminal :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ((∑ k ∈ cells, γ (E k)) + γ bad) + γ terminal :=
      add_le_add (add_le_add (measure_biUnion_finset_le cells E) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (Finset.sum_le_sum fun k _ =>
      hγ.poisson_escape_cell_bound hProcess p A k) hbad) hterm

end Parameters
end Capacity
