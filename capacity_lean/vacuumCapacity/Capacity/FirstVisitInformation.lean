import Capacity.GoodCellStatements
import Capacity.FirstVisitShell

/-! First-visit activity, explicitly narrower than the old any-discovery rule.
The counting argument must use this narrower catalogue before applying Lemma 6. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

theorem closure_pathHistory_ae_eq {d : ℕ} (hd : 0 < d) (v : Path d) (n : ℕ) :
    closure (pathHistory v n) =ᵐ[volume] pathHistory v n := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  induction n with
  | zero => simp only [pathHistory, closure_singleton]; rfl
  | succ n ih =>
    have hb : closure (ball (v n) (dist (v n) (v (n + 1)))) =ᵐ[volume]
        ball (v n) (dist (v n) (v (n + 1))) :=
      closure_ae_eq_of_null_frontier
        (measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _))
    simp only [pathHistory, closure_union, closure_singleton]
    filter_upwards [ih, hb] with z hz hzb
    change (z ∈ closure (pathHistory v n) ∪
      ({v (n + 1)} ∪ ({v n} ∪ closure (ball (v n) (dist (v n) (v (n + 1))))))) =
      (z ∈ pathHistory v n ∪
      ({v (n + 1)} ∪ ({v n} ∪ ball (v n) (dist (v n) (v (n + 1))))))
    simp only [mem_union]
    rw [show (z ∈ closure (pathHistory v n)) = (z ∈ pathHistory v n) from hz,
      show (z ∈ closure (ball (v n) (dist (v n) (v (n + 1))))) =
        (z ∈ ball (v n) (dist (v n) (v (n + 1)))) from hzb]

theorem closure_pathHistory_volume_inter {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) (E : Set (Space d)) :
    volume (E ∩ closure (pathHistory v n)) = volume (E ∩ pathHistory v n) := by
  apply measure_congr
  filter_upwards [closure_pathHistory_ae_eq hd v n] with z hz
  exact propext (and_congr_right (fun _ ↦ Iff.of_eq hz))

namespace Parameters

theorem preEscapable_closure_pathHistory_iff {d : ℕ} (p : Parameters d) (hd : 0 < d)
    (law : FreshLaw d) (q : ℝ≥0∞) (v : Path d) (n : ℕ) (k : GridIndex d) :
    p.preEscapable law (closure (pathHistory v n)) q k ↔
      p.preEscapable law (pathHistory v n) q k := by
  simp only [preEscapable, closure_pathHistory_volume_inter hd, escapeWeight,
    obstacle, cthickening_closure]

theorem first_visit_history_shell {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales)
    (v : Path d) (y : Space d) {n : ℕ} (hn : 1 ≤ n)
    (hfirst : ∀ j < n, v j ∉ ball y p.L)
    (hvol : volume (ball y p.L ∩ pathHistory v n) ≤ 1 / 4) :
    closure (pathHistory v n) ⊆ (ball y (p.L - 2 * Real.sqrt d))ᶜ := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hd0 : (0 : ℝ) < d := by linarith
  have hrL : 2 * Real.sqrt d ≤ p.L := by
    have he := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (d : ℝ) / 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    have hs := Real.sq_sqrt (Nat.cast_nonneg d)
    have hspos := Real.sqrt_nonneg (d : ℝ)
    have hroot : 2 * Real.sqrt d ≤ d := by nlinarith
    have hdexp : (d : ℝ) ≤ Real.exp ((d : ℝ) / 2) := by
      nlinarith [sq_nonneg ((d : ℝ) - 2)]
    exact hroot.trans (hdexp.trans (p.exp_half_dim_le_L hp))
  exact first_visit_closed_history_shell v y hn (Real.sqrt_pos.mpr hd0) hrL
    (first_visit_shell_radius_volume (by have := hp.1; omega)) hfirst hvol

def firstCellDiscovery {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (v : Path d) (n : ℕ) : Prop :=
  ∃ k : GridIndex d, p.preEscapable law (pathHistory v n) q k ∧
    v n ∈ ball (p.gridCenter k) p.L ∧ ∀ j < n, v j ∉ ball (p.gridCenter k) p.L

theorem firstCellDiscovery_implies_cellDiscovery {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (v : Path d) (n : ℕ)
    (h : p.firstCellDiscovery law q v n) : p.cellDiscovery law q v n := by
  obtain ⟨k, hk, hv, _⟩ := h
  exact ⟨k, hk, hv⟩

theorem measurableSet_firstCellDiscovery {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {v : Path d | p.firstCellDiscovery law q v n} := by
  simp only [firstCellDiscovery, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  exact MeasurableSet.iUnion (fun k ↦
    (p.measurableSet_preEscapable_pathHistory law q n k).inter
      ((measurableSet_ball.preimage (measurable_pi_apply n)).inter
        (MeasurableSet.iInter (fun j ↦ MeasurableSet.iInter (fun _ ↦
          (measurableSet_ball.preimage (measurable_pi_apply j)).compl)))))

theorem firstCellDiscovery_frozen {d : ℕ} (p : Parameters d) (law : FreshLaw d)
    (q : ℝ≥0∞) (v : Path d) (n : ℕ) :
    p.firstCellDiscovery law q (fun j ↦ v (min j n)) n ↔
      p.firstCellDiscovery law q v n := by
  simp only [firstCellDiscovery, pathHistory_frozen, min_self]
  congr! 3
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  exact forall_congr' (fun hj ↦ by rw [min_eq_left (Nat.le_of_lt hj)])

theorem measurableSet_firstCellDiscovery_greedyPrefix {d : ℕ} (p : Parameters d)
    (law : FreshLaw d) (q : ℝ≥0∞) {Ω : Type*} (config : Ω → Configuration d)
    (start : Space d) (n : ℕ) :
    MeasurableSet[greedyPrefixInformation config start n]
      {ω | p.firstCellDiscovery law q (greedyPath (config ω).1 start) n} := by
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{v : Path d | p.firstCellDiscovery law q v n},
    p.measurableSet_firstCellDiscovery law q n, ?_⟩
  ext ω
  exact p.firstCellDiscovery_frozen law q (greedyPath (config ω).1 start) n

/-- The original any-discovery target remains separate in GoodCellStatements.
This target incorporates the user-authorized first-visit restriction. -/
def firstGoodCellDiscoveryBefore {d : ℕ} {Ω : Type*} (p : Parameters d)
    (config : Ω → Configuration d) (start : Space d) (law : FreshLaw d)
    (q : ℝ) (τ : Ω → ℕ∞) (s : ℕ) : Set Ω :=
  {ω | 1 ≤ s ∧ (s : ℕ∞) < τ ω ∧
    p.firstCellDiscovery law (ENNReal.ofReal q) (greedyPath (config ω).1 start) s}

def FirstGoodCellConditionalAccessAt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : Parameters d) (μ : Measure Ω) (config : Ω → Configuration d)
    (start : Space d) (law : FreshLaw d) (q α : ℝ) (τ : Ω → ℕ∞) (s : ℕ) : Prop :=
  ∀ B : Set Ω, MeasurableSet[greedyPrefixInformation config start s] B →
    ENNReal.ofReal α * μ (B ∩ p.firstGoodCellDiscoveryBefore config start law q τ s) ≤
      μ (B ∩ p.firstGoodCellDiscoveryBefore config start law q τ s ∩
        {ω | (fun n ↦ greedyPath (config ω).1 start (s + n)) ∈
          p.goodCellAccessEvent (sweptHistory (config ω).1 start s)})

end Parameters
end Capacity
