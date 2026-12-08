import Paper62.CutoffBlockMoments
import Paper62.CutoffJoinMoment

/-! The cutoff and history-free endpoints on a common deterministic interval,
their centered difference, and the exact identity at each bisection in (2.2). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*}
local notation "Stream" => ℕ → Ω × sphere (0 : Space d) 1

def freeBlockEndpoint (a : ℝ) (config : Ω → Configuration d) (b m : ℕ) (w : Stream) : Space d :=
  ∑ j ∈ Finset.range m, (cutoffBlockState a config (b+j) w (b+j+1)).1

theorem freeBlockEndpoint_eq (a : ℝ) (config : Ω → Configuration d) (b m : ℕ) (w : Stream) :
    freeBlockEndpoint a config b m w =
      freeCutoffPath a 0 (fun j => config (w (b+j)).1) (fun j => (w (b+j)).2) m := by
  simp only [freeBlockEndpoint,freeCutoffPath,zero_add,cutoffBlockState,Nat.add_sub_cancel_left,
    sampledCutoffRun,cutoffRun,freeCutoffIncrement,noiseTail,Nat.add_zero]

def cutoffDifference (a : ℝ) (config : Ω → Configuration d) (b m : ℕ) (w : Stream) : Space d :=
  (cutoffBlockState a config b w (b+m)).1 - freeBlockEndpoint a config b m w

theorem cutoffDifference_measurable [MeasurableSpace Ω] (a : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) (b m : ℕ) : Measurable (cutoffDifference a config b m) :=
  (cutoffBlockState_measurable a hc b (b+m)).sub (Finset.measurable_fun_sum _ (fun j _ =>
    cutoffBlockState_measurable a hc (b+j) (b+j+1)))

theorem cutoffDifference_shift (a : ℝ) (config : Ω → Configuration d) (b m : ℕ) (w : Stream) :
    cutoffDifference a config b m w = cutoffDifference a config 0 m (noiseTail b w) := by
  have h₀ : noiseTail 0 (noiseTail b w) = noiseTail b w := by funext i; simp [noiseTail]
  simp only [cutoffDifference,freeBlockEndpoint_eq,cutoffBlockState,Nat.zero_add,Nat.sub_zero,
    Nat.add_sub_cancel_left,h₀,noiseTail]

theorem cutoffDifference_split (a : ℝ) (config : Ω → Configuration d) (s b l : ℕ) (w : Stream) :
    cutoffDifference a config s (b+l) w = cutoffJoin a config s b l w +
      (cutoffDifference a config s b w + cutoffDifference a config (s+b) l w) := by
  simp only [cutoffDifference,cutoffJoin,freeBlockEndpoint,Finset.sum_range_add,← Nat.add_assoc]
  abel

theorem cutoffDifference_indep [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hd : 0 < d)
    (a : ℝ) {config : Ω → Configuration d} (hc : Measurable config) (s m t n : ℕ)
    (hdis : Disjoint (Finset.Ico s (s+m)) (Finset.Ico t (t+n))) :
    IndepFun (cutoffDifference a config s m) (cutoffDifference a config t n) (cutoffInnovationLaw hd μ) := by
  let := uniformDirection_probability hd
  have he (b l : ℕ) (w v : Stream) (h : ∀ i ∈ Finset.Ico b (b+l), w i = v i) :
      cutoffDifference a config b l w = cutoffDifference a config b l v := by
    unfold cutoffDifference freeBlockEndpoint
    rw [cutoffBlockState_interval_congr a config h]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg Prod.fst (cutoffBlockState_interval_congr a config (fun i hi =>
      h i (Finset.Ico_subset_Ico (by omega) (by have := Finset.mem_range.mp hj; omega) hi)))
  exact indepFun_of_disjoint_innovations (μ.prod (uniformDirection d)) hdis (cutoffDifference_measurable a hc s m)
    (cutoffDifference_measurable a hc t n) (he s m) (he t n)

theorem cutoffDifference_centered [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (b m : ℕ) :
    let π := cutoffInnovationLaw hd μ
    Integrable (cutoffDifference a config b m) π ∧ (∫ w, cutoffDifference a config b m w ∂π) = 0 := by
  intro π
  obtain ⟨hX,hx⟩ := cutoffBlock_tip_centered hd ha hp hc b (b+m)
  have hs (j : ℕ) := cutoffBlock_tip_centered hd ha hp hc (b+j) (b+j+1)
  have hZ : Integrable (freeBlockEndpoint a config b m) π := integrable_finsetSum _ (fun j _ => (hs j).1)
  have hz : (∫ w, freeBlockEndpoint a config b m w ∂π) = 0 := by
    unfold freeBlockEndpoint
    rw [integral_finsetSum _ (fun j _ => (hs j).1)]
    exact Finset.sum_eq_zero (fun j _ => (hs j).2)
  exact ⟨hX.sub hZ,(integral_sub hX hZ).trans (by rw [hx,hz,sub_zero])⟩

theorem cutoffDifference_le_length {a : ℝ} (ha : 0 ≤ a) (config : Ω → Configuration d) (b m : ℕ) (w : Stream) :
    ‖cutoffDifference a config b m w‖ ≤ (2*(1.05*a))*m := by
  have hbound (s j : ℕ) : ‖(cutoffBlockState a config s w (s+j)).1‖ ≤ (j : ℝ)*(1.05*a) := by
    have h := cutoffRun_dist_start ha (0,∅) (fun i => config ((noiseTail s w) i).1) (fun i => ((noiseTail s w) i).2) j
    change dist (sampledCutoffRun a config (0,∅) (noiseTail s w) j).1 0 ≤ _ at h
    simpa only [cutoffBlockState,Nat.add_sub_cancel_left,dist_zero_right] using h
  have hZ : ‖freeBlockEndpoint a config b m w‖ ≤ m*(1.05*a) := by
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 1.05*a) (fun j _ => by simpa using hbound (b+j) 1)).trans_eq
    simp
  exact (norm_sub_le _ _).trans (by linarith only [hbound b m,hZ])

end Capacity.Paper62
