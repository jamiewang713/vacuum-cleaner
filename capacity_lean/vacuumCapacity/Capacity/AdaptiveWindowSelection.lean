import Capacity.GreedyExterior
import Capacity.GreedyMeasurability
import Capacity.FreshWindowApproximation

/-! Measurable selection of an unexamined open window from the actual greedy prefix.
The catalogue is deterministic and countable. Each selection branch is invariant under
erasing its selected window, a property derived from locality rather than assumed. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem measurableSet_disjoint_moving_step_ball {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (F : Set (Space d))
    {u v : Ω → Space d} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {ω | Disjoint F (ball (u ω) (dist (u ω) (v ω)))} := by
  have hc : IsClosed {p : Space d × Space d |
      ∀ z ∈ F, dist p.1 p.2 ≤ dist z p.1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun z => isClosed_iInter (fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)))
  convert hc.measurableSet.preimage (hu.prodMk hv) using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage]
  constructor
  · intro h z hz
    exact le_of_not_gt (fun hlt => Set.disjoint_left.mp h hz hlt)
  · intro h
    exact Set.disjoint_left.mpr (fun z hz hball => (not_lt_of_ge (h z hz)) hball)

theorem measurableSet_subset_moving_closedBall {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (F : Set (Space d)) {u : Ω → Space d}
    (hu : Measurable u) (ρ : ℝ) :
    MeasurableSet {ω | F ⊆ closedBall (u ω) ρ} := by
  have hc : IsClosed {u : Space d | ∀ z ∈ F, dist z u ≤ ρ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun z => isClosed_iInter (fun _ =>
      isClosed_le (by fun_prop) continuous_const))
  exact hc.measurableSet.preimage hu

theorem measurableSet_disjoint_sweptHistory {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {config : Ω → Configuration d} (hconfig : Measurable config)
    {start : Ω → Space d} (hstart : Measurable start)
    {F : Set (Space d)} (hF : MeasurableSet F) (n : ℕ) :
    MeasurableSet {ω | Disjoint F (sweptHistory (config ω).1 (start ω) n)} := by
  classical
  have hv : MeasurableSet {ω | ∀ k ∈ Finset.range (n + 1),
      greedyPath (config ω).1 (start ω) k ∉ F} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
      (hF.preimage (measurable_greedyPath_eval hconfig hstart k)).compl))
  have hb : MeasurableSet {ω | ∀ k ∈ Finset.range n,
      Disjoint F (stepBall (config ω).1 (start ω) k)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
      measurableSet_disjoint_moving_step_ball F
        (measurable_greedyPath_eval hconfig hstart k)
        (measurable_greedyPath_eval hconfig hstart (k + 1))))
  convert hv.inter hb using 1
  ext ω
  simp only [mem_ofPred_eq, mem_inter_iff, sweptHistory, disjoint_union_right,
    disjoint_iUnion_right, visited_eq_path_image, Finset.coe_image]
  constructor
  · rintro ⟨hvis, hballs⟩
    refine ⟨?_, hballs⟩
    intro k hk hkF
    exact Set.disjoint_left.mp hvis hkF ⟨k, hk, rfl⟩
  · rintro ⟨hvis, hballs⟩
    refine ⟨?_, hballs⟩
    apply Set.disjoint_left.mpr
    rintro z hzF ⟨k, hk, rfl⟩
    exact hvis k hk hzF

/-- Open unexamined windows also avoid the boundary of each preceding step ball. -/
theorem walkState_prefix_eq_of_open_disjoint_history {d : ℕ}
    {S S' F : Set (Space d)} (hlocal : LocallyFiniteConfiguration S)
    (hinfinite : S.Infinite) (hF : IsOpen F) (start : Space d) (n : ℕ)
    (hagree : S \ F = S' \ F) (hdisj : Disjoint F (sweptHistory S start n)) :
    ∀ k ≤ n, walkState S start k = walkState S' start k := by
  intro k hk
  apply walkState_eq_of_agree_outside hlocal hinfinite start hagree k
  intro j hj
  exact (hdisj.closure_right hF).mono_right
    (closed_stepBall_subset_closure_sweptHistory hlocal hinfinite start (lt_of_lt_of_le hj hk))

def freshWindowEligible {d : ℕ} (start : Space d) (n : ℕ) (ρ v : ℝ)
    (s : FreshWindowIndex d) : Set (Configuration d) :=
  {q | v < (volume (freshCandidateWindow s).1).toReal ∧
    (freshCandidateWindow s).1 ⊆ closedBall (greedyPath q.1 start n) ρ ∧
    Disjoint (freshCandidateWindow s).1 (sweptHistory q.1 start n)}

theorem freshWindowEligible_measurable {d : ℕ} (start : Space d) (n : ℕ)
    (ρ v : ℝ) (s : FreshWindowIndex d) :
    MeasurableSet (freshWindowEligible start n ρ v s) := by
  exact (MeasurableSet.const _).inter
    ((measurableSet_subset_moving_closedBall (freshCandidateWindow s).1
      (measurable_greedyPath_eval measurable_id measurable_const n) ρ).inter
      (measurableSet_disjoint_sweptHistory measurable_id measurable_const
        (freshCandidateWindow s).2.1 n))

def freshWindowCode {d : ℕ} (s : FreshWindowIndex d) : ℕ :=
  @Encodable.encode _ (Encodable.ofCountable (FreshWindowIndex d)) s

theorem freshWindowCode_injective {d : ℕ} :
    Function.Injective (freshWindowCode (d := d)) :=
  @Encodable.encode_injective _ (Encodable.ofCountable (FreshWindowIndex d))

def freshWindowBranch {d : ℕ} (start : Space d) (n : ℕ) (ρ v : ℝ)
    (s : FreshWindowIndex d) : Set (Configuration d) :=
  {q | q ∈ freshWindowEligible start n ρ v s ∧
    ∀ t, freshWindowCode t < freshWindowCode s → q ∉ freshWindowEligible start n ρ v t}

theorem freshWindowBranch_measurable {d : ℕ} (start : Space d) (n : ℕ)
    (ρ v : ℝ) (s : FreshWindowIndex d) :
    MeasurableSet (freshWindowBranch start n ρ v s) := by
  unfold freshWindowBranch
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (freshWindowEligible_measurable start n ρ v s).inter
    (MeasurableSet.iInter (fun t => MeasurableSet.iInter (fun _ =>
      (freshWindowEligible_measurable start n ρ v t).compl)))

theorem freshWindowBranch_pairwise_disjoint {d : ℕ} (start : Space d)
    (n : ℕ) (ρ v : ℝ) :
    Pairwise (fun s t => Disjoint (freshWindowBranch start n ρ v s)
      (freshWindowBranch start n ρ v t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro q hs ht
  have hcode : freshWindowCode s ≠ freshWindowCode t :=
    fun h => hst (freshWindowCode_injective h)
  rcases lt_or_gt_of_ne hcode with hlt | hgt
  · exact ht.2 s hlt hs.1
  · exact hs.2 t hgt ht.1

theorem exists_freshWindowBranch_of_eligible {d : ℕ} (start : Space d)
    (n : ℕ) (ρ v : ℝ) (q : Configuration d)
    (hex : ∃ s, q ∈ freshWindowEligible start n ρ v s) :
    ∃ s, q ∈ freshWindowBranch start n ρ v s := by
  classical
  have hcode : ∃ m : ℕ, ∃ s, q ∈ freshWindowEligible start n ρ v s ∧ freshWindowCode s = m := by
    obtain ⟨s, hs⟩ := hex
    exact ⟨freshWindowCode s, s, hs, rfl⟩
  obtain ⟨s, hs, hsm⟩ := Nat.find_spec hcode
  refine ⟨s, hs, ?_⟩
  intro t hlt ht
  have hmin := Nat.find_min' hcode ⟨t, ht, rfl⟩
  omega

theorem freshWindowBranch_congr_prefix {d : ℕ} (start : Space d) (n : ℕ)
    (ρ v : ℝ) (s : FreshWindowIndex d) {q q' : Configuration d}
    (hprefix : ∀ k ≤ n, walkState q.1 start k = walkState q'.1 start k) :
    q ∈ freshWindowBranch start n ρ v s ↔ q' ∈ freshWindowBranch start n ρ v s := by
  have hh := sweptHistory_eq_of_walkState_prefix_eq start n hprefix
  have hp : greedyPath q.1 start n = greedyPath q'.1 start n :=
    congrArg Prod.fst (hprefix n le_rfl)
  simp only [freshWindowBranch, freshWindowEligible, mem_ofPred_eq, hh, hp]

theorem freshWindowBranch_erase_iff {d : ℕ} (start : Space d) (n : ℕ)
    (ρ v : ℝ) (s : FreshWindowIndex d) (q : Configuration d) (hinfinite : q.1.Infinite) :
    q ∈ freshWindowBranch start n ρ v s ↔
      restrictConfiguration (freshCandidateWindow s).1ᶜ q ∈ freshWindowBranch start n ρ v s := by
  let F := freshCandidateWindow s
  let q' := restrictConfiguration F.1ᶜ q
  have hi' : q'.1.Infinite := infinite_sdiff_of_locallyFinite q.2 hinfinite F.2.2
  have hagree : q.1 \ F.1 = q'.1 \ F.1 := by ext z; simp [q', restrictConfiguration]
  constructor
  · intro hq
    have hprefix := walkState_prefix_eq_of_open_disjoint_history q.2 hinfinite
      (freshCandidateWindow_isOpen s) start n hagree hq.1.2.2
    exact (freshWindowBranch_congr_prefix start n ρ v s hprefix).mp hq
  · intro hq'
    have hprefix := walkState_prefix_eq_of_open_disjoint_history q'.2 hi'
      (freshCandidateWindow_isOpen s) start n hagree.symm hq'.1.2.2
    exact (freshWindowBranch_congr_prefix start n ρ v s hprefix).mp hq'

theorem freshWindowEligible.long_step_void {d : ℕ} (start : Space d) (n : ℕ)
    {ρ v : ℝ} (hρ : 0 < ρ) (s : FreshWindowIndex d) (q : Configuration d)
    (hinfinite : q.1.Infinite) (hs : q ∈ freshWindowEligible start n ρ v s)
    (hstep : ρ ≤ dist (greedyPath q.1 start n) (greedyPath q.1 start (n + 1))) :
    Disjoint q.1 (freshCandidateWindow s).1 := by
  have hsub : (freshCandidateWindow s).1 ⊆ ball (greedyPath q.1 start n) ρ := by
    have h := (freshCandidateWindow_isOpen s).subset_interior_iff.mpr hs.2.1
    rwa [interior_closedBall _ hρ.ne'] at h
  have hvoid : Disjoint q.1
      (ball (greedyPath q.1 start n) ρ \ sweptHistory q.1 start n) :=
    greedy_long_step_fresh_ball_empty q.2 hinfinite start n
      (visited_subset_sweptHistory q.1 start n) hstep
  apply hvoid.mono_right
  intro z hz
  exact ⟨hsub hz, fun hzh => Set.disjoint_left.mp hs.2.2 hz hzh⟩

theorem ThickLocallyRelaxed.exists_freshWindowBranch {d : ℕ} (hd : 0 < d)
    (start : Space d) (n : ℕ) (q : Configuration d) (hinfinite : q.1.Infinite)
    {r ρ v : ℝ}
    (hrel : ThickLocallyRelaxed (sweptHistory q.1 start n) (greedyPath q.1 start n) r)
    (hρ : inductionMinRadius d ≤ ρ) (hρr : ρ ≤ r) (hv0 : 0 ≤ v)
    (hv : v < (volume (ball (0 : Space d) ρ)).toReal / 2) :
    ∃ s, q ∈ freshWindowBranch start n ρ v s := by
  have hv' : ENNReal.ofReal v < volume (ball (greedyPath q.1 start n) ρ) / 2 := by
    apply (ENNReal.ofReal_lt_iff_lt_toReal hv0 (by finiteness)).2
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, volume_ball_center_eq]
    exact hv
  obtain ⟨s, hsub, hdisj, hvol, _⟩ :=
    hrel.exists_freshCandidate_preserving_prefix hd q.2 hinfinite start n hρ hρr hv'
  apply exists_freshWindowBranch_of_eligible start n ρ v q
  refine ⟨s, ?_, hsub.trans ball_subset_closedBall,
    hdisj.mono_right (Metric.self_subset_cthickening _)⟩
  exact (ENNReal.ofReal_lt_iff_lt_toReal hv0
    (poissonWindow_volume_ne_top (freshCandidateWindow s))).1 hvol

/-- A path which retains the revealed coordinates and is constant after n. -/
def greedyPrefix {d : ℕ} (start : Space d) (n : ℕ) (q : Configuration d) : Path d :=
  fun k => greedyPath q.1 start (min k n)

theorem measurable_greedyPrefix {d : ℕ} (start : Space d) (n : ℕ) :
    Measurable (greedyPrefix start n) :=
  measurable_pi_lambda _ (fun k =>
    measurable_greedyPath_eval measurable_id measurable_const (min k n))

theorem greedyPrefix_eq_of_state_prefix_eq {d : ℕ} (start : Space d) (n : ℕ)
    {q q' : Configuration d}
    (hprefix : ∀ k ≤ n, walkState q.1 start k = walkState q'.1 start k) :
    greedyPrefix start n q = greedyPrefix start n q' :=
  funext (fun k => congrArg Prod.fst (hprefix _ (min_le_right k n)))

theorem freshWindowBranch_inter_prefix_erase_iff {d : ℕ} (start : Space d) (n : ℕ)
    (ρ v : ℝ) (s : FreshWindowIndex d) (P : Set (Path d))
    (q : Configuration d) (hinfinite : q.1.Infinite) :
    (q ∈ freshWindowBranch start n ρ v s ∧ greedyPrefix start n q ∈ P) ↔
      (restrictConfiguration (freshCandidateWindow s).1ᶜ q ∈ freshWindowBranch start n ρ v s ∧
        greedyPrefix start n (restrictConfiguration (freshCandidateWindow s).1ᶜ q) ∈ P) := by
  let F := freshCandidateWindow s
  let q' := restrictConfiguration F.1ᶜ q
  have hi' : q'.1.Infinite := infinite_sdiff_of_locallyFinite q.2 hinfinite F.2.2
  have hagree : q.1 \ F.1 = q'.1 \ F.1 := by ext z; simp [q', restrictConfiguration]
  have hbranch := freshWindowBranch_erase_iff start n ρ v s q hinfinite
  constructor
  · rintro ⟨hq, hP⟩
    have hprefix := walkState_prefix_eq_of_open_disjoint_history q.2 hinfinite
      (freshCandidateWindow_isOpen s) start n hagree hq.1.2.2
    exact ⟨hbranch.mp hq, by rwa [← greedyPrefix_eq_of_state_prefix_eq start n hprefix]⟩
  · rintro ⟨hq', hP⟩
    have hprefix := walkState_prefix_eq_of_open_disjoint_history q'.2 hi'
      (freshCandidateWindow_isOpen s) start n hagree.symm hq'.1.2.2
    exact ⟨hbranch.mpr hq', by rwa [← greedyPrefix_eq_of_state_prefix_eq start n hprefix]⟩

/-- Only the fresh volume in the one tested ball is needed for selection. This
form also applies when H2's lower tested radius depends on the comparison horizon. -/
theorem exists_freshWindowBranch_of_thickened_fresh_volume {d : ℕ}
    (start : Space d) (n : ℕ) (q : Configuration d) {ρ v : ℝ}
    (hv0 : 0 ≤ v) (hv : v < (volume (ball (0 : Space d) ρ)).toReal / 2)
    (hfresh : volume (ball (greedyPath q.1 start n) ρ) / 2 ≤
      volume (ball (greedyPath q.1 start n) ρ \ cthickening (Real.sqrt d) (sweptHistory q.1 start n))) :
    ∃ s, q ∈ freshWindowBranch start n ρ v s := by
  have hv' : ENNReal.ofReal v < volume (ball (greedyPath q.1 start n) ρ) / 2 := by
    apply (ENNReal.ofReal_lt_iff_lt_toReal hv0 (by finiteness)).2
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, volume_ball_center_eq]
    exact hv
  obtain ⟨s, hsub, hvol⟩ := exists_freshCandidateWindow_subset_volume_gt
    (isOpen_ball.sdiff isClosed_cthickening) (hv'.trans_le hfresh)
  apply exists_freshWindowBranch_of_eligible start n ρ v q
  refine ⟨s, ?_, (hsub.trans sdiff_subset).trans ball_subset_closedBall, ?_⟩
  · exact (ENNReal.ofReal_lt_iff_lt_toReal hv0
      (poissonWindow_volume_ne_top (freshCandidateWindow s))).1 hvol
  · exact Set.disjoint_left.mpr (fun z hz hzh =>
      (hsub hz).2 (Metric.self_subset_cthickening _ hzh))

theorem exists_freshWindowBranch_of_nonheavy {d : ℕ} (hd : 0 < d)
    (start : Space d) (n : ℕ) (q : Configuration d) {ρ v : ℝ}
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) (sweptHistory q.1 start n)
      (greedyPath q.1 start n) ρ)
    (hρ : inductionMinRadius d ≤ ρ) (hv0 : 0 ≤ v)
    (hv : v < (volume (ball (0 : Space d) ρ)).toReal / 2) :
    ∃ s, q ∈ freshWindowBranch start n ρ v s :=
  exists_freshWindowBranch_of_thickened_fresh_volume start n q hv0 hv
    (thickened_fresh_volume_half_le_of_not_heavy hn
      (inductionHeavyThreshold_le_half_volume hd hρ _))

end Capacity
