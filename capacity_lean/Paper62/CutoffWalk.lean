import Capacity.DemonMeasurability
import Paper62.SparseOverlap
import Paper62.SphericalCaps
import Mathlib.Probability.Independence.InfinitePi

/-! The two walks driven by the same relative innovations in §2.1.
Take `a = unitVolumeRadius d` for proposals of physical intensity one. -/

noncomputable section
open MeasureTheory Metric Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity.Paper62

/-- Candidate displacements in a radius-`1.05 a` query, with the active
history given in absolute coordinates. -/
def cutoffCandidates {d : ℕ} (a : ℝ) (x : Space d) (F : Set (Space d)) (q : Configuration d) :
    Configuration d :=
  restrictConfiguration {z | ‖z‖ ≤ 1.05*a ∧ x+z ∉ F} q

/-- An empty query takes the auxiliary step and clears all active search balls. -/
def cutoffStep {d : ℕ} (a : ℝ) (state : Space d × Set (Space d))
    (q : Configuration d) (θ : sphere (0 : Space d) 1) : Space d × Set (Space d) :=
  let K := cutoffCandidates a state.1 state.2 q
  if K.1.Nonempty then
    let z := nearestUnvisited K.1 0 ∅
    (state.1+z, state.2 ∪ ball state.1 ‖z‖)
  else (state.1+a • θ.1, ∅)

/-- The full sequence of states of `Y`, including all positions preceding a reset. -/
def cutoffRun {d : ℕ} (a : ℝ) (initial : Space d × Set (Space d))
    (q : ℕ → Configuration d) (θ : ℕ → sphere (0 : Space d) 1) :
    ℕ → Space d × Set (Space d)
  | 0 => initial
  | n+1 => cutoffStep a (cutoffRun a initial q θ n) (q n) (θ n)

/-- The history-free displacement of `Z` uses precisely the same proposal and direction. -/
def freeCutoffIncrement {d : ℕ} (a : ℝ) (q : Configuration d) (θ : sphere (0 : Space d) 1) :
    Space d := (cutoffStep a (0, ∅) q θ).1

/-- The history-free path `Z` driven by the same indexed innovations as `Y`. -/
def freeCutoffPath {d : ℕ} (a : ℝ) (x : Space d) (q : ℕ → Configuration d)
    (θ : ℕ → sphere (0 : Space d) 1) (n : ℕ) : Space d :=
  x + ∑ i ∈ Finset.range n, freeCutoffIncrement a (q i) (θ i)

theorem freeCutoffPath_succ {d : ℕ} (a : ℝ) (x : Space d) (q : ℕ → Configuration d)
    (θ : ℕ → sphere (0 : Space d) 1) (n : ℕ) :
    freeCutoffPath a x q θ (n+1) = freeCutoffPath a x q θ n + freeCutoffIncrement a (q n) (θ n) := by
  simp only [freeCutoffPath, Finset.sum_range_succ, add_assoc]

private theorem nearest_mem_configuration {d : ℕ} (q : Configuration d) (hq : q.1.Nonempty) :
    nearestUnvisited q.1 0 ∅ ∈ q.1 := by
  exact (nearestUnvisited_isGreedyChoice q.2 0 ∅ (by simpa using hq)).1.1

/-- Each transition of `Y` is capped, and its new tip is exterior to the
updated history even when the old state is supplied externally. -/
theorem cutoffStep_invariants {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (state : Space d × Set (Space d))
    (q : Configuration d) (θ : sphere (0 : Space d) 1) :
    dist (cutoffStep a state q θ).1 state.1 ≤ 1.05*a ∧
      (cutoffStep a state q θ).1 ∉ (cutoffStep a state q θ).2 := by
  let K := cutoffCandidates a state.1 state.2 q
  by_cases h : K.1.Nonempty
  · let z := nearestUnvisited K.1 0 ∅
    obtain ⟨_, hr, hout⟩ := nearest_mem_configuration K h
    have he : dist (state.1+z) state.1 = ‖z‖ := by simp [dist_eq_norm]
    simp only [cutoffStep, ← show K = cutoffCandidates a state.1 state.2 q from rfl,
      if_pos h, mem_union, mem_ball, not_or]
    exact ⟨he.trans_le hr, hout, he.not_lt⟩
  · change ¬(cutoffCandidates a state.1 state.2 q).1.Nonempty at h
    simp [cutoffStep, h, dist_eq_norm, norm_smul, abs_of_nonneg ha]
    linarith

/-- Until the history-free proposal lands in the old history, the two
increments coincide. A fallback caused by an empty full ball is shared. -/
theorem cutoffStep_agrees_with_free {d : ℕ} (a : ℝ) (x : Space d) (F : Set (Space d))
    (q : Configuration d) (θ : sphere (0 : Space d) 1)
    (hsafe : (cutoffCandidates a 0 ∅ q).1.Nonempty → x + freeCutoffIncrement a q θ ∉ F) :
    (cutoffStep a (x,F) q θ).1 = x + freeCutoffIncrement a q θ := by
  let K := cutoffCandidates a 0 ∅ q
  let L := cutoffCandidates a x F q
  have hsub : L.1 ⊆ K.1 := fun _ hz => ⟨hz.1, hz.2.1, notMem_empty _⟩
  by_cases h : K.1.Nonempty
  · let z := nearestUnvisited K.1 0 ∅
    have hfree : freeCutoffIncrement a q θ = z := by
      simp [freeCutoffIncrement, cutoffStep, ← show K = cutoffCandidates a 0 ∅ q from rfl, h, z]
    have hchoice := nearestUnvisited_isGreedyChoice K.2 0 ∅ (by simpa using h)
    have hzL : z ∈ L.1 := ⟨hchoice.1.1.1, hchoice.1.1.2.1, hfree ▸ hsafe h⟩
    have hL : L.1.Nonempty := ⟨z, hzL⟩
    have he : nearestUnvisited L.1 0 ∅ = z := nearestUnvisited_eq_of_isGreedyChoice L.2
      ⟨⟨hzL, hchoice.1.2⟩, fun w hw => hchoice.2 w ⟨hsub hw.1, hw.2⟩⟩
    simp only [cutoffStep, ← show L = cutoffCandidates a x F q from rfl, if_pos hL, he, hfree]
  · have hL : ¬L.1.Nonempty := fun hL => h (hL.mono hsub)
    simp only [freeCutoffIncrement, cutoffStep, ← show K = cutoffCandidates a 0 ∅ q from rfl,
      ← show L = cutoffCandidates a x F q from rfl, if_neg h, if_neg hL, zero_add]

theorem cutoffStep_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (a : ℝ)
    {x : Ω → Space d} {F : Ω → Set (Space d)} {q : Ω → Configuration d}
    {θ : Ω → sphere (0 : Space d) 1} (hx : Measurable x)
    (hF : MeasurableSet {p : Ω × Space d | p.2 ∈ F p.1}) (hq : Measurable q) (hθ : Measurable θ) :
    Measurable (fun ω => (cutoffStep a (x ω, F ω) (q ω) (θ ω)).1) ∧
    MeasurableSet {p : Ω × Space d | p.2 ∈ (cutoffStep a (x p.1, F p.1) (q p.1) (θ p.1)).2} := by
  let K (ω : Ω) := cutoffCandidates a (x ω) (F ω) (q ω)
  have hK : Measurable K := measurable_moving_restrictConfiguration hq
    ((measurableSet_le measurable_snd.norm measurable_const).inter
      (hF.compl.preimage (measurable_fst.prodMk ((hx.comp measurable_fst).add measurable_snd))))
  have hne : MeasurableSet {ω | (K ω).1.Nonempty} := by
    simpa [Set.Nonempty] using
      (measurableSet_exists_configuration hK (P := fun _ _ => True) (by simp))
  let z (ω : Ω) := nearestUnvisited (K ω).1 0 ∅
  have hz : Measurable z := measurable_nearestUnvisited hK measurable_const (by simp)
  constructor
  · have he : (fun ω => (cutoffStep a (x ω,F ω) (q ω) (θ ω)).1) =
        fun ω => if (K ω).1.Nonempty then x ω + z ω else x ω + a • (θ ω).1 := by
      funext ω
      by_cases h : (cutoffCandidates a (x ω) (F ω) (q ω)).1.Nonempty <;>
        simp [cutoffStep, K, z, h]
    rw [he]
    exact Measurable.ite hne (hx.add hz) (hx.add ((measurable_subtype_coe.comp hθ).const_smul a))
  · have he : {p : Ω × Space d | p.2 ∈ (cutoffStep a (x p.1,F p.1) (q p.1) (θ p.1)).2} =
        Prod.fst ⁻¹' {ω | (K ω).1.Nonempty} ∩
          ({p : Ω × Space d | p.2 ∈ F p.1} ∪ {p | dist p.2 (x p.1) < ‖z p.1‖}) := by
      ext p
      by_cases h : (cutoffCandidates a (x p.1) (F p.1) (q p.1)).1.Nonempty <;>
        simp [cutoffStep, K, z, mem_ball, h]
    rw [he]
    exact (hne.preimage measurable_fst).inter (hF.union
      (measurableSet_lt (measurable_snd.dist (hx.comp measurable_fst)) (hz.norm.comp measurable_fst)))

/-- Each observed tip and the membership relation for the active history are
measurable for every sequence of measurable relative innovations. -/
theorem cutoffRun_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (a : ℝ)
    (x : Space d) {F : Set (Space d)} (hF : MeasurableSet F)
    {q : ℕ → Ω → Configuration d} {θ : ℕ → Ω → sphere (0 : Space d) 1}
    (hq : ∀ j, Measurable (q j)) (hθ : ∀ j, Measurable (θ j)) (n : ℕ) :
    Measurable (fun ω => (cutoffRun a (x,F) (fun j => q j ω) (fun j => θ j ω) n).1) ∧
    MeasurableSet {p : Ω × Space d | p.2 ∈ (cutoffRun a (x,F) (fun j => q j p.1) (fun j => θ j p.1) n).2} := by
  induction n with
  | zero => exact ⟨measurable_const, hF.preimage measurable_snd⟩
  | succ n ih => exact cutoffStep_measurable a ih.1 ih.2 (hq n) (hθ n)

/-- Uniform direction obtained by normalizing Euclidean surface measure. -/
def uniformDirection (d : ℕ) : Measure (sphere (0 : Space d) 1) :=
  (volume.toSphere (univ : Set (sphere (0 : Space d) 1)))⁻¹ • volume.toSphere

theorem uniformDirection_probability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (uniformDirection d) := by
  constructor
  rw [uniformDirection, Measure.smul_apply, smul_eq_mul, sphere_mass928 hd]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr
    (mul_pos (Nat.cast_pos.mpr hd) (unitBallCoefficient_pos d))).ne' ENNReal.ofReal_ne_top

/-- The proposal sample and the fallback direction are independent within
each query, and these pairs are independent between queries. -/
def cutoffInnovationLaw {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Measure (ℕ → Ω × sphere (0 : Space d) 1) := by
  let := uniformDirection_probability hd
  exact Measure.infinitePi (fun _ : ℕ => μ.prod (uniformDirection d))

/-- The history-free steps have one common marginal and are jointly independent
under the innovation law used by the cutoff walk. -/
theorem freeCutoffIncrement_iid {d : ℕ} (hd : 0 < d) (a : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hc : Measurable config) :
    let f := fun p : Ω × sphere (0 : Space d) 1 => freeCutoffIncrement a (config p.1) p.2
    iIndepFun (fun (j : ℕ) ω => f (ω j)) (cutoffInnovationLaw hd μ) ∧
      ∀ j : ℕ, (cutoffInnovationLaw hd μ).map (fun ω => f (ω j)) =
        (μ.prod (uniformDirection d)).map f := by
  let := uniformDirection_probability hd
  intro f
  have hf : Measurable f := (cutoffStep_measurable a (x := fun _ => 0) (F := fun _ => ∅)
    measurable_const (by simp) (hc.comp measurable_fst) measurable_snd).1
  constructor
  · exact iIndepFun_infinitePi (fun _ : ℕ => hf)
  · intro j
    change (Measure.infinitePi (fun _ : ℕ => μ.prod (uniformDirection d))).map
      (f ∘ (fun ω : ℕ → Ω × sphere (0 : Space d) 1 => ω j)) = _
    rw [← Measure.map_map hf (measurable_pi_apply j), Measure.infinitePi_map_eval]

/-- At a fixed state, the two tips can disagree only if the shared Poisson
proposal contains an atom in the old part of the current query. The auxiliary
direction cancels even when the full query ball is empty. -/
theorem cutoffStep_disagreement_le_volume {d : ℕ} (hd : 0 < d) (a : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (x : Space d) {F : Set (Space d)}
    (hF : MeasurableSet F) (θ : Ω → sphere (0 : Space d) 1) :
    μ {ω | (cutoffStep a (x,F) (config ω) (θ ω)).1 ≠ x + freeCutoffIncrement a (config ω) (θ ω)} ≤
      volume (ball x (1.05*a) ∩ F) := by
  let E : PoissonWindow d := ⟨closedBall x (1.05*a) ∩ F, measurableSet_closedBall.inter hF,
    isBounded_closedBall.subset inter_subset_left⟩
  have h := (hp.translate x).nonvoid_probability_le_volume E
  apply (measure_mono (t := {ω | ¬Disjoint (translateConfiguration x (config ω)).1 E.1}) ?_).trans
    (h.trans_eq (marked_closedBall_volume_eq_ball hd x _ F))
  intro ω hne hdisj
  apply hne
  apply cutoffStep_agrees_with_free
  intro hsuccess hin
  let K := cutoffCandidates a 0 ∅ (config ω)
  let z := nearestUnvisited K.1 0 ∅
  have hfree : freeCutoffIncrement a (config ω) (θ ω) = z := by
    simp only [freeCutoffIncrement, cutoffStep, if_pos hsuccess, zero_add, z, K]
  rw [hfree] at hin
  have hz := nearest_mem_configuration K hsuccess
  have hq : x+z ∈ (translateConfiguration x (config ω)).1 := ⟨z, hz.1, rfl⟩
  have hr : ‖z‖ ≤ 1.05*a := hz.2.1
  exact Set.disjoint_left.mp hdisj hq ⟨by simpa [mem_closedBall, dist_eq_norm] using hr, hin⟩

/-- The sparse-history one-step estimate for the common innovations in
Lemma 2.2. The probability concerns the Poisson proposal at this query. -/
theorem cutoffStep_sparse_disagreement {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (W : Path d) {N t : ℕ} (ht : t ≤ N)
    {H : ℝ} (hs : sparsePositions (unitVolumeRadius d) H W N)
    (hc : ∀ i < t, dist (W i) (W (i+1)) ≤ 1.05*unitVolumeRadius d)
    (x : Space d) (hout : x ∉ openSearchHistory W t) (θ : Ω → sphere (0 : Space d) 1) :
    μ {ω | (cutoffStep (unitVolumeRadius d) (x,openSearchHistory W t) (config ω) (θ ω)).1 ≠
      x + freeCutoffIncrement (unitVolumeRadius d) (config ω) (θ ω)} ≤
      ENNReal.ofReal (H * (2.1 : ℝ)^4 * (1.05*Real.sqrt 3/2)^d) := by
  exact (cutoffStep_disagreement_le_volume hd _ hp x
    ((measurableSet_openSearchHistory t).preimage (measurable_const.prodMk measurable_id)) θ).trans
    (sparse_ball_overlap_le hd W ht hs hc x hout)

/-- Starting with empty history, the active balls at every time are exactly
the search balls of a suffix of the observed path. A reset starts a new suffix. -/
theorem cutoffRun_active_suffix {d : ℕ} (a : ℝ) (x : Space d) (q : ℕ → Configuration d)
    (θ : ℕ → sphere (0 : Space d) 1) (n : ℕ) :
    let Y := cutoffRun a (x,∅) q θ
    ∃ b ≤ n, (Y n).2 = openSearchHistory (fun i => (Y (b+i)).1) (n-b) := by
  let Y := cutoffRun a (x,∅) q θ
  change ∃ b ≤ n, (Y n).2 = openSearchHistory (fun i => (Y (b+i)).1) (n-b)
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    let K := cutoffCandidates a (Y n).1 (Y n).2 (q n)
    by_cases h : K.1.Nonempty
    · obtain ⟨b, hb, hF⟩ := ih
      let z := nearestUnvisited K.1 0 ∅
      have he : Y (n+1) = ((Y n).1+z, (Y n).2 ∪ ball (Y n).1 ‖z‖) := by
        change cutoffStep a (Y n) (q n) (θ n) = _
        simp [cutoffStep, ← show K = cutoffCandidates a (Y n).1 (Y n).2 (q n) from rfl, h, z]
      refine ⟨b, by omega, ?_⟩
      rw [show n+1-b = (n-b)+1 by omega, openSearchHistory, ← hF,
        show b+(n-b) = n by omega, show b+(n-b+1) = n+1 by omega, he]
      simp [dist_eq_norm]
    · refine ⟨n+1, le_rfl, ?_⟩
      rw [Nat.sub_self, openSearchHistory]
      change (cutoffStep a (Y n) (q n) (θ n)).2 = ∅
      simp only [cutoffStep, ← show K = cutoffCandidates a (Y n).1 (Y n).2 (q n) from rfl, if_neg h]

private theorem sparsePositions_suffix {d : ℕ} {a H : ℝ} {W : Path d} {N b m : ℕ}
    (hs : sparsePositions a H W N) (hm : b+m ≤ N) :
    sparsePositions a H (fun i => W (b+i)) m := by
  intro x u hu
  apply le_trans _ (hs x u hu)
  have hcard : ((Finset.range (m+1)).filter (fun i => dist (W (b+i)) x < u*a)).card ≤
      ((Finset.range (N+1)).filter (fun i => dist (W i) x < u*a)).card := by
    apply Finset.card_le_card_of_injOn (fun i => b+i)
    · intro i hi
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show b+i < N+1 by omega),
        (Finset.mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ he => Nat.add_left_cancel he
  exact_mod_cast hcard

/-- The active part of a sparse realized trajectory is itself a capped sparse
prefix, and the current tip is outside each of its open search balls. -/
theorem cutoffRun_active_geometry {d : ℕ} {a H : ℝ} (ha : 0 ≤ a) (x : Space d)
    (q : ℕ → Configuration d) (θ : ℕ → sphere (0 : Space d) 1) (n : ℕ) :
    let Y := cutoffRun a (x,∅) q θ
    sparsePositions a H (fun i => (Y i).1) n →
    ∃ (W : Path d) (k : ℕ), (Y n).2 = openSearchHistory W k ∧ sparsePositions a H W k ∧
      (∀ i < k, dist (W i) (W (i+1)) ≤ 1.05*a) ∧ (Y n).1 ∉ openSearchHistory W k := by
  intro Y hs
  obtain ⟨b, hb, hF⟩ := cutoffRun_active_suffix a x q θ n
  let W (i : ℕ) := (Y (b+i)).1
  have hs' : sparsePositions a H W (n-b) := sparsePositions_suffix (W := fun i => (Y i).1)
    (b := b) (m := n-b) hs (by omega)
  have hc (i : ℕ) (_ : i < n-b) : dist (W i) (W (i+1)) ≤ 1.05*a := by
    rw [dist_comm]
    change dist (Y (b+(i+1))).1 (Y (b+i)).1 ≤ _
    rw [← Nat.add_assoc]
    exact (cutoffStep_invariants ha (Y (b+i)) (q (b+i)) (θ (b+i))).1
  have hext (k : ℕ) : (Y k).1 ∉ (Y k).2 := by
    cases k with
    | zero => exact notMem_empty _
    | succ j => exact (cutoffStep_invariants ha (Y j) (q j) (θ j)).2
  change (Y n).2 = openSearchHistory W (n-b) at hF
  have hout := hext n
  rw [hF] at hout
  exact ⟨W,n-b,hF,hs',hc,hout⟩

/-- One-step disagreement at a realizable sparse cutoff history. Sparsity
counts every earlier position, including those before the most recent reset. -/
theorem cutoffRun_sparse_next_disagreement {d : ℕ} (hd : 0 < d) (x : Space d)
    (q : ℕ → Configuration d) (θ : ℕ → sphere (0 : Space d) 1) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (direction : Ω → sphere (0 : Space d) 1) {H : ℝ} :
    let a := unitVolumeRadius d
    let Y := cutoffRun a (x,∅) q θ
    sparsePositions a H (fun i => (Y i).1) n →
    μ {ω | (cutoffStep a (Y n) (config ω) (direction ω)).1 ≠
      (Y n).1 + freeCutoffIncrement a (config ω) (direction ω)} ≤
      ENNReal.ofReal (H * (2.1 : ℝ)^4 * (1.05*Real.sqrt 3/2)^d) := by
  intro a Y hs
  obtain ⟨W,k,hF,hs',hc,hout⟩ := cutoffRun_active_geometry (unitVolumeRadius_pos d).le x q θ n hs
  have h := cutoffStep_sparse_disagreement hd hp W (N := k) (t := k) le_rfl hs' hc (Y n).1 hout direction
  change (Y n).2 = openSearchHistory W k at hF
  rwa [← hF, Prod.eta] at h

end Capacity.Paper62
