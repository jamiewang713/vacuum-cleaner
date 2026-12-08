import Paper62.LandingDensity
import Capacity.FinitePoissonComparison

/-! Section 4.1. Conditioning a Poisson cloud to be empty in a bounded
old history changes the law of a finite prefix by the exponential of
the overlap, on paths whose new landings avoid that history. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace Capacity.Paper62

/-- Only positive-time landings are tested. The initial tip may lie in `K`. -/
def eligibleLandings {d : ℕ} (K : Set (Space d)) (n : ℕ) : Set (Path d) :=
  {v | ∀ i < n, v (i+1) ∉ K}

theorem measurableSet_eligibleLandings {d : ℕ} {K : Set (Space d)} (hK : MeasurableSet K)
    (n : ℕ) : MeasurableSet (eligibleLandings K n) := by
  unfold eligibleLandings
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    hK.compl.preimage (measurable_pi_apply (i+1))

/-- Likelihood relative to a fresh walk from the same tip. -/
def cutLikelihood {d : ℕ} (K : Set (Space d)) (n : ℕ) (v : Path d) : ℝ≥0∞ :=
  (eligibleLandings K n).indicator
    (fun w => ENNReal.ofReal (Real.exp (volume.real (K ∩ openSearchHistory w n)))) v

theorem measurable_overlapVolume {d : ℕ} {K : Set (Space d)} (hK : MeasurableSet K) (n : ℕ) :
    Measurable (fun w : Path d => volume.real (K ∩ openSearchHistory w n)) :=
  (measurable_measure_prodMk_left
    ((hK.preimage (measurable_snd : Measurable (@Prod.snd (Path d) (Space d)))).inter
      (measurableSet_openSearchHistory n)) (ν := (volume : Measure (Space d)))).ennreal_toReal

theorem measurable_cutLikelihood {d : ℕ} {K : Set (Space d)} (hK : MeasurableSet K) (n : ℕ) :
    Measurable (cutLikelihood K n) := by
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_overlapVolume hK n))).indicator
    (measurableSet_eligibleLandings hK n)

private theorem void_iff_eligible_and_exterior {d : ℕ} (K : Set (Space d)) (x : Space d) (n : ℕ)
    (q : Configuration d) (hi : q.1.Infinite) (hx : x ∉ q.1)
    (ht : ∀ c ∈ insert x q.1, Set.InjOn (dist c) q.1) :
    Disjoint q.1 K ↔ greedyPrefix x n q ∈ eligibleLandings K n ∧
      Disjoint (pathExteriorConfiguration n (greedyPrefix x n q) q).1 K := by
  let v := greedyPath q.1 x
  have hh : pathHistory (greedyPrefix x n q) n = sweptHistory q.1 x n :=
    (pathHistory_frozen v n).trans (pathHistory_greedyPath q.1 x n)
  constructor
  · intro h
    refine ⟨fun i hi' => ?_, h.mono inter_subset_left (Subset.rfl)⟩
    have hz := (greedyPath_step_spec q.2 hi x i).1
    simpa only [greedyPrefix, min_eq_left (Nat.succ_le_of_lt hi')] using Set.disjoint_left.mp h hz
  · rintro ⟨he, hext⟩
    apply Set.disjoint_left.mpr
    intro z hz hzK
    by_cases hold : z ∈ closure (sweptHistory q.1 x n)
    · have Hvis := (mem_closure_sweptHistory_iff_visited q.2 hi x ht n hz).mp hold
      rw [visited_eq_path_image] at Hvis
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp Hvis
      cases j with
      | zero => exact hx hz
      | succ i =>
        have hj' : i+1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have he' := he i (Nat.lt_of_succ_le hj')
        exact he' (by simpa only [greedyPrefix, min_eq_left hj'] using hzK)
    · apply Set.disjoint_left.mp hext _ hzK
      exact ⟨hz, by rwa [hh]⟩

set_option maxHeartbeats 800000 in
private theorem exterior_prefix_event_of_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (x : Space d) (n : ℕ) (K : PoissonWindow d)
    {P : Set (Path d)} (hP : MeasurableSet P) :
    μ {ω | greedyPrefix x n (restrictConfiguration K.1ᶜ (config ω)) ∈ P} =
      ∫⁻ v in P, cutLikelihood K.1 n v ∂μ.map (fun ω => greedyPrefix x n (config ω)) := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  let V (ω : Ω) := greedyPrefix x n (config ω)
  let R (q : Configuration d) := restrictConfiguration K.1ᶜ q
  let X (ω : Ω) := (V ω, pathExteriorConfiguration n (V ω) (config ω))
  let Y (p : Ω × Ω) := (V p.1, pathExteriorConfiguration n (V p.1) (config p.2))
  let B := (P ∩ eligibleLandings K.1 n) ×ˢ {q : Configuration d | Disjoint q.1 K.1}
  have hv : Measurable V := (measurable_greedyPrefix x n).comp hc
  have hR : Measurable R := measurable_restrictConfiguration _ K.2.1.compl
  have hX : Measurable X := hv.prodMk ((measurable_pathExteriorConfiguration n).comp
    (hv.prodMk hc))
  have hY : Measurable Y := (hv.comp measurable_fst).prodMk
    ((measurable_pathExteriorConfiguration n).comp ((hv.comp measurable_fst).prodMk
      (hc.comp measurable_snd)))
  have hvoid : MeasurableSet {q : Configuration d | Disjoint q.1 K.1} := by
    simp only [← configurationCount_eq_zero_iff]
    exact (measurableSet_singleton 0).preimage (measurable_configurationCount K)
  have hB : MeasurableSet B := (hP.inter (measurableSet_eligibleLandings K.2.1 n)).prod hvoid
  let E := {q : Configuration d | greedyPrefix x n (R q) ∈ P}
  have hE : MeasurableSet E := hP.preimage ((measurable_greedyPrefix x n).comp hR)
  have hfactor := hp.void_inter_of_erase_iff hd K E hE (fun q _ => by
    change greedyPrefix x n (R q) ∈ P ↔ greedyPrefix x n (R (R q)) ∈ P
    rw [show R (R q) = R q from restrictConfiguration_restrict_of_subset Subset.rfl q])
  have hset : ({ω | Disjoint (config ω).1 K.1} ∩ {ω | config ω ∈ E} : Set Ω) =ᵐ[μ] X ⁻¹' B := by
    filter_upwards [hp.ae_infinite hd, hp.disjoint_null_set_ae (measurableSet_singleton x)
      (measure_singleton x), hp.radial_injective_ae hd x] with ω hi hx ht
    have h := void_iff_eligible_and_exterior K.1 x n (config ω) hi
      (fun h => Set.disjoint_left.mp hx h (mem_singleton _)) ht
    have herase (hdis : Disjoint (config ω).1 K.1) : R (config ω) = config ω := by
      apply Subtype.ext
      exact inter_eq_left.mpr (fun _ hy => Set.disjoint_left.mp hdis hy)
    apply propext
    change Disjoint (config ω).1 K.1 ∧ greedyPrefix x n (R (config ω)) ∈ P ↔
      (V ω ∈ P ∧ V ω ∈ eligibleLandings K.1 n) ∧ Disjoint _ K.1
    constructor
    · rintro ⟨hv₀, hmem⟩
      rw [herase hv₀] at hmem
      exact ⟨⟨hmem, (h.mp hv₀).1⟩, (h.mp hv₀).2⟩
    · rintro ⟨⟨hmem, he⟩, hdis⟩
      have hv₀ := h.mpr ⟨he, hdis⟩
      exact ⟨hv₀, by rwa [herase hv₀]⟩
  let expVol (r : ℝ) := ENNReal.ofReal (Real.exp r)
  have hexp (a b : ℝ) : expVol a * expVol b = expVol (a+b) := by
    simp only [expVol, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have cancel : expVol (volume.real K.1) * expVol (-volume.real K.1) = 1 := by
    simp only [hexp, add_neg_cancel, expVol, Real.exp_zero, ENNReal.ofReal_one]
  have hprob : expVol (-volume.real K.1) * μ {ω | config ω ∈ E} =
      ∫⁻ ω, μ {η | Y (ω, η) ∈ B} ∂μ := by
    change _ = expVol (-volume.real K.1) * μ {ω | config ω ∈ E} at hfactor
    rw [← hfactor, measure_congr hset, ← Measure.map_apply hX hB,
      hp.open_exterior_joint_law_of_measurable hc hd x n]
    exact (Measure.map_apply hY hB).trans (Measure.prod_apply (hB.preimage hY))
  change μ {ω | config ω ∈ E} = _
  rw [← lintegral_indicator hP, lintegral_map ((measurable_cutLikelihood K.2.1 n).indicator hP) hv]
  calc
    _ = expVol (volume.real K.1) * (expVol (-volume.real K.1) * μ {ω | config ω ∈ E}) := by
      rw [← mul_assoc, cancel, one_mul]
    _ = _ := by
      rw [hprob, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro ω
      let F := closure (pathHistory (V ω) n)
      let D : PoissonWindow d := ⟨K.1 \ F, K.2.1.diff isClosed_closure.measurableSet,
        K.2.2.subset sdiff_subset⟩
      by_cases hPω : V ω ∈ P <;> by_cases hel : V ω ∈ eligibleLandings K.1 n
      · have hslice : {η | Y (ω, η) ∈ B} = {η | Disjoint (config η).1 D.1} := by
          ext η
          change (V ω ∈ P ∧ V ω ∈ eligibleLandings K.1 n) ∧
            Disjoint ((config η).1 ∩ Fᶜ) K.1 ↔ Disjoint (config η).1 (K.1 \ F)
          simp only [hPω, hel, and_self, true_and, Set.disjoint_left, mem_inter_iff,
            mem_compl_iff, mem_sdiff]
          tauto
        rw [hslice, hp.void_probability D]
        change expVol (volume.real K.1) * expVol (-volume.real (K.1 \ F)) = _
        rw [hexp, indicator_of_mem hPω, cutLikelihood, indicator_of_mem hel]
        apply congrArg expVol
        have hvol := measureReal_inter_add_sdiff (μ := volume) (s := K.1)
          (show MeasurableSet F from isClosed_closure.measurableSet) K.2.2.measure_lt_top.ne
        have hf : volume.real (K.1 ∩ F) = volume.real (K.1 ∩ openSearchHistory (V ω) n) := by
          apply congrArg ENNReal.toReal
          apply measure_congr
          filter_upwards [closedHistory_ae_openSearchHistory hd (V ω) n] with y hy
          exact propext (and_congr_right (fun _ => Iff.of_eq hy))
        linarith
      all_goals simp [B, Y, hPω, hel, cutLikelihood]

/-- At a deterministic old history, the finite continuation law relative to
the fresh law has density `1{all new landings avoid K} exp(|K ∩ S|)`.
Here `S` is the union of all new open search balls through time `n`. -/
theorem exterior_prefix_likelihood {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (x : Space d) (n : ℕ) (K : PoissonWindow d)
    {P : Set (Path d)} (hP : MeasurableSet P) :
    μ {ω | greedyPrefix x n (restrictConfiguration K.1ᶜ (config ω)) ∈ P} =
      ∫⁻ v in P, cutLikelihood K.1 n v ∂(poissonGreedyLaw μ config x).map (freezePath n) := by
  have h := exterior_prefix_event_of_measurable hp.completion hp.configuration_measurable_completion
    hd x n K hP
  rw [hp.completed_prefix_law] at h
  exact h

private theorem independent_exterior_prefix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (t k : ℕ) (v : Path d) {P : Set (Path d)} (hP : MeasurableSet P) :
    μ {η | greedyPrefix (v t) k (pathExteriorConfiguration t v (config η)) ∈ P} =
      ∫⁻ w in P, cutLikelihood (openSearchHistory v t) k w
        ∂(poissonGreedyLaw μ config (v t)).map (freezePath k) := by
  let F := openSearchHistory v t
  let K := closure (pathHistory v t)
  have hF : MeasurableSet F := (measurableSet_openSearchHistory t).preimage
    (measurable_const.prodMk measurable_id)
  have hb : Bornology.IsBounded F := by
    clear hF
    dsimp [F]
    induction t with
    | zero => exact Bornology.isBounded_empty
    | succ t ih => exact ih.union isBounded_ball
  have hdiff : ∀ᵐ η ∂μ, Disjoint (config η).1 (symmDiff K F) :=
    hp.disjoint_null_set_ae (isClosed_closure.measurableSet.symmDiff hF)
      (measure_symmDiff_eq_zero_iff.mpr (closedHistory_ae_openSearchHistory hd v t))
  refine (measure_congr ?_).trans (exterior_prefix_likelihood hp hd (v t) k ⟨F, hF, hb⟩ hP)
  filter_upwards [hdiff] with η hη
  have hconf : pathExteriorConfiguration t v (config η) = restrictConfiguration Fᶜ (config η) := by
    apply Subtype.ext
    ext z
    change (z ∈ (config η).1 ∧ z ∉ K) ↔ (z ∈ (config η).1 ∧ z ∉ F)
    apply and_congr_right
    intro hz
    have hm := Set.disjoint_left.mp hη hz
    simp only [Set.mem_symmDiff] at hm
    tauto
  change (greedyPrefix (v t) k (pathExteriorConfiguration t v (config η)) ∈ P) =
    (greedyPrefix (v t) k (restrictConfiguration Fᶜ (config η)) ∈ P)
  rw [hconf]

set_option maxHeartbeats 800000 in
private theorem cut_likelihood_of_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (start : Space d) (t k : ℕ)
    {B : Set (Path d × Path d)} (hB : MeasurableSet B) :
    μ {ω | (greedyPrefix start t (config ω),
        fun i => greedyPath (config ω).1 start (t + min i k)) ∈ B} =
      ∫⁻ v, ∫⁻ w in (fun u => (v, u)) ⁻¹' B, cutLikelihood (openSearchHistory v t) k w
        ∂(poissonGreedyLaw μ config (v t)).map (freezePath k)
        ∂μ.map (fun ω => greedyPrefix start t (config ω)) := by
  let : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  let V (ω : Ω) := greedyPrefix start t (config ω)
  let X (ω : Ω) := (V ω, pathExteriorConfiguration t (V ω) (config ω))
  let Y (p : Ω × Ω) := (V p.1, pathExteriorConfiguration t (V p.1) (config p.2))
  let f (p : Path d × Configuration d) := (p.1, greedyPrefix (p.1 t) k p.2)
  have hv : Measurable V := (measurable_greedyPrefix start t).comp hc
  have hX : Measurable X := hv.prodMk ((measurable_pathExteriorConfiguration t).comp
    (hv.prodMk hc))
  have hY : Measurable Y := (hv.comp measurable_fst).prodMk
    ((measurable_pathExteriorConfiguration t).comp ((hv.comp measurable_fst).prodMk
      (hc.comp measurable_snd)))
  have hu : Measurable (fun p : Path d × Configuration d => p.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  have hf : Measurable f := measurable_fst.prodMk (measurable_pi_lambda _ (fun i =>
    measurable_greedyPath_eval measurable_snd hu (min i k)))
  let eval (p : Path d × Ω) := f (p.1, pathExteriorConfiguration t p.1 (config p.2))
  have hev : Measurable eval := hf.comp (measurable_fst.prodMk
    ((measurable_pathExteriorConfiguration t).comp (measurable_fst.prodMk (hc.comp measurable_snd))))
  have hactual : {ω | (V ω, fun i => greedyPath (config ω).1 start (t + min i k)) ∈ B}
      =ᵐ[μ] X ⁻¹' (f ⁻¹' B) := by
    filter_upwards [hp.ae_infinite hd, hp.fresh_closed_configuration_eq_ae hd start] with ω hi hclose
    have hh : pathHistory (V ω) t = sweptHistory (config ω).1 start t :=
      (pathHistory_frozen _ t).trans (pathHistory_greedyPath _ _ _)
    have hu : V ω t = greedyPath (config ω).1 start t := by simp [V, greedyPrefix]
    have heq : (fun i => greedyPath (config ω).1 start (t + min i k)) =
        greedyPrefix (V ω t) k (X ω).2 := by
      funext i
      change _ = greedyPath ((config ω).1 \ closure (pathHistory (V ω) t)) (V ω t) (min i k)
      rw [hh, hclose t, hu, greedyPath_restart_outside_history (config ω).2 hi]
    change ((V ω, _) ∈ B) = ((V ω, _) ∈ B)
    rw [heq]
  have hsec (v : Path d) : MeasurableSet ((fun u => (v, u)) ⁻¹' B) :=
    hB.preimage (measurable_const.prodMk measurable_id)
  let I (v : Path d) := ∫⁻ w in (fun u => (v, u)) ⁻¹' B, cutLikelihood (openSearchHistory v t) k w
        ∂(poissonGreedyLaw μ config (v t)).map (freezePath k)
  have hI (v : Path d) : μ {η | eval (v, η) ∈ B} = I v :=
    independent_exterior_prefix hp hd t k v (hsec v)
  have hmI : Measurable I := by
    have heq : (fun v : Path d => μ {η | eval (v, η) ∈ B}) = I := funext hI
    rw [← heq]
    exact measurable_measure_prodMk_left (hB.preimage hev)
  change μ _ = ∫⁻ v, I v ∂μ.map V
  rw [measure_congr hactual, ← Measure.map_apply hX (hB.preimage hf),
    hp.open_exterior_joint_law_of_measurable hc hd start t]
  change ((μ.prod μ).map Y) (f ⁻¹' B) = _
  rw [Measure.map_apply hY (hB.preimage hf), Measure.prod_apply ((hB.preimage hf).preimage hY),
    lintegral_map hmI hv]
  exact lintegral_congr fun ω => hI (V ω)

/-- Section 4.1 at a deterministic cut of the actual walk. For any measurable
joint event of the past through `t` and the continuation through lag `k`,
integrate the fresh law from the actual tip with the exact overlap likelihood. -/
theorem deterministic_cut_likelihood {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (t k : ℕ) {B : Set (Path d × Path d)} (hB : MeasurableSet B) :
    μ {ω | (greedyPrefix start t (config ω),
        fun i => greedyPath (config ω).1 start (t + min i k)) ∈ B} =
      ∫⁻ v, ∫⁻ w in (fun u => (v, u)) ⁻¹' B, cutLikelihood (openSearchHistory v t) k w
        ∂(poissonGreedyLaw μ config (v t)).map (freezePath k)
        ∂(poissonGreedyLaw μ config start).map (freezePath t) := by
  have h := cut_likelihood_of_measurable hp.completion hp.configuration_measurable_completion
    hd start t k hB
  rw [hp.completed_prefix_law] at h
  simp only [hp.poissonGreedyLaw_completion] at h
  exact h

end Capacity.Paper62
