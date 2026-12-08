import Capacity.ConfigurationQuantification

/-! Measurability of the actual greedy point choice and the recursively constructed path.
Lexicographic resolution of finite nearest-point ties gives a unique winner described by
measurable predicates. Quantification over configuration points is provided by the finite
counting kernels, so no selected-point measurability assumption is added to the model.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem measurableSet_isGreedyChoice {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hconfig : Measurable config)
    {u y : Ω → Space d} (hu : Measurable u) (hy : Measurable y)
    {visited : Ω → Finset (Space d)}
    (hvisited : MeasurableSet {p : Ω × Space d | p.2 ∈ visited p.1}) :
    MeasurableSet {ω | IsGreedyChoice (config ω).1 (u ω) (visited ω) (y ω)} := by
  have hmem := measurableSet_mem_configuration hconfig hy
  have hnot : MeasurableSet {ω | y ω ∉ visited ω} :=
    (hvisited.preimage (measurable_id.prodMk hy)).compl
  have hleft : Measurable (fun p : Ω × Space d => dist (u p.1) (y p.1)) :=
    (hu.comp measurable_fst).dist (hy.comp measurable_fst)
  have hright : Measurable (fun p : Ω × Space d => dist (u p.1) p.2) :=
    (hu.comp measurable_fst).dist measurable_snd
  have hlex := measurableSet_lexPoint_le (hy.comp measurable_fst) measurable_snd
  have htest : MeasurableSet {p : Ω × Space d | p.2 ∉ visited p.1 →
      dist (u p.1) (y p.1) ≤ dist (u p.1) p.2 ∧
      (dist (u p.1) (y p.1) = dist (u p.1) p.2 → lexPoint (y p.1) ≤ lexPoint p.2)} := by
    convert hvisited.union ((measurableSet_le hleft hright).inter
      ((measurableSet_eq_fun hleft hright).compl.union hlex)) using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, Function.comp_apply]
    classical
    by_cases hv : p.2 ∈ visited p.1 <;>
      by_cases he : dist (u p.1) (y p.1) = dist (u p.1) p.2 <;> simp [hv, he]
  have hforall := measurableSet_forall_configuration hconfig (P := fun ω z =>
    z ∉ visited ω → dist (u ω) (y ω) ≤ dist (u ω) z ∧
      (dist (u ω) (y ω) = dist (u ω) z → lexPoint (y ω) ≤ lexPoint z)) htest
  convert (hmem.inter hnot).inter hforall using 1
  ext ω
  simp only [IsGreedyChoice, mem_ofPred_eq, mem_sdiff, Finset.mem_coe,
    mem_inter_iff, and_imp]

/-- The visited finite set may move measurably, represented by its membership relation. -/
theorem measurable_nearestUnvisited {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hconfig : Measurable config)
    {u : Ω → Space d} (hu : Measurable u) {visited : Ω → Finset (Space d)}
    (hvisited : MeasurableSet {p : Ω × Space d | p.2 ∈ visited p.1}) :
    Measurable (fun ω => nearestUnvisited (config ω).1 (u ω) (visited ω)) := by
  have hrem : MeasurableSet {ω | ((config ω).1 \ (visited ω : Set (Space d))).Nonempty} := by
    exact measurableSet_exists_configuration hconfig (P := fun ω z => z ∉ visited ω)
      hvisited.compl
  intro B hB
  have hcandidate : MeasurableSet {p : Ω × Space d |
      IsGreedyChoice (config p.1).1 (u p.1) (visited p.1) p.2} := by
    apply measurableSet_isGreedyChoice (hconfig.comp measurable_fst)
      (hu.comp measurable_fst) measurable_snd
    exact hvisited.preimage ((measurable_fst.fst).prodMk measurable_snd)
  have hhit := measurableSet_exists_configuration hconfig
    (P := fun ω y => IsGreedyChoice (config ω).1 (u ω) (visited ω) y ∧ y ∈ B)
    (hcandidate.inter (hB.preimage measurable_snd))
  have hdefault := hrem.compl.inter (hB.preimage hu)
  convert hhit.union hdefault using 1
  ext ω
  change nearestUnvisited (config ω).1 (u ω) (visited ω) ∈ B ↔
    (∃ y ∈ (config ω).1, IsGreedyChoice (config ω).1 (u ω) (visited ω) y ∧ y ∈ B) ∨
      (¬ ((config ω).1 \ (visited ω : Set (Space d))).Nonempty ∧ u ω ∈ B)
  by_cases hne : ((config ω).1 \ (visited ω : Set (Space d))).Nonempty
  · constructor
    · intro hBω
      have hs := nearestUnvisited_isGreedyChoice (config ω).2 (u ω) (visited ω) hne
      exact Or.inl ⟨_, hs.1.1, hs, hBω⟩
    · rintro (⟨y, _, hy, hyB⟩ | ⟨hempty, _⟩)
      · rwa [nearestUnvisited_eq_of_isGreedyChoice (config ω).2 hy]
      · exact False.elim (hempty hne)
  · rw [nearestUnvisited_eq_self_of_empty (u ω) (visited ω) hne]
    constructor
    · exact fun hBω => Or.inr ⟨hne, hBω⟩
    · rintro (⟨y, _, hy, _⟩ | ⟨_, hBω⟩)
      · exact False.elim (hne ⟨y, hy.1⟩)
      · exact hBω

theorem measurable_greedyPath_eval {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hconfig : Measurable config)
    {start : Ω → Space d} (hstart : Measurable start) (n : ℕ) :
    Measurable (fun ω => greedyPath (config ω).1 (start ω) n) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [greedyPath_zero] using hstart
    | succ n =>
      simp only [greedyPath_succ]
      apply measurable_nearestUnvisited hconfig (ih n (Nat.lt_succ_self n))
      have heq : {p : Ω × Space d | p.2 ∈ (walkState (config p.1).1 (start p.1) n).2} =
          ⋃ k ∈ Finset.range (n + 1),
            {p : Ω × Space d | greedyPath (config p.1).1 (start p.1) k = p.2} := by
        ext p
        simp only [visited_eq_path_image, Finset.mem_image, mem_iUnion, mem_ofPred_eq, exists_prop]
      rw [heq]
      exact (Finset.range (n + 1)).measurableSet_biUnion (fun k hk =>
        measurableSet_eq_fun ((ih k (Finset.mem_range.mp hk)).comp measurable_fst) measurable_snd)

theorem measurable_greedyPath {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hconfig : Measurable config)
    {start : Ω → Space d} (hstart : Measurable start) :
    Measurable (fun ω => greedyPath (config ω).1 (start ω)) :=
  measurable_pi_lambda _ (fun n => measurable_greedyPath_eval hconfig hstart n)

theorem UnitPoissonCountLaw.greedyPath_aemeasurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (start : Space d) :
    AEMeasurable (fun ω => greedyPath (config ω).1 start) μ := by
  have hm : @Measurable Ω (Path d)
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) _
      (fun ω => greedyPath (config ω).1 start) :=
    @measurable_greedyPath d Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)))
      config hProcess.configuration_measurable_completion (fun _ => start) measurable_const
  have hn : NullMeasurable (fun ω => greedyPath (config ω).1 start) μ := hm
  exact hn.aemeasurable

end Capacity
