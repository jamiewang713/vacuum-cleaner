import Paper62.ProtectedSearch
import Paper62.LandingDensity

/-! First-atom density and cutoff mass of a protected Poisson query.
The unseen portion may be any Borel set and the cutoff is finite. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

theorem protectedSearch_no_hit {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    {U : Set (Space d)} (hU : MeasurableSet U) (c : Space d) (L : ℝ≥0) :
    μ {ω | protectedSearch U c L (cfg ω) = Sum.inr ()} =
      ENNReal.ofReal (Real.exp (-volume.real (U ∩ closedBall c L))) := by
  let W : PoissonWindow d := ⟨U ∩ closedBall c L,hU.inter measurableSet_closedBall,
    isBounded_closedBall.subset inter_subset_right⟩
  simpa only [protectedSearch_none_iff,Measure.real,W] using hp.void_probability W

private theorem masked_first_hit {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    (q : Configuration d) (hi : q.1.Infinite) (hc : c ∉ q.1) :
    let K := closedBall c L \ U
    let z := greedyPath (q.1 \ K) c 1
    protectedSearch U c L q = if z ∈ closedBall c L then Sum.inl z else Sum.inr () := by
  intro K z
  have hb : Bornology.IsBounded K := isBounded_closedBall.subset sdiff_subset
  have hinf := q.2.infinite_sdiff_bounded hi hb
  have hloc := q.2.mono (show (q.1 \ K) ⊆ q.1 from sdiff_subset)
  have hz : IsGreedyChoice (q.1 \ K) c {c} z :=
    nearestUnvisited_isGreedyChoice hloc _ _ (hinf.sdiff (Finset.finite_toSet _)).nonempty
  have eligible {w : Space d} (hw : w ∈ q.1 ∩ (U ∩ closedBall c L)) :
      w ∈ (q.1 \ K) \ (({c} : Finset (Space d)) : Set (Space d)) :=
    ⟨⟨hw.1,fun h => h.2 hw.2.1⟩,by
      simpa only [Finset.mem_coe,Finset.mem_singleton] using (fun he => hc (he ▸ hw.1) : w ≠ c)⟩
  split_ifs with h
  · apply protectedSearch_eq_of_choice
    refine ⟨⟨⟨hz.1.1.1,?_,h⟩,by simp⟩,fun w hw => hz.2 w (eligible hw.1)⟩
    by_contra hn
    exact hz.1.1.2 ⟨h,hn⟩
  · apply (protectedSearch_none_iff U c L q).mpr
    apply Set.disjoint_left.mpr
    intro w hw hA
    apply h
    have hle := (hz.2 w (eligible ⟨hw,hA⟩)).1
    rw [mem_closedBall,dist_comm]
    exact hle.trans (by simpa only [mem_closedBall,dist_comm w c] using hA.2)

private theorem hit_density_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (hc : Measurable cfg) (hd : 0 < d) {U A : Set (Space d)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    (c : Space d) (L : ℝ≥0) :
    μ {ω | ∃ w ∈ A, protectedSearch U c L (cfg ω) = Sum.inl w} =
      ∫⁻ w in (A ∩ closedBall c L) ∩ U,
        ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U))) := by
  let K := closedBall c L \ U
  let z (ω : Ω) := greedyPath ((cfg ω).1 \ K) c 1
  let B := A ∩ closedBall c L
  have hK : MeasurableSet K := measurableSet_closedBall.diff hU
  have hb : Bornology.IsBounded K := isBounded_closedBall.subset sdiff_subset
  have hB : MeasurableSet B := hA.inter measurableSet_closedBall
  have he : {ω | ∃ w ∈ A, protectedSearch U c L (cfg ω) = Sum.inl w} =ᵐ[μ] z ⁻¹' B := by
    filter_upwards [hp.ae_infinite hd,hp.disjoint_null_set_ae (measurableSet_singleton c)
      (by let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩; exact measure_singleton c)] with ω hω h₀
    have hg := masked_first_hit U c L (cfg ω) hω (fun hc => Set.disjoint_left.mp h₀ hc (mem_singleton c))
    apply propext
    change (∃ w ∈ A, protectedSearch U c L (cfg ω) = .inl w) ↔ z ω ∈ A ∧ z ω ∈ closedBall c L
    change protectedSearch U c L (cfg ω) = (if z ω ∈ closedBall c L then .inl (z ω) else .inr ()) at hg
    rw [hg]
    split_ifs with ht <;> simp [ht]
  rw [measure_congr he]
  have mz : Measurable z :=
    measurable_greedyPath_eval ((measurable_restrictConfiguration Kᶜ hK.compl).comp hc) measurable_const 1
  have hmap := exterior_landing_density_of_measurable hp hc hd c hK hb
  have hval := congrArg (fun m : Measure (Space d) => m B) hmap
  change μ.map z B = _ at hval
  rw [Measure.map_apply mz hB,withDensity_apply _ hB,Measure.restrict_restrict hB] at hval
  have hsub : B ∩ Kᶜ = B ∩ U := by
    ext w
    change (w ∈ A ∧ w ∈ closedBall c L) ∧ ¬(w ∈ closedBall c L ∧ w ∉ U) ↔ _
    change _ ↔ (w ∈ A ∧ w ∈ closedBall c L) ∧ w ∈ U
    tauto
  rw [hsub] at hval
  apply hval.trans
  apply setLIntegral_congr_fun (hB.inter hU)
  intro w hw
  have hs : ball c (dist c w) ⊆ closedBall c L :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by simpa only [mem_closedBall,dist_comm w c] using hw.1.2))
  have heq : ball c (dist c w) \ K = ball c (dist c w) ∩ U := by
    ext y
    change y ∈ ball c (dist c w) ∧ ¬(y ∈ closedBall c L ∧ y ∉ U) ↔ y ∈ ball c (dist c w) ∧ y ∈ U
    constructor
    · rintro ⟨hy,hn⟩
      exact ⟨hy,of_not_not fun h => hn ⟨hs hy,h⟩⟩
    · rintro ⟨hy,hu⟩
      exact ⟨hy,fun h => h.2 hu⟩
  exact congrArg (fun V : Set (Space d) => ENNReal.ofReal (Real.exp (-volume.real V))) heq

/-- For every Borel landing test the first-hit contribution is Lebesgue
density exp(-|U ∩ B(c,|w-c|)|) on the searched part of the unseen region. -/
theorem protectedSearch_hit_density {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (hd : 0 < d) {U A : Set (Space d)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    (c : Space d) (L : ℝ≥0) :
    μ {ω | ∃ w ∈ A, protectedSearch U c L (cfg ω) = Sum.inl w} =
      ∫⁻ w in (A ∩ closedBall c L) ∩ U,
        ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U))) :=
  hit_density_measurable hp.completion hp.configuration_measurable_completion hd hU hA c L

end Capacity.Paper62
