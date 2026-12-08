import Paper62.CutoffVisitTrial
import Paper62.SeparatedVisits
import Paper62.VisitCount
import Capacity.NoiseRunRestart

/-! The stopped geometric estimate for successive visits to a deterministic
ball in Lemma 2.3. All histories and visit times are observed on the cutoff walk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- A sparse prefix through a given time is exactly the survival event
strictly before the first violation, since the counts increase with time. -/
def sparseBallVisit {d : ℕ} {Ω : Type*} (a H : ℝ) (config : Ω → Configuration d)
    (y : Space d) (u : ℝ) (t : ℕ) : Set (ℕ → Ω × sphere (0 : Space d) 1) :=
  {w | sparsePositions a H (fun i => (sampledCutoffRun a config (0,∅) w i).1) t ∧
    (sampledCutoffRun a config (0,∅) w t).1 ∈ ball y (u*a)}

theorem noisePrefix_monotone {A : Type*} [MeasurableSpace A] :
    Monotone (fun t => MeasurableSpace.comap (noisePrefix (Ω := A) t) inferInstance) := by
  intro i j hij B hB
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let r (p : Finset.range j → A) (k : Finset.range i) := p ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp k.2).trans_le hij)⟩
  have hr : Measurable r := measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  exact MeasurableSpace.measurableSet_comap.mpr ⟨r ⁻¹' C,hC.preimage hr,rfl⟩

theorem sparseBallVisit_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config) (a H : ℝ) (y : Space d) (u : ℝ)
    (b : Ω × sphere (0 : Space d) 1) (t : ℕ) :
    MeasurableSet[MeasurableSpace.comap (noisePrefix t) inferInstance] (sparseBallVisit a H config y u t) := by
  let A := Ω × sphere (0 : Space d) 1
  let Y := sampledCutoffRun a config (0,∅)
  let W (p : Finset.range t → A) (i : ℕ) := (Y (noisePrefixFill b t p) i).1
  have hm (i : ℕ) : Measurable (fun p => W p i) := (cutoffRun_measurable a 0 MeasurableSet.empty
    (fun k => hc.comp (measurable_fst.comp ((measurable_pi_apply k).comp (measurable_noisePrefixFill b t))))
    (fun k => measurable_snd.comp ((measurable_pi_apply k).comp (measurable_noisePrefixFill b t))) i).1
  let C := {p | sparsePositions a H (W p) t ∧ W p t ∈ ball y (u*a)}
  have hC : MeasurableSet C := ((isClosed_sparsePositions a H t).measurableSet.preimage
    (measurable_pi_lambda _ hm)).inter (measurableSet_ball.preimage (hm t))
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨C,hC,?_⟩
  ext w
  have he (i : ℕ) (hi : i ≤ t) : W (noisePrefix t w) i = (Y w i).1 := congrArg Prod.fst
    (cutoffRun_congr a _ (fun k hk => by simp [noisePrefixFill, hk.trans_le hi, noisePrefix])
      (fun k hk => by simp [noisePrefixFill,hk.trans_le hi,noisePrefix]))
  have hs : sparsePositions a H (W (noisePrefix t w)) t ↔ sparsePositions a H (fun i => (Y w i).1) t := by
    unfold sparsePositions
    have he' (x : Space d) (v : ℝ) :
        (Finset.range (t+1)).filter (fun i => dist (W (noisePrefix t w) i) x < v*a) =
        (Finset.range (t+1)).filter (fun i => dist (Y w i).1 x < v*a) := by
      apply Finset.filter_congr
      intro i hi
      rw [he i (by have := Finset.mem_range.mp hi; omega)]
    simp only [he']
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr hs (by rw [he t le_rfl])

/-- Under the strictly shorter-time induction hypothesis, the probability of
at least `k+1` selected positive visits before the first sparsity violation
is at most `(1/4)^k`. The ball and all its real radii are deterministic. -/
theorem cutoff_sparse_separated_visits.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ h₁ : ℝ, h₁ ≤ h₀ → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ n : ℕ, let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ (y : Space d) (u : ℝ), 1 ≤ u → ∀ k : ℕ,
      let L := ⌈(d : ℝ)^100+(2*u+1)^4⌉₊
      let V := sparseBallVisit a (Real.exp (h₁*d)) config y u
      π (⋃ i ∈ Finset.range (n+1), separatedVisit V L k i) ≤ (1/4 : ℝ≥0∞)^k := by
  obtain ⟨h₀,hpos,htrial⟩ := sparse_cutoff_delayed_return.{u}
  refine ⟨h₀,hpos,?_⟩
  filter_upwards [htrial] with d hdtrial
  intro hd h₁ hh Ω _ μ _ config hp hc n a Y π hret y u hu k L V
  let A := Ω × sphere (0 : Space d) 1
  let F (i : ℕ) := MeasurableSpace.comap (noisePrefix (Ω := A) i) inferInstance
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν)))
  obtain ⟨b,_⟩ := nonempty_of_measure_ne_zero (μ := ν) (s := univ) (by simp [ν])
  apply separatedVisit_geometric π F noisePrefix_monotone (fun i => (measurable_noisePrefix i).comap_le)
    (fun i => sparseBallVisit_measurable hc a _ y u b i) L n (1/4) _ k
  intro t ht B hB hBV
  by_cases ht₀ : 0 < t
  · have hsub : (B ∩ ⋃ i ∈ Finset.Icc (t+L) n, V i) ⊆
        B ∩ {w | ∃ j ∈ Finset.Icc L (n-t), (Y (0,∅) w (t+j)).1 ∈ ball y (u*a)} := by
      rintro w ⟨hw,hw'⟩
      obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp hw'
      obtain ⟨hil,hin⟩ := Finset.mem_Icc.mp hi
      refine ⟨hw,i-t,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [show t+(i-t) = i by omega]
      exact hv.2
    exact (measure_mono hsub).trans (cutoff_delayed_return_on_prefix hd hc _ y u L n t ht₀ hB
      (fun w hw => (hBV hw).2) (fun s hs hy => hdtrial hd h₁ hh hp hc n hret hs y u hu hy))
  · have he : B = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hw => ht₀ (hBV hw).1)
    simp [he]

/-- Count all positions through a time no later than the first violation,
including positions at zero and at the violation time itself. -/
def stoppedBallVisitsAbove {d : ℕ} (a H : ℝ) (n : ℕ) (y : Space d) (u : ℝ) (b : ℕ)
    (W : Path d) : Prop :=
  ∃ t ≤ n, (∀ i < t, sparsePositions a H W i) ∧
    b < ((Finset.range (t+1)).filter (fun i => W i ∈ ball y (u*a))).card

theorem cutoff_stopped_ball_occupation.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ h₁ : ℝ, h₁ ≤ h₀ → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ n : ℕ, let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ (y : Space d) (u : ℝ), 1 ≤ u → ∀ k : ℕ,
      let L := ⌈(d : ℝ)^100+(2*u+1)^4⌉₊
      π {w | stoppedBallVisitsAbove a (Real.exp (h₁*d)) n y u (k*L+2) (fun i => (Y (0,∅) w i).1)} ≤
        (1/4 : ℝ≥0∞)^k := by
  obtain ⟨h₀,hpos,hgeo⟩ := cutoff_sparse_separated_visits.{u}
  refine ⟨h₀,hpos,?_⟩
  filter_upwards [hgeo] with d hgeo
  intro hd h₁ hh Ω _ μ _ config hp hc n a Y π hret y u hu k L
  apply (measure_mono _).trans (hgeo hd h₁ hh hp hc n hret y u hu k)
  rintro w ⟨t,ht,hpre,hmany⟩
  by_contra hnone
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  apply hmany.not_ge (card_stopped_visits_le (sparseBallVisit a _ config y u) hL w ht k
    (fun i => (Y (0,∅) w i).1 ∈ ball y (u*a)) (fun i _ hit hv => ⟨hpre i hit,hv⟩) ?_)
  intro i hi hs
  exact hnone (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),hs⟩)

end Capacity.Paper62
