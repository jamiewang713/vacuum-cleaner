import Paper62.SparseOccupation

/-! The coupled retry used in the proof of the cutoff join estimate (2.1). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*}

/-- Increment driven by query number `i` on a fresh stream from state `s`. -/
def cutoffIncrement (a : ℝ) (config : Ω → Configuration d) (s : Space d × Set (Space d))
    (w : ℕ → Ω × sphere (0 : Space d) 1) (i : ℕ) : Space d :=
  (sampledCutoffRun a config s w (i+1)).1 - (sampledCutoffRun a config s w i).1

theorem sampledCutoffRun_tip_measurable [MeasurableSpace Ω] (a : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) (s : Space d × Set (Space d)) (hs : MeasurableSet s.2) (i : ℕ) :
    Measurable (fun w => (sampledCutoffRun a config s w i).1) :=
  (cutoffRun_measurable a s.1 hs (fun k => hc.comp (measurable_fst.comp (measurable_pi_apply k)))
    (fun k => measurable_snd.comp (measurable_pi_apply k)) i).1

theorem cutoffIncrement_measurable [MeasurableSpace Ω] (a : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) {s : Space d × Set (Space d)} (hs : MeasurableSet s.2) (i : ℕ) :
    Measurable (fun w => cutoffIncrement a config s w i) :=
  (sampledCutoffRun_tip_measurable a hc s hs (i+1)).sub (sampledCutoffRun_tip_measurable a hc s hs i)

private theorem fresh_increment_translate (a : ℝ) (config : Ω → Configuration d) (x : Space d)
    (w : ℕ → Ω × sphere (0 : Space d) 1) (i : ℕ) :
    cutoffIncrement a config (x,∅) w i = cutoffIncrement a config (0,∅) w i := by
  have h (j : ℕ) := congrArg Prod.fst (fresh_cutoff_translate a x (fun k => config (w k).1)
    (fun k => (w k).2) j)
  unfold cutoffIncrement sampledCutoffRun
  rw [h (i+1),h i]
  dsimp only
  abel

/-- On a common future stream, from any two sparse realizable states, the
probability of even one discrepancy before the shorter horizon is at most
one quarter. Both fresh comparison walks have identical translated increments. -/
theorem sparse_cutoff_pair_retry.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ h₁ : ℝ, h₁ ≤ h₀ → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ n : ℕ, let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ {s z : Space d × Set (Space d)}, SparseCutoffState a (Real.exp (h₁*d)) s →
      SparseCutoffState a (Real.exp (h₁*d)) z → ∀ m ≤ n-1,
        π {w | ∃ i < m, cutoffIncrement a config s w i ≠ cutoffIncrement a config z w i} ≤ 1/4 := by
  obtain ⟨h₀,hpos,hcouple⟩ := sparse_history_cutoff_coupling.{u}
  refine ⟨h₀,hpos,?_⟩
  filter_upwards [hcouple] with d hcoup
  intro hd h₁ hh Ω _ μ _ config hp hc n a Y π hret s z hs hz m hm
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ => μ.prod (uniformDirection d))))
  let G (s : Space d × Set (Space d)) := {w | ∀ i < m, cutoffIncrement a config s w i =
    cutoffIncrement a config (s.1,∅) w i}
  have hbad (st : Space d × Set (Space d)) (h : SparseCutoffState a (Real.exp (h₁*d)) st) :
      π (G st)ᶜ ≤ ENNReal.ofReal (1/8) := by
    have hg : MeasurableSet (G st) := by
      simp only [G, Set.ofPred_forall]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
        measurableSet_eq_fun (cutoffIncrement_measurable a hc h.measurableHistory i)
          (cutoffIncrement_measurable a hc MeasurableSet.empty i)))
    rw [prob_compl_eq_one_sub hg]
    apply (tsub_le_tsub_left (hcoup hd h₁ hh hp hc n hret h m hm) 1).trans
    have h78 : ENNReal.ofReal (7/8 : ℝ) = (7/8 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [← h78, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hsub : {w | ∃ i < m, cutoffIncrement a config s w i ≠ cutoffIncrement a config z w i} ⊆
      (G s)ᶜ ∪ (G z)ᶜ := by
    rintro w ⟨i,hi,hmismatch⟩
    by_contra! h
    have hs' : w ∈ G s := by by_contra h'; exact h (Or.inl h')
    have hz' : w ∈ G z := by by_contra h'; exact h (Or.inr h')
    apply hmismatch
    exact (hs' i hi).trans ((fresh_increment_translate a config _ w i).trans
      ((fresh_increment_translate a config _ w i).symm.trans (hz' i hi).symm))
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add (hbad s hs) (hbad z hz)).trans ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1/8+1/8 : ℝ) = 1/4 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

end Capacity.Paper62
