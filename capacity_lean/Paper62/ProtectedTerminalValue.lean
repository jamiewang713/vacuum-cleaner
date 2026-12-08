import Paper62.ProtectedCutoffValue

/-! The value of the last local query, at a fixed center and past.
The terminal event can test the landing point on a hit and the recorded
radius on a miss. The supremum is over the feasible preselected cutoffs. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}

/-- A last-query acceptance event. At a fixed center every test of the
completed query record has this form. -/
def acceptsLastQuery (A : Set (Space d)) (H : Set ℝ) (l : ℝ≥0) : Set (QueryOutcome d) :=
  {o | match o with | .inl w => w ∈ A | .inr _ => (l : ℝ) ∈ H}

def cutoffAcceptance (U : Set (Space d)) (c : Space d) (H : Set ℝ) (r : ℝ) : ℝ :=
  H.indicator (fun t => Real.exp (-volume.real (U ∩ closedBall c t))) r

/-- The mass of accepted discoveries is exactly the winning-radius
measure up through the cutoff. In particular radius zero costs no mass. -/
theorem protected_hit_radius_mass (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    {U A : Set (Space d)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    (c : Space d) (L : ℝ≥0) :
    μ {ω | ∃ w ∈ A, protectedSearch U c L (cfg ω) = Sum.inl w} =
      winningRadiusMeasure U c (A.indicator (fun _ => 1)) (Ioc 0 L) := by
  let ν := winningRadiusMeasure U c (A.indicator (fun _ => 1))
  let : NullSingletonClass ν := winningRadiusMeasure_null_singletons hd _ _ _
  change _ = ν (Ioc 0 L)
  rw [measure_congr (Ioc_ae_eq_Icc (μ := ν)),winningRadiusMeasure_apply _ _ _ measurableSet_Icc,
    protectedSearch_hit_density hp hd hU hA]
  have hpre : (dist c) ⁻¹' Icc 0 (L:ℝ) = closedBall c L := by
    ext w
    simp [mem_closedBall,dist_comm w c,dist_nonneg]
  rw [hpre]
  let f (w : Space d) := ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U)))
  have heq (w : Space d) :
      ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U)) *
        A.indicator (fun _ => (1:ℝ)) w) = A.indicator f w := by
    by_cases hw : w ∈ A <;> simp [hw,f]
  simp_rw [heq]
  rw [lintegral_indicator hA,Measure.restrict_restrict hA,inter_assoc]

theorem last_query_acceptance_probability (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) {U A : Set (Space d)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    (c : Space d) (H : Set ℝ) (L : ℝ≥0) :
    μ.real {ω | protectedSearch U c L (cfg ω) ∈ acceptsLastQuery A H L} =
      cutoffAcceptance U c H L +
        (winningRadiusMeasure U c (A.indicator (fun _ => 1))).real (Ioc 0 L) := by
  let := hp.isProbabilityMeasure
  let O (ω : Ω) := protectedSearch U c L (cfg ω)
  let win := {ω | ∃ w ∈ A, O ω = Sum.inl w}
  let miss := {ω | O ω = Sum.inr ()}
  have mo : Measurable O := measurable_protectedSearch (U := fun _ => U) hc
    (hU.preimage measurable_snd) measurable_const measurable_const
  have mm : MeasurableSet miss := by
    have heq : miss = O ⁻¹' range Sum.inr := by ext w; cases h : O w <;> simp [miss,h]
    rw [heq]
    exact measurableSet_range_inr.preimage mo
  have hdj : Disjoint win miss := Set.disjoint_left.mpr (by
    rintro w ⟨z,_,hz⟩ hm
    have h : (Sum.inl z : QueryOutcome d) = Sum.inr () := hz.symm.trans hm
    cases h)
  have hw : μ.real win = (winningRadiusMeasure U c (A.indicator (fun _ => 1))).real (Ioc 0 L) :=
    congrArg ENNReal.toReal (protected_hit_radius_mass hp hd hU hA c L)
  by_cases hl : (L:ℝ) ∈ H
  · have he : {ω | O ω ∈ acceptsLastQuery A H L} = win ∪ miss := by
      ext w
      cases h : O w <;> simp [acceptsLastQuery,win,miss,h,hl]
    change μ.real {ω | O ω ∈ acceptsLastQuery A H L} = _
    rw [he,measureReal_union hdj mm,hw,add_comm]
    congr 1
    simpa only [Measure.real,miss,O,cutoffAcceptance,indicator_of_mem hl,ENNReal.toReal_ofReal (Real.exp_pos _).le]
      using congrArg ENNReal.toReal (protectedSearch_no_hit hp hU c L)
  · have he : {ω | O ω ∈ acceptsLastQuery A H L} = win := by
      ext w
      cases h : O w <;> simp [acceptsLastQuery,win,h,hl]
    change μ.real {ω | O ω ∈ acceptsLastQuery A H L} = _
    simpa only [he,cutoffAcceptance,indicator_of_notMem hl,zero_add] using hw

/-- Optimizing the analytic last-query value at radius zero gives the
supremum of the probabilities in the actual single-region Poisson game
with this center and this set of feasible cutoff radii. -/
theorem last_query_cutoff_supremum (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) {U A : Set (Space d)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    (c : Space d) (H : Set ℝ) (K : Set ℝ) (hK : K ⊆ Ici 0) :
    ongoingCutoffValue K (cutoffAcceptance U c H)
      (winningRadiusMeasure U c (A.indicator (fun _ => 1))) 0 =
      sSup ((fun l : ℝ≥0 => μ.real {ω | protectedSearch U c l (cfg ω) ∈ acceptsLastQuery A H l}) ''
        {l : ℝ≥0 | (l : ℝ) ∈ K}) := by
  unfold ongoingCutoffValue
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨⟨r,hr.2⟩,hr.1,last_query_acceptance_probability hp hc hd hU hA c H ⟨r,hr.2⟩⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨l,⟨hl,hK hl⟩,(last_query_acceptance_probability hp hc hd hU hA c H l).symm⟩

end Capacity.Paper62
