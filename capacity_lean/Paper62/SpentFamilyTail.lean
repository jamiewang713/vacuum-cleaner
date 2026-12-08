import Paper62.ChildTrialFiltration

/-! Concentration for all selected trials of a fixed family of good spent children.
The remaining input is the single conditional trial of page 24. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {ι : Type*}

theorem spent_family_tail_of_trial {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hc : Measurable cfg) {o : Space d} {R r s₀ δ p : ℝ}
    (G : Finset ι) (b : ι → Space d) (π : ProtectedPolicy d (ball o (4*R)) E) (ν : Measure E) [IsProbabilityMeasure ν]
    {L m H J : ℕ} (gap : 0<m) (long : 0<L) (half : 0<H/2) (pn : 0≤p) (pu : p≤1)
    (hr : 1≤r) (ratio : 1000*r≤R) (central : ∀ i∈G, b i∈ball o (1.2*R))
    (disj : (G : Set ι).PairwiseDisjoint (fun i => ball (b i) r))
    (many : J*(m+L)≤G.card*(⌈r^2*(Real.log r)^3⌉₊-L)) :
    let M := ν.prod μ
    let tr (z : E × Ω) := π.queryTrace z.1 (cfg z.2)
    let Q := ⋃ i∈G, ball (b i) (2*r)
    let U := ball o R
    let W (z : E × Ω) (n : ℕ) := (tr z n).outcome
    let active (z : E × Ω) := childTrialOrigin G b o R r s₀ (tr z)
    let K := ⌈R^2*(Real.log R)^3⌉₊
    (∀ n (A : Set (E × Ω)), MeasurableSet[π.discoveryFiltration hc measurableSet_ball n] A →
      ENNReal.ofReal p*M (A ∩ {z | active z n})≤M (A ∩ {z | active z n} ∩
        {z | countingSuccess (W z) (hitRegion Q) (hitRegion U) m H (H/2) n})) →
    M {z | tr z∉failedLargeBall o R r ∧ ∃ stop, (∀ j<stop, protectedCount (tr z) j U<K) ∧
      ∀ i∈G, (fun j => (tr z j).project (ball (b i) (4*r)))∉failedCoreWindow (b i) r s₀ δ L ∧
        ∃ j<stop, ⌈r^2*(Real.log r)^3⌉₊≤protectedCount (tr z) j (ball (b i) r)} ≤
      ENNReal.ofReal (Real.exp (((K/(H/2)+1:ℕ):ℝ)-p*J/2)) := by
  intro M tr Q U W active K trial
  let f := π.discoveryFiltration hc measurableSet_ball
  have origin (z : E × Ω) (n : ℕ) (h : active z n) : W z n∈hitRegion Q := by
    obtain ⟨_,i,hi,w,core,found⟩ := h
    exact (outcome_mem_hitRegion ..).mpr ⟨w,mem_iUnion₂.mpr ⟨i,hi,core⟩,found⟩
  have mQ : MeasurableSet Q := G.measurableSet_biUnion fun i _ => measurableSet_ball
  have tail := selected_trialSuccessCount_exp_tail M f W (π.measurable_trace_outcome hc measurableSet_ball) active
    (π.childTrialOrigin_adapted hc G b r s₀) (measurableSet_hitRegion mQ) (measurableSet_hitRegion measurableSet_ball)
    origin gap H (H/2) pn pu trial J (K/(H/2)+1)
  apply (measure_mono ?_).trans tail
  rintro z ⟨heavy,stop,budget,children⟩
  have count := spent_child_trial_count G b π z.1 (cfg z.2) gap long hr ratio central disj budget heavy children
  have kept : J≤(keptOpportunities (active z) m stop).card :=
    (Nat.mul_le_mul_right_iff (by omega : 0<m+L)).mp (many.trans count)
  have spent : (occupationBefore (W z) (hitRegion U) stop).card≤K := by
    rw [π.occupationBefore_trace]
    cases stop with
    | zero => simp [protectedCount]
    | succ n => exact (ProtectedPolicy.protectedCount_succ_le (tr z) U n).trans ((budget n (by omega)))
  have bound := selected_success_spend W active (hitRegion Q) (hitRegion U) origin gap H (H/2) J stop z kept
  have small := (Nat.le_div_iff_mul_le half).mpr (show
      trialSuccessCount (selectedTrialFailure W active (hitRegion Q) (hitRegion U) m H (H/2)) J z*(H/2)≤K+H/2 by
    rw [Nat.mul_comm]; exact bound.trans (Nat.add_le_add_right spent _))
  change trialSuccessCount (selectedTrialFailure W active (hitRegion Q) (hitRegion U) m H (H/2)) J z≤K/(H/2)+1
  simpa only [Nat.add_div_right _ half] using small

end Capacity.Paper62

