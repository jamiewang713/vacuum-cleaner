import Paper62.PropositionSixThree
import Paper62.ParentWindowScales

/-! The short-jump clause of Proposition 7.1, on the original parent play. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- On the manuscript's large-ball event, every central query through spend
has a short radius, including the final spending query. -/
theorem ProtectedPolicy.parent_query_radius {d : ℕ} {E : Type*} [MeasurableSpace E] {o : Space d} {R r : ℝ}
    (hd : 25≤d) (π : ProtectedPolicy d (ball o (4*R)) E) (e : E) (cfg : Configuration d)
    (dd : (d:ℝ)^2≤r) (ratio : r≤R/1000) (n : ℕ)
    (center : dist (π.queryTrace e cfg n).center o≤1.5*R)
    (spend : ∀ k<n+1, protectedCount (π.queryTrace e cfg) k (ball o R)<⌈R^2*(Real.log R)^3⌉₊)
    (good : π.queryTrace e cfg ∉ failedLargeBall o R r) : ((π.queryTrace e cfg n).radius:ℝ)<4*r := by
  have rr : r≤R := by linarith only [ratio,dd,sq_nonneg (d:ℝ)]
  apply π.central_query_radius hd e cfg n dd ratio center
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤r^6)).mp
  rw [← π.completed_monitor_mass]
  exact le_of_not_gt fun h => good ⟨n+1,spend,_,center,r,⟨le_rfl,rr⟩,h⟩

/-- Positions, discoveries and jumps in every eligible parent window. -/
def confinedParentWindows {d : ℕ} (o : Space d) (R r : ℝ) (L : ℕ) (tr : ℕ → ProtectedQuery d) : Prop :=
  ∀ u : ℕ, (tr u).center ∈ ball o R →
    (∀ k<u+L, protectedCount tr k (ball o R)<⌈R^2*(Real.log R)^3⌉₊) →
    (∀ j≤L, dist (tr (u+j)).center o≤R+4*r*j ∧ dist (tr (u+j)).center o≤R+R/d) ∧
    ∀ j<L, ∃ w ∈ ball o (2*R), (tr (u+j)).discovery=some w ∧ w=(tr (u+j+1)).center ∧
      dist (tr (u+j)).center w<4*r

theorem ProtectedPolicy.parent_window_confinement {d : ℕ} {E : Type*} [MeasurableSpace E] {o : Space d}
    {R r : ℝ} {L : ℕ} (hd : 25≤d) (π : ProtectedPolicy d (ball o (4*R)) E) (e : E) (cfg : Configuration d)
    (dd : (d:ℝ)^2≤r) (ratio : r≤R/1000) (length : 4*r*L≤R/d)
    (good : π.queryTrace e cfg ∉ failedLargeBall o R r) : confinedParentWindows o R r L (π.queryTrace e cfg) := by
  intro u start spend
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have rp : 0<r := (sq_pos_of_pos (by linarith only [dr] : 0<(d:ℝ))).trans_le dd
  have Rp : 0<R := by linarith only [rp,ratio]
  have rd := div_le_div_of_nonneg_left Rp.le (by norm_num : (0:ℝ)<25) dr
  obtain ⟨centers,step⟩ := π.confined_query_window hd e cfg u L start rp ratio length (fun j hj ct =>
    π.parent_query_radius hd e cfg dd ratio (u+j) (by linarith only [ct,rd,Rp])
      (fun k hk => spend k (by omega)) good)
  refine ⟨centers,?_⟩
  intro j hj
  have next := (centers (j+1) (by omega)).2
  rw [← Nat.add_assoc] at next
  exact ⟨_,mem_ball.mpr (by linarith only [next,rd,Rp]),(step j hj).1,rfl,(step j hj).2⟩

/-- The confinement exception is uniform over strategies and all starts, with the
same probability as Proposition 6.3 and the actual rounded child radius and length. -/
theorem parent_window_confinement_tail.{u,v} :
    ∃ a h₀ : ℝ, 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+a+1))
      let ε := γ/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε δ →
      ∀ (o : Space d) {E : Type v} [MeasurableSpace E] (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E)
        (ν : Measure E) [IsProbabilityMeasure ν],
      (ν.prod μ) {z | ¬confinedParentWindows o R r ⌈(R:ℝ)^ε⌉₊ (π.queryTrace z.1 (cfg z.2))} ≤
        ENNReal.ofReal (Real.exp (-3*(Real.log R)^3)) := by
  obtain ⟨a,h₀,ap,hp,heavy⟩ := proposition_six_three.{u,v}
  refine ⟨a,h₀,ap,hp,?_⟩
  intro h₁ h1 small α A h pos sep hA hpos gap
  filter_upwards [heavy h₁ h1 small α A h pos sep hA hpos gap,parent_window_scales pos ap.le A,
    eventually_ge_atTop 25] with d test scales hd
  intro n beyond R γ ε δ r Ω _ μ _ cfg poisson hc prior windows o E _ π ν _
  obtain ⟨dd,ratio,len,_⟩ := scales n beyond
  apply (measure_mono ?_).trans (test n beyond poisson hc prior windows o π ν).2
  intro z fail
  by_contra good
  apply fail
  exact π.parent_window_confinement hd z.1 (cfg z.2) dd (by linarith only [ratio]) (by
    linarith only [len,Nat.cast_nonneg (α:=ℝ) r]) good

end Capacity.Paper62
