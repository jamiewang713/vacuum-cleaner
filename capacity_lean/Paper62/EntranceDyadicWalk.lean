import Paper62.EntranceComparisonLaw
import Paper62.EntranceDoublingStep
import Paper62.EntranceDoublingBudget

/-! Iteration of the entrance trials on the original Poisson proposal stream. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace Capacity.Paper62

theorem entrance_dyadic_walk.{u} :
    ∃ K₀ q : ℝ, 1≤K₀ ∧ 0<q ∧ q≤1 ∧ ∀ {K : ℝ}, K₀≤K → ∀ {c C p : ℝ}, 0<c → 0<C → 0<p →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      ∀ (e z : Space d) (s : ℝ) (m : ℕ), ‖e‖=1 →
      let a : ℕ → ℕ := fun i => 2^i*d^20
      let n : ℕ → ℕ := fun i => 1+(a i)^2
      100*(K*Real.sqrt d)^2*(a m:ℝ) ≤ s →
      p/(d:ℝ)^40 ≤ (poissonGreedyLaw μ cfg z).real (entranceDepthAt e s K (a 0) (n 0)) →
      (∀ i < m, entranceComparison μ cfg (n i) (3*(a i)^2) ((a i:ℝ)/100)
        (C*Real.exp (-c*(Real.log (a i))^2))) →
      p/(d:ℝ)^40*(q/2)^m ≤ (poissonGreedyLaw μ cfg z).real (entranceDepthAt e s K (a m) (n m)) := by
  obtain ⟨K₀,q,k1,qp,q1,step⟩ := entrance_doubling_step.{u}
  refine ⟨K₀,q,k1,qp,q1,?_⟩
  intro K hK c C p cp Cp pp
  filter_upwards [entrance_doubling_budget cp Cp pp qp,eventually_ge_atTop 100] with d budget dim
  intro Ω _ μ _ cfg hp hc e z s m unit a n room init cmp
  have hd : 0<d := by omega
  let law := poissonGreedyLaw μ cfg z
  let Z := fun w j => z+intervalEndpoint cfg 0 j w
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let X := fun i => law.real (entranceDepthAt e s K (a i) (n i))
  let err := fun i => C*Real.exp (-c*(Real.log (a i))^2)
  have model := entrance_walk_law hp hc hd z
  have act (r : ℝ) (t : ℕ) : P.real (Z ⁻¹' entranceDepthAt e s K r t) = law.real (entranceDepthAt e s K r t) :=
    congrArg ENNReal.toReal (model.measure_eq (measurableSet_entranceDepthAt e s K r t))
  apply entrance_doubling_recurrence qp.le X err m init _ _ m le_rfl
  · intro i hi
    have large : 100 ≤ a i := by
      change 100≤2^i*d^20
      exact dim.trans ((Nat.le_self_pow (by decide) d).trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) i)))
    have order : a i≤a m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi.le)
    have rr := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr order : (a i:ℝ)≤a m)
      (show 0≤100*(K*Real.sqrt d)^2 by positivity)).trans room
    obtain ⟨σ,band,M,prob,stream,br,ind,tail⟩ := cmp i hi
    have cost : M.real {w | ∃ j ≤ 3*(a i)^2, (a i:ℝ)/100 < dist (Z w.1 (n i+j)-Z w.1 (n i)) (σ • w.2 j)} ≤ err i := by
      simpa only [Z,add_sub_add_left_eq_sub] using tail
    have one := step hK hd hc e z unit (a i) s large rr band stream br ind (err i) cost
    have next : a (i+1)=2*a i := by dsimp only [a]; rw [pow_succ]; ring
    have clock : 1+(a i)^2+3*(a i)^2=n (i+1) := by dsimp only [n]; rw [next]; ring
    change q*P.real (Z ⁻¹' entranceDepthAt e s K (a i) (1+(a i)^2))-err i ≤
      P.real (Z ⁻¹' entranceDepthAt e s K (2*(a i:ℝ)) (1+(a i)^2+3*(a i)^2)) at one
    rw [act,act,clock,show 2*(a i:ℝ)=(a (i+1):ℝ) by exact_mod_cast next.symm] at one
    exact one
  · intro i _
    have h := budget i
    change C*Real.exp (-c*(Real.log ((2:ℝ)^i*(d:ℝ)^20))^2) ≤ p/((d:ℝ)^20)^2*(q/2)^(i+1) at h
    change C*Real.exp (-c*(Real.log (a i))^2) ≤ _
    dsimp only [a]; push_cast
    rwa [← pow_mul] at h

end Capacity.Paper62

