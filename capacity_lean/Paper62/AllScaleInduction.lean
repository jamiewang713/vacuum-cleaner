import Paper62.PropositionSevenOne
import Paper62.InitializedReturn
import Paper62.ProtectedFixedSeed

/-! Closing the simultaneous H1/H2 induction on page 26. A protected
radius r is recovered at the earlier integer index 100 r² exactly. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem all_scale_return_and_windows.{u,v} :
    ∃ A a h₀ : ℝ, 1≤A ∧ 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ h α : ℝ,
      0<h → 6*h<Real.log 1.02 → 0<α → 20*α<h₁ → 6*α<h/4 →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ n : ℕ, d^100≤n → poissonGreedyLaw μ cfg 0 {Y | ‖Y n‖≤(n:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((n:ℝ)^10)⁻¹)) ∧
      ∀ R : ℕ, Real.exp (2*A*d)≤R → ∀ (o : Space d) {E : Type v} [MeasurableSpace E]
        (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E) (ν : Measure E) [IsProbabilityMeasure ν],
        let ε := (1/(10*((d:ℝ)+a+1)))/100
        (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2)∈failedCoreWindow o R (Real.exp (h*d))
          (ε/(10*((d:ℝ)+1))) ⌈(R:ℝ)^ε⌉₊}≤ENNReal.ofReal (Real.exp (-(Real.log R)^2)) := by
  obtain ⟨A,hA,A1,hAp,base⟩ := base_h2.{u,0}
  obtain ⟨a,hP,ap,hPp,parent⟩ := proposition_seven_one.{u,0}
  obtain ⟨hF,hFp,free⟩ := proposition_five_one.{u}
  obtain ⟨hB,hBp,init⟩ := initialized_return_through_nine_base.{u}
  let h₀ := min (min hA hP) (min hF hB)
  refine ⟨A,a,h₀,A1,ap,lt_min (lt_min hAp hPp) (lt_min hFp hBp),?_⟩
  intro h₁ h1 low h α hp gap pos sep tiny
  have left := low.trans (min_le_left (min hA hP) (min hF hB))
  have right := low.trans (min_le_right (min hA hP) (min hF hB))
  have hu : h≤1/4 := by linarith only [gap,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02)]
  have A0 := zero_le_one.trans A1
  filter_upwards [base h₁ h1 (left.trans (min_le_left ..)) h α hp hu pos sep tiny,
    parent h₁ h1 (left.trans (min_le_right ..)) α A h pos sep A0 hp gap,
    free h₁ h1 (right.trans (min_le_left ..)) α A a h 6 pos sep A0 ap.le hp gap (by norm_num),
    init h₁ h1 (right.trans (min_le_right ..)) h α a hp gap pos sep tiny ap.le] with d base parent free init
  intro Ω _ μ _ cfg poisson hc
  let ε := (1/(10*((d:ℝ)+a+1)))/100
  let δ := ε/(10*((d:ℝ)+1))
  let s₀ := Real.exp (h*d)
  let N := baseHorizon α d
  let ret (n : ℕ) := poissonGreedyLaw μ cfg 0 {Y | ‖Y n‖≤(n:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((n:ℝ)^10)⁻¹)
  let win (r : ℕ) := ∀ (o : Space d) (τ : ProtectedPolicy d (ball o (4*(r:ℝ))) Unit),
    ((Measure.dirac ()).prod μ) {z | τ.queryTrace z.1 (cfg z.2)∈failedCoreWindow o r s₀ δ ⌈(r:ℝ)^ε⌉₊}≤ENNReal.ofReal (Real.exp (-(Real.log r)^2))
  let radius (n : ℕ) := ⌊Real.sqrt n/10⌋₊
  have exactRadius (r : ℕ) : radius (100*r^2)=r := by
    dsimp only [radius]; push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤100),Real.sqrt_sq (Nat.cast_nonneg _),show Real.sqrt 100=10 by norm_num]; simp
  have ef : 1/(1000*((d:ℝ)+a+1))=ε := by dsimp only [ε]; field_simp; ring
  have all (T : ℕ) : (d^100≤T → ret T) ∧ (Real.exp (2*A*d)≤radius T → win (radius T)) := by
    induction T using Nat.strong_induction_on with
    | h T ih =>
      by_cases small : T≤N
      · refine ⟨fun low => init poisson hc T low (by change T≤9*N; omega),?_⟩
        intro lower o τ
        have upper : (radius T:ℝ)≤Real.sqrt N/10 := (Nat.floor_le (by positivity : 0≤Real.sqrt (T:ℝ)/10)).trans
          (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr small)) (by norm_num))
        exact base o (radius T) lower upper poisson hc τ (Measure.dirac ()) a ap.le
      have beyond := lt_of_not_ge small
      have old (r : ℕ) (lower : Real.exp (2*A*d)≤r) (idx : 100*r^2<T) : win r := by
        have h := (ih _ idx).2
        rw [exactRadius] at h
        exact h lower
      have prior (j : ℕ) (hj : j∈Finset.Ioc (d^100) (T-1)) : ret j := by
        obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hj
        exact (ih j (by omega)).1 lo.le
      have windows : earlierCoreWindows μ cfg N T A s₀ ε δ := by
        intro n hn stop r lower idx o π ν _
        apply ProtectedPolicy.trace_probability_of_fixed_seeds hc measurableSet_ball _ (measurableSet_failedCoreWindow ..) _ ?_ π ν
        exact old r lower (idx.trans_le stop) o
      have fwin : earlierCoreWindows μ cfg N T A s₀ (1/(1000*((d:ℝ)+a+1))) ((1/(1000*((d:ℝ)+a+1)))/(10*(d+1))) := by
        simpa only [ef] using windows
      refine ⟨fun _ => (free T beyond poisson hc prior fwin).2.2,?_⟩
      intro _ o τ
      exact parent T beyond poisson hc prior windows (fun lower idx => old _ lower idx) o τ (Measure.dirac ())
  refine ⟨fun n => (all n).1,?_⟩
  intro R lower o E _ π ν _
  have winR := (all (100*R^2)).2
  rw [exactRadius] at winR
  exact ProtectedPolicy.trace_probability_of_fixed_seeds hc measurableSet_ball _ (measurableSet_failedCoreWindow ..) _ (winR lower o) π ν

end Capacity.Paper62

