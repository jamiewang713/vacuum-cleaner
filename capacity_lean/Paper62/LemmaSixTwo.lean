import Paper62.EntranceFromComparisons
import Paper62.EntranceUniformComparison
import Paper62.EntranceSegmentRanges

/-! Lemma 6.2 under the earlier induction hypotheses providing the comparisons through the entrance clock. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal
namespace Capacity.Paper62

/-- Move the proved entrance from coordinates based at the nearest history point back into the
original domain, using the actual original-model path at both starts. -/
private theorem entrance_translation {d b : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0<d) (f z e : Space d) (s : ℝ) (D : Set (Space d)) (sp : 0<s) (unit : ‖e‖=1) (near : dist z f≤1/4)
    (room : ball (f+s • e) (3*s+4) ⊆ D ∩ (cthickening 5 Dᶜ)ᶜ) :
    poissonGreedyLaw μ cfg (z-f) (bufferedSeedEntrance univ (s • e) s b) ≤
      poissonGreedyLaw μ cfg z (bufferedSeedEntrance D (f+s • e) s b) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let Z (x : Space d) := fun w j => x+intervalEndpoint cfg 0 j w
  have mass (x : Space d) (U : Set (Path d)) (mU : MeasurableSet U) :
      P (Z x ⁻¹' U)=poissonGreedyLaw μ cfg x U := (entrance_walk_law hp hc hd x).measure_eq mU
  rw [← mass _ _ (measurableSet_bufferedSeedEntrance ..),← mass _ _ (measurableSet_bufferedSeedEntrance ..)]
  apply measure_mono
  intro w hw
  have dist_eq (j : ℕ) : dist (Z z w j) (f+s • e) = dist (Z (z-f) w j) (s • e) := by
    rw [show Z z w j=f+Z (z-f) w j by dsimp only [Z]; abel,dist_add_left]
  apply bufferedSeedEntrance_of_landings _ _ _ room
  · have start : Z z w 0=z := by change z+0=z; simp
    rw [start]
    have h := dist_triangle z f (f+s • e)
    rw [dist_self_add_right,norm_smul,Real.norm_of_nonneg sp.le,unit,mul_one] at h
    linarith only [h,near]
  · intro j hj
    change dist (Z z w (j+1)) _ < _
    rw [dist_eq]; exact (hw.2 j hj).1
  · change dist (Z z w b) _ < _
    rw [dist_eq]; exact hw.1

/-- The original Poisson walk enters from a fine-grid representative within one quarter of the
history point. The coefficient in the power of s depends only on the fixed diffusion interval.
The induction hypotheses supply the finite and post-base comparisons through the stated clock. -/
theorem lemma_six_two.{u} :
    ∃ q C h₀ : ℝ, 0<q ∧ q≤1 ∧ 0<C ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h K₀ : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ H : ℕ, ∀ s : ℝ, 0<s →
        (d:ℝ)^(-K₀)*Real.exp (α*d) ≤ Real.log s →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (⌈s^2⌉₊≤baseHorizon α d ∨ (baseHorizon α d<H ∧ 2*⌈s^2⌉₊<H ∧
        (∀ j ∈ Finset.Ioc (d^100) (H-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) ∧
        earlierCoreWindows μ cfg (baseHorizon α d) H A (Real.exp (h*d)) ε (ε/(10*(d+1))))) →
      ∀ (f z e : Space d) (D : Set (Space d)), ‖e‖=1 → dist z f≤1/4 →
      ball (f+s • e) (3*s+4) ⊆ D ∩ (cthickening 5 Dᶜ)ᶜ →
      ENNReal.ofReal (Real.exp (-C*(d:ℝ)^4)*s^(-(Real.log (2/q)/Real.log 2))) ≤
        poissonGreedyLaw μ cfg z (bufferedSeedEntrance D (f+s • e) s ⌈s^2⌉₊) := by
  obtain ⟨K,q,C,k1,qp,q1,Cp,entrance⟩ := entrance_of_segment_comparisons.{u}
  obtain ⟨c,L,h₀,cp,Lp,h₀p,comp⟩ := entrance_uniform_comparison.{u}
  refine ⟨q,C,h₀,qp,q1,Cp,h₀p,?_⟩
  intro h₁ h1 bound α A B h K₀ αp sep hA hB hp gap
  filter_upwards [entrance αp cp Lp K₀,comp h₁ h1 bound α A B h αp sep hA hB hp gap,
    entrance_segment_ranges (K:=K) k1 cp Lp,entrance_log_scale αp K₀ 100,eventually_ge_atTop 1]
    with d entrance comp ranges grow hd
  intro H s sp cutoff Ω _ μ _ cfg poisson hc ε available f z e D unit near room
  have huge : (d:ℝ)^100≤s := (grow.trans cutoff).trans (by linarith only [Real.log_le_sub_one_of_pos sp])
  obtain ⟨doubling,terminal⟩ := ranges (μ:=μ) (cfg:=cfg) s huge (comp H ⌈s^2⌉₊ poisson hc available)
  apply (entrance poisson hc s sp cutoff doubling terminal e (z-f) univ unit (by rwa [← dist_eq_norm]) _).trans
    (entrance_translation poisson hc hd f z e s D sp unit near room)
  simp

end Capacity.Paper62

