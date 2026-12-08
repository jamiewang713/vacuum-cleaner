import Paper62.LastExitTest
import Paper62.BaseOverlapBound

/-! The stopped-history volume test (4.2), integrating the route
probability over its initial points as in the uniform-start test. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem last_exit_capacity_bound (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (D : Set (Space d)) {U A : Set (Space d)} (mU : MeasurableSet U) (mA : MeasurableSet A)
    (x : Space d) (s : ℝ) (T m H : ℕ) {g k : ℝ} (hg : 0 < g) :
    let E := A ∩ ball x (s+3*unitVolumeRadius d+3)
    let Q := ball x (2*s)
    let law := poissonGreedyLaw μ cfg
    ENNReal.ofReal g * volume E ≤ ∫⁻ z in E, law z (lastExitRoute D U Q A T m H) →
    (∀ z ∈ E, law z {v | ∃ t ≤ T, 2*k < cutOverlap v t (T+H)} ≤ ENNReal.ofReal (g/2)) →
    volume E ≤ ENNReal.ofReal (2/g) * (T+1) * ENNReal.ofReal (Real.exp (2*k)) *
      unbufferedEscapeCapacity μ cfg D U x s A m H := by
  intro E Q law route overlap
  let B := capacityEscapeEvent D U Q A m H
  let Z := A ∩ Q
  let C t := lastCutEvent Z B t H (2*k)
  let I := Finset.range (T+1)
  let p := ENNReal.ofReal (g/2)
  let M := ENNReal.ofReal (Real.exp (2*k))
  have mE : MeasurableSet E := mA.inter measurableSet_ball
  have mZ : MeasurableSet Z := mA.inter measurableSet_ball
  have mB : MeasurableSet B := measurableSet_capacityEscapeEvent D mU measurableSet_ball mA m H
  have mC t : MeasurableSet (C t) := (mZ.preimage (measurable_pi_apply t)).inter
    ((mB.preimage (measurable_pi_lambda _ (fun i => measurable_pi_apply (t+i)))).inter
      (measurableSet_le (measurable_cutOverlap t (t+H)) measurable_const))
  have frozen (v : Path d) (i : ℕ) (hi : i ≤ H) : freezePath H v i = v i := by simp [freezePath,min_eq_left hi]
  have inv (v : Path d) : freezePath H v ∈ B ↔ v ∈ B :=
    ⟨escape_event_of_prefix (fun i hi => (frozen v i hi).symm),escape_event_of_prefix (frozen v)⟩
  let cap := unbufferedEscapeCapacity μ cfg D U x s A m H
  have each (t : ℕ) : (∫⁻ z in E, law z (C t)) ≤ M*cap := by
    let f := Z.indicator (fun z => law z B)
    have mf : Measurable f := (measurable_fresh_event hp mB).indicator mZ
    have h := lintegral_mono (μ := volume.restrict E) (fun z => last_cut_likelihood_bound hp hd z t H (2*k) mZ mB inv)
    change _ ≤ ∫⁻ z in E, M * ∫⁻ v, f (v t) ∂law z at h
    rw [lintegral_const_mul' M _ ENNReal.ofReal_ne_top] at h
    apply h.trans
    have htip := integrated_tip_le hp E t mf
    rw [show (∫⁻ z, f z) = cap from lintegral_indicator mZ _] at htip
    exact mul_le_mul_right htip M
  have upper (z) (hz : z ∈ E) : law z (lastExitRoute D U Q A T m H) ≤ p + ∑ t ∈ I, law z (C t) :=
    ((measure_mono (lastExitRoute_cover D U Q A T m H (2*k))).trans (measure_union_le ..)).trans
      (add_le_add (overlap z hz) (measure_biUnion_finset_le ..))
  have h := route.trans (setLIntegral_mono' mE upper)
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
    lintegral_finsetSum I (fun t _ => measurable_fresh_event hp (mC t))] at h
  have sum := Finset.sum_le_sum (s := I) fun t _ => each t
  rw [Finset.sum_const,nsmul_eq_mul,show I.card = T+1 from Finset.card_range _] at sum
  have eq : p+p = ENNReal.ofReal g := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ g/2) (by positivity : 0 ≤ g/2)]; congr 1; ring
  rw [← eq,add_mul] at h
  have finite : volume E ≠ ∞ := (isBounded_ball.subset (inter_subset_right (s := A))).measure_lt_top.ne
  have mass := ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite) (h.trans (add_le_add le_rfl sum))
  have cancel : ENNReal.ofReal (2/g)*p = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/g),show 2/g*(g/2)=1 by field_simp]
    simp
  calc
    volume E = ENNReal.ofReal (2/g)*(p*volume E) := by rw [← mul_assoc,cancel,one_mul]
    _ ≤ _ := (mul_le_mul_right mass _).trans_eq (by push_cast; ring)

/-- Equation (4.2) with the overlap probability supplied by (4.1).
The route lower bound refers to the joint test with uniform initial
point in the tested region, expressed without dividing by its volume. -/
theorem base_last_exit_capacity_bound.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in Filter.atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (D U A : Set (Space d)), MeasurableSet U → MeasurableSet A →
      ∀ (x : Space d) (s : ℝ) (T m H : ℕ) (g k : ℝ), 0 < g → 1 ≤ k → T+H ≤ baseHorizon α d →
      let N := baseHorizon α d
      let E := A ∩ ball x (s+3*unitVolumeRadius d+3)
      Real.exp (-(Real.log (4*N))^8)+(T+1)*Real.exp (-c*d*k) ≤ g/2 →
      ENNReal.ofReal g * volume E ≤ ∫⁻ z in E, poissonGreedyLaw μ cfg z
        (lastExitRoute D U (ball x (2*s)) A T m H) →
      volume E ≤ ENNReal.ofReal (2/g)*(T+1)*ENNReal.ofReal (Real.exp (2*k))*
        unbufferedEscapeCapacity μ cfg D U x s A m H := by
  obtain ⟨c,h₀,hc,hh,tail⟩ := base_overlap_bound.{u}
  refine ⟨c,h₀,hc,hh,?_⟩
  intro h₁ hp hh₁ α hα ha
  filter_upwards [tail h₁ hp hh₁ α hα ha,Filter.eventually_ge_atTop 1] with d htail hd
  intro Ω _ μ cfg hμ D U A mU mA x s T m H g k hg hk hS N E small route
  exact last_exit_capacity_bound hμ hd D mU mA x s T m H hg route (fun z _ =>
    (htail hμ z T (T+H) hS k hk).trans (ENNReal.ofReal_le_ofReal small))

end Capacity.Paper62
