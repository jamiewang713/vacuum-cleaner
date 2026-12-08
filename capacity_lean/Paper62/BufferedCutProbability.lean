import Paper62.LastExitCapacity
import Paper62.EscapeCapacity

/-! The probability inequality at a deterministic pair of cuts in Proposition 6.1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal
namespace Capacity.Paper62

theorem buffered_cut_probability {d : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {cfg : Ω → Configuration d} {P : Measure X} {V Z : X → Path d}
    {v z : Space d} (walk : HasLaw V (poissonGreedyLaw μ cfg v) P)
    (seed : HasLaw Z (poissonGreedyLaw μ cfg z) P) {t b : ℕ}
    (left : IndepFun (fun w => V w t) Z P) (right : IndepFun V (fun w => freezePath b (Z w)) P)
    {D U Q A cell : Set (Space d)} (mU : MeasurableSet U) (mc : MeasurableSet cell)
    {G I : Set (Path d)} (mG : MeasurableSet G) (mI : MeasurableSet I)
    (frozen : ∀ y, freezePath b y ∈ I ↔ y ∈ I) {m H : ℕ} {p δ : ℝ≥0∞}
    (entrance : p ≤ poissonGreedyLaw μ cfg z I) {bad : Set X} (failure : P bad ≤ δ)
    (success : ∀ᵐ w ∂P, V w ∈ G → Z w ∈ I → w ∉ bad → V w t ∈ cell ∧ Z w ∈ bufferedEscapeEvent D U Q A m H) :
    p*poissonGreedyLaw μ cfg v G ≤ poissonGreedyLaw μ cfg v {y | y t ∈ cell}*
      bufferedEscapeProbability μ cfg D U Q A m H z+δ := by
  let B := bufferedEscapeEvent D U Q A m H
  have mB : MeasurableSet B := measurableSet_bufferedEscapeEvent D mU Q A m H
  have marginal {F : X → Path d} {ν : Measure (Path d)} (h : HasLaw F ν P) {S : Set (Path d)} (mS : MeasurableSet S) :
      P (F ⁻¹' S) = ν S := (Measure.map_apply_of_aemeasurable h.aemeasurable mS).symm.trans (congrArg (fun m : Measure (Path d) => m S) h.map_eq)
  have eq : (fun w => freezePath b (Z w)) ⁻¹' I = Z ⁻¹' I := by ext w; exact frozen (Z w)
  have pair := right.measure_inter_preimage_eq_mul G I mG mI
  rw [eq,marginal walk mG,marginal seed mI] at pair
  have both := left.measure_inter_preimage_eq_mul cell B mc mB
  change P (((fun w => V w t) ⁻¹' cell) ∩ Z ⁻¹' B) =
    P (V ⁻¹' {y | y t ∈ cell})*P (Z ⁻¹' B) at both
  rw [marginal walk (S:={y | y t ∈ cell}) (mc.preimage (measurable_pi_apply t)),marginal seed mB] at both
  have sub : ∀ᵐ w ∂P, w ∈ (V ⁻¹' G) ∩ (Z ⁻¹' I) → w ∈ (((fun w => V w t) ⁻¹' cell) ∩ Z ⁻¹' B) ∪ bad := by
    filter_upwards [success] with w good
    rintro ⟨hV,hZ⟩
    by_cases h : w ∈ bad
    · exact Or.inr h
    · exact Or.inl (good hV hZ h)
  calc
    _ ≤ poissonGreedyLaw μ cfg v G*poissonGreedyLaw μ cfg z I := by rw [mul_comm p]; gcongr
    _ = _ := pair.symm
    _ ≤ _ := (measure_mono_ae sub).trans ((measure_union_le ..).trans (add_le_add both.le failure))

end Capacity.Paper62
