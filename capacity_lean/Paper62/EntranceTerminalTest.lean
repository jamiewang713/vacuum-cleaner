import Paper62.EntranceTerminalTube
import Paper62.BrownianTrajectory

/-! Terminal Brownian confinement integrated over the random endpoint of a successful prefix. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Capacity.Paper62

/-- The line followed after the cut may depend measurably on the saved prefix. The entire
test Brownian trajectory is independent of that prefix, as in the entrance comparisons. -/
theorem entrance_terminal_test {κ : ℝ} (width : 0<κ) :
    ∃ C : ℝ, 0<C ∧ ∀ {d : ℕ}, 0<d → ∀ {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
      {P : Measure Ω} [IsProbabilityMeasure P] {past : Ω → H}, Measurable past →
      ∀ {B : Ω → BrownianTrajectory d}, Measurable B → StandardBrownianMotion (fun t w => B w t) P →
      IndepFun past B P → ∀ {A : Set H}, MeasurableSet A → ∀ v : H → Space d, Measurable v →
      ∀ T : ℕ, 0<T → (∀ h ∈ A, ‖v h‖ ≤ 2*Real.sqrt T) → ∀ {σ : ℝ}, σ ∈ Icc 0.1 0.4 →
      ENNReal.ofReal (Real.exp (-C*(d:ℝ)^4))*P (past ⁻¹' A) ≤
        P {w | past w ∈ A ∧ ∀ j : ℕ, j ≤ T →
          ‖σ • B w j-((j:ℝ)/T) • v (past w)‖ ≤ κ*Real.sqrt T/d} := by
  obtain ⟨C,cp,trial⟩ := entrance_terminal_tube.{0} width (show (0:ℝ)≤2 by norm_num)
  refine ⟨C,cp,?_⟩
  intro d hd Ω H _ _ P _ X mX B mB br ind A mA v mv T Tp reach σ band
  let G := {z : H × BrownianTrajectory d | z.1 ∈ A ∧ ∀ j : ℕ, j≤T →
    ‖σ • z.2 j-((j:ℝ)/T) • v z.1‖ ≤ κ*Real.sqrt T/d}
  have mG : MeasurableSet G := by
    unfold G; simp only [ofPred_and,ofPred_forall]
    exact (mA.preimage measurable_fst).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le ((((measurable_trajectory_eval (d:=d) j).comp measurable_snd).const_smul σ).sub
        ((mv.comp measurable_fst).const_smul ((j:ℝ)/T))).norm measurable_const)
  let p := ENNReal.ofReal (Real.exp (-C*(d:ℝ)^4))
  have mbr : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) (P.map B) :=
    standardBrownian_trajectory_law br (fun w => (B w).continuous)
  have : IsProbabilityMeasure (P.map B) := Measure.isProbabilityMeasure_map mB.aemeasurable
  have sectionBound (x : H) : A.indicator (fun _ => p) x ≤ (P.map B) ((fun f => (x,f)) ⁻¹' G) := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have h := trial hd mbr (fun f => f.continuous) (T:ℝ≥0) (Nat.cast_pos.mpr Tp) band (v x) (reach x hx)
      apply le_trans (ENNReal.ofReal_le_ofReal h) _
      rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      apply measure_mono
      intro f good
      exact ⟨hx,fun j hj => good j (Nat.cast_le.mpr hj)⟩
    · rw [indicator_of_notMem hx]; exact zero_le
  change p*P (X ⁻¹' A) ≤ P ((fun w => (X w,B w)) ⁻¹' G)
  rw [← Measure.map_apply (mX.prodMk mB) mG,ind.map_prod_eq_prod_map_map mX.aemeasurable mB.aemeasurable,
    Measure.prod_apply mG,← Measure.map_apply mX mA,← lintegral_indicator_const mA p]
  exact lintegral_mono sectionBound

end Capacity.Paper62

