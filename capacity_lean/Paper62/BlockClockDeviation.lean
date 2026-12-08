import Paper62.BlockEmbedding
import Paper62.BlockExitMoment
import Paper62.ClockDeviation

/-! The accumulated exit-clock estimate on the finite block coupling. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Capacity.Paper62

/-- Page 7: for the embedded b-step blocks and the whole range of moment
orders, the maximum clock error has tail at most exp(-p) at the scale
b sqrt(k) p^(9/2). The record law is the one constructed by
`fresh_blocks_exit_embedding`. -/
theorem fresh_block_clock_deviation_through_base.{u,v} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ {Q : Measure (BrownianTrajectory d)},
      StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      let walk := poissonGreedyLaw μ cfg 0
      ∀ b k : ℕ, 1 ≤ b → 1 ≤ k → b*k ≤ N →
      let ξ := walk.map (fun w => a⁻¹ • w b)
      let η := singleExitRecordLaw ξ Q
      let mean := (∫ w, ‖w b‖^2 ∂walk)/a^2
      ∀ {Z : Type v} [MeasurableSpace Z] {M : Measure Z} {V : Z → Fin k → SphereExitRecord d},
      HasLaw V (Measure.pi (fun _ => η)) M →
      ∀ p : ℝ, 2 ≤ p → 2*Real.log (2*(b*k : ℕ)) ≤ p → 2*p ≤ 100*Real.log (4*N)^2 →
      let K := 1061683200*b*Real.sqrt k*p^4*Real.sqrt p
      M {w | Real.exp 1*K < clockDeviation (fun i => ((V w i).2.1 : ℝ)) mean} ≤ .ofReal (Real.exp (-p)) := by
  obtain ⟨h₀,h₀pos,H⟩ := fresh_block_exit_moment_through_base.{u,0}
  refine ⟨h₀,h₀pos,?_⟩
  intro h₁ h₁p hh α hα hα₁
  filter_upwards [H h₁ h₁p hh α hα hα₁] with d hbound
  intro Ω _ μ cfg hp Q hQ a N walk b k hb hk hN ξ η mean Z _ M V hV p h₂ hlog hup K
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  let : IsProbabilityMeasure walk := hp.greedyLaw_isProbabilityMeasure _
  let X (w : Path d) := a⁻¹ • w b
  have mX : Measurable X := (measurable_pi_apply (X := fun _ : ℕ => Space d) b).const_smul (a⁻¹)
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map mX.aemeasurable
  have mpX : MeasurePreserving X walk ξ := ⟨mX,rfl⟩
  let record (z : Space d × BrownianTrajectory d) := sphereExitRecord ‖z.1‖ z.2
  have mr : Measurable record :=
    (measurable_sphereExitStep.comp (measurable_fst.norm.prodMk measurable_snd)).fst
  let : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map mr.aemeasurable
  let hold (s : SphereExitRecord d) := (s.2.1 : ℝ)
  have mh : Measurable hold := NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd)
  let push := record ∘ Prod.map X (id (α := BrownianTrajectory d))
  have mpush : MeasurePreserving push (walk.prod Q) η :=
    (show MeasurePreserving record (ξ.prod Q) η from ⟨mr,rfl⟩).comp (mpX.prod (MeasurePreserving.id Q))
  have ha : 0 < a := unitVolumeRadius_pos d
  have hnorm (w : Path d) : ‖X w‖ = ‖w b‖/a := by
    simp only [X,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),div_eq_mul_inv,mul_comm]
  let T (z : Path d × BrownianTrajectory d) :=
    (brownianBallExit (fun t (f : BrownianTrajectory d) => f t) (‖z.1 b‖/a) z.2).toReal
  have heq : hold ∘ push = T := by
    funext z
    change (brownianBallExit _ ‖X z.1‖ z.2).toReal = _
    rw [hnorm]
  have hbN := (Nat.le_mul_of_pos_right b hk).trans hN
  obtain ⟨hmean,hLp⟩ := hbound hp hQ b hbN p h₂ hup
  have hav : (∫ s, hold s ∂η) = mean := by
    rw [← mpush.hasLaw.integral_comp mh.aestronglyMeasurable]
    change (∫ z, (hold ∘ push) z ∂walk.prod Q) = mean
    rw [heq]
    exact hmean
  have htime : eLpNorm hold (.ofReal p) η ≤ .ofReal (132710400*b*p^4) := by
    rw [← eLpNorm_comp_measurePreserving mh.aestronglyMeasurable mpush,heq]
    exact hLp
  have hbp : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpp : 0 < p := by linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hmax := iid_clock_deviation_Lp hold mh h₂ (by positivity : 0 ≤ 132710400*b*p^4) htime
    (Nat.mul_pos hb hk) (Nat.le_mul_of_pos_left k hb) hlog
  rw [hav] at hmax
  let D (w : Fin k → SphereExitRecord d) := clockDeviation (fun i => hold (w i)) mean
  have mD : Measurable D := (measurable_clockDeviation mean).comp
    (measurable_pi_lambda _ fun i => mh.comp (measurable_pi_apply i))
  have he : 8*(132710400*(b : ℝ)*p^4)*Real.sqrt k*Real.sqrt p = K := by dsimp [K]; ring
  rw [he] at hmax
  have htail := exp_tail_of_Lp (f := D) mD.aestronglyMeasurable hpp hK hmax
  let S := {w : Fin k → SphereExitRecord d | Real.exp 1*K < D w}
  have mS : MeasurableSet S := measurableSet_lt measurable_const mD
  change M (V ⁻¹' S) ≤ _
  rw [← Measure.map_apply_of_aemeasurable hV.aemeasurable mS,hV.map_eq]
  apply (measure_mono (t := {w | Real.exp 1*K < ‖D w‖}) ?_).trans htail
  intro w hw
  change Real.exp 1*K < D w at hw
  exact hw.trans_le (Real.le_norm_self _)

end Capacity.Paper62
