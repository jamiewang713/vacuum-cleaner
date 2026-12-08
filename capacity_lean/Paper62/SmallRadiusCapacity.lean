import Paper62.SmallRadiusRoute
import Paper62.LastExitLevel

/-! Equation (4.2) for the small monitors at a localized frozen history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical ENNReal Topology
namespace Capacity.Paper62

/-- Uniformly over the small monitors, a frozen history's local volume is
bounded by its unbuffered escape capacity with cost of order
(T+1) times s raised to an absolute constant divided by d. -/
theorem small_radius_last_exit_capacity.{u} :
    ∃ C K h₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ h A : ℝ, 0 < h → h ≤ A →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (o x : Space d) (F : Set (Space d)), MeasurableSet F →
      ∀ {R s : ℝ}, Real.exp (2*A*d) ≤ R → 100*R^2 ≤ baseHorizon α d →
      Real.exp (h*d) ≤ s → s ≤ 2*Real.exp (A*d) → dist x o ≤ R+4*(R/d) →
      let E := F ∩ ball x (s+3*unitVolumeRadius d+3)
      (∀ v ∈ E, ∀ u : ℝ, 1 ≤ u → ∃ J : Finset (Space d), (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ z ∈ J, ball z 1 ∧
        (J.card:ℝ) ≤ (5000000*Real.sqrt d)^(8*d)*(max (Real.exp (A*d)) (max s (u+2)))^6) →
      let T := ⌊(1/4096)*s^2/d⌋₊
      volume E ≤ ENNReal.ofReal K*(T+1)*ENNReal.ofReal (s^(C/(d:ℝ)))*
        unbufferedEscapeCapacity μ cfg (ball o (4*R)) (ball o R) x s F ⌈40*s^2⌉₊ (2*⌈(R/d)^2⌉₊) := by
  obtain ⟨g,b,gp,bp,route⟩ := small_radius_route_through_base.{u}
  obtain ⟨c,b',cp,bp',test⟩ := base_last_exit_capacity_bound.{u}
  obtain ⟨C,hC,level⟩ := last_exit_level_choice cp
  let B := Real.exp (2+2*C*(1+1)+2*C*Real.log 2)
  refine ⟨2*C,(2/g)*B,min b b',by linarith,by dsimp [B]; positivity,lt_min bp bp',?_⟩
  intro h₁ hp₁ hle α hα hαle h A hh hA
  have decay := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (gt_mem_nhds gp)
  filter_upwards [route h₁ hp₁ (hle.trans (min_le_left ..)) α hα hαle h A hh hA,
    test h₁ hp₁ (hle.trans (min_le_right ..)) α hα hαle,level (show (0:ℝ) ≤ 1 by norm_num) hα,
    small_route_scales hh hA,decay] with d route test level scales decay
  intro Ω _ μ cfg hp o x F mF R s hR hN hlo hhi center E cover T
  have sc := scales hR hN hlo hhi
  let m := ⌈40*s^2⌉₊
  let H := 2*⌈(R/d)^2⌉₊
  let k := ⌈C*(1+1+Real.log (2*s)/d)⌉₊
  have hs : 1 ≤ s := (Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg d))).trans hlo
  have one : (1:ℝ) ≤ d := by exact_mod_cast sc.dimension
  have ht : (T:ℝ) ≤ s^2 := by
    apply (Nat.floor_le (by positivity : 0 ≤ (1/4096:ℝ)*s^2/d)).trans
    exact (div_le_self (by positivity) one).trans (by nlinarith [sq_nonneg s])
  change Real.exp (-(d:ℝ)) < g at decay
  obtain ⟨kpos,err,weight⟩ := level hs ht (by simpa only [neg_one_mul] using decay.le : Real.exp (-1*(d:ℝ)) ≤ g)
  have mE : MeasurableSet E := mF.inter measurableSet_ball
  have bound := test hp (ball o (4*R)) (ball o R) F measurableSet_ball mF x s T m H g k gp kpos sc.horizon err (by
    calc
      ENNReal.ofReal g*volume E = ∫⁻ _ in E, ENNReal.ofReal g := by simp
      _ ≤ _ := setLIntegral_mono' mE fun v hv => route hp o x v F mF hv.1 hR hN hlo hhi center (mem_ball.mp hv.2).le (cover v hv))
  apply bound.trans
  apply mul_le_mul_left
  calc
    _ ≤ ENNReal.ofReal (2/g)*(T+1)*ENNReal.ofReal (B*s^(2*C/(d:ℝ))) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal weight) _
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2/g),ENNReal.ofReal_mul (Real.exp_pos _).le]; ring

end Capacity.Paper62
