import Paper62.LargeRadiusRoute
import Paper62.LastExitLevel

/-! The large-monitor application of equation (4.2) at a frozen history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical ENNReal Topology
namespace Capacity.Paper62

theorem large_radius_last_exit_capacity.{u} :
    ∃ B C K h₀ : ℝ, 0 < B ∧ 0 < C ∧ 0 < K ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ h A : ℝ, 0 < h → h ≤ A →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (o x : Space d) (F : Set (Space d)), MeasurableSet F →
      ∀ {R s : ℝ}, Real.exp (A*d) ≤ s → 1000*s ≤ R → 100*R^2 ≤ baseHorizon α d → dist x o ≤ 2.7*R →
      let E := F ∩ ball x (s+3*unitVolumeRadius d+3)
      (∀ v ∈ E, ∀ u : ℝ, 1 ≤ u → ∃ J : Finset (Space d), (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ z ∈ J, ball z 1 ∧
        (J.card:ℝ) ≤ (5000000*Real.sqrt d)^(8*d)*(max (Real.exp (A*d)) (max s (u+2)))^6) →
      let T := ⌊(1/4096)*s^2/d⌋₊
      volume E ≤ ENNReal.ofReal (K*Real.exp (B*d))*(T+1)*ENNReal.ofReal (s^(C/(d:ℝ)))*
        unbufferedEscapeCapacity μ cfg (ball o (4*R)) (ball o R) x s F ⌈40*s^2/d⌉₊ (2*⌈R^2/d⌉₊) := by
  obtain ⟨B,b,Bp,bp,route⟩ := large_radius_route_through_base.{u}
  obtain ⟨c,b',cp,bp',test⟩ := base_last_exit_capacity_bound.{u}
  obtain ⟨C,hC,level⟩ := last_exit_level_choice cp
  let K := Real.exp (2+2*C*(1+B)+2*C*Real.log 2)
  refine ⟨B,2*C,2*K,min b b',Bp,by linarith,by dsimp [K]; positivity,lt_min bp bp',?_⟩
  intro h₁ hp₁ hle α hα hαle h A hh hA
  filter_upwards [route h₁ hp₁ (hle.trans (min_le_left ..)) α hα hαle h A hh hA,
    test h₁ hp₁ (hle.trans (min_le_right ..)) α hα hαle,level Bp.le hα,large_route_scales hh]
    with d route test level scales
  intro Ω _ μ cfg hp o x F mF R s hlo ratio hN center E cover T
  have hlow := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg d))).trans hlo
  have sc := scales hlow ratio hN
  let m := ⌈40*s^2/d⌉₊
  let H := 2*⌈R^2/d⌉₊
  let g := Real.exp (-B*d)
  let k := ⌈C*(1+B+Real.log (2*s)/d)⌉₊
  have hs : 1 ≤ s := (Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg d))).trans hlow
  have one : (1:ℝ) ≤ d := by exact_mod_cast sc.dimension
  have ht : (T:ℝ) ≤ s^2 := by
    apply (Nat.floor_le (by positivity : 0 ≤ (1/4096:ℝ)*s^2/d)).trans
    exact (div_le_self (by positivity) one).trans (by nlinarith [sq_nonneg s])
  obtain ⟨kpos,err,weight⟩ := level hs ht (le_refl g)
  have mE : MeasurableSet E := mF.inter measurableSet_ball
  have bound := test hp (ball o (4*R)) (ball o R) F measurableSet_ball mF x s T m H g k (Real.exp_pos _) kpos sc.horizon err (by
    calc
      ENNReal.ofReal g*volume E = ∫⁻ _ in E, ENNReal.ofReal g := by simp
      _ ≤ _ := setLIntegral_mono' mE fun v hv => route hp o x v F mF hv.1 hlo ratio hN center (mem_ball.mp hv.2).le (cover v hv))
  apply bound.trans
  apply mul_le_mul_left
  have inv : 2/g = 2*Real.exp (B*d) := by dsimp [g]; rw [neg_mul,Real.exp_neg,div_inv_eq_mul]
  calc
    _ ≤ ENNReal.ofReal (2/g)*(T+1)*ENNReal.ofReal (K*s^(2*C/(d:ℝ))) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal weight) _
    _ = _ := by
      rw [inv,ENNReal.ofReal_mul (show 0 ≤ 2*K by dsimp [K]; positivity),
        ENNReal.ofReal_mul (show 0 ≤ K from (Real.exp_pos _).le)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      ring

end Capacity.Paper62
