import Paper62.InductionVariance
import Paper62.InductionBlockBudget
import Paper62.MaximalBlockTree
import Paper62.BaseMaximalJoin

/-! Equation (5.2) on the ordinary Poisson greedy path. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

/-- At every n above the base horizon, the maximum through the paper's dyadic
block length has the logarithmic-square tail in (5.2). -/
theorem induction_maximal_block.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      let b : ℕ := 2^⌊(3/4)*(Real.log n/Real.log 2)⌋₊
      poissonGreedyLaw μ cfg 0 (pathExcursion b (100*(d:ℝ)^2*Real.sqrt b*Real.log (2*(n:ℝ))^3)) ≤
        ENNReal.ofReal (100*Real.exp (-(Real.log n)^2/16000)) := by
  obtain ⟨c,H,_,hH,mom⟩ := induction_variance_estimates.{u}
  obtain ⟨H',hp',base⟩ := base_maximal_join.{u}
  refine ⟨min H H',lt_min hH hp',?_⟩
  intro h₁ hp₁ small α A B h hα sep hA hB hh gap
  filter_upwards [mom h₁ hp₁ (small.trans (min_le_left ..)) α A B h hα sep hA hB hh gap,
    base h₁ hp₁ (small.trans (min_le_right ..)) α hα sep,induction_maximal_join_tail.{u} hα hA hB hh gap,
    free_window_log_size hα (10^9) (by positivity),eventually_ge_atTop 1] with d variance baseJoin upperJoin size hd
  intro n hn Ω _ μ _ cfg hp hc ε prior windows b
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let x := Real.log n
  let z := Real.log (2*(n:ℝ))
  let e := ⌊(3/4)*(x/Real.log 2)⌋₊
  let l := ⌊(1/16)*(x/Real.log 2)⌋₊
  let leaf : ℕ := 2^l
  let k := e-l
  let K : ℕ := 2^k
  let E := Real.exp (-x^2/8000)
  let η := ENNReal.ofReal (9*E)
  have big : 10^12*((d:ℝ)+1) ≤ x := by
    have bound := size n hn
    change _ ≤ x at bound
    nlinarith only [bound,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨leExp,bn,levels,logleaf,leafSq,upperScale,baseScale,leafBig⟩ := induction_block_scales hd big
  change (b:ℕ) ≤ n at bn
  change (e:ℝ) ≤ 2*x at levels
  change (l:ℕ) ≤ e at leExp
  change 0.05*x ≤ Real.log leaf at logleaf
  have blocks : K*leaf = b := by
    change 2^(e-l)*2^l = 2^e
    rw [← pow_add,Nat.sub_add_cancel leExp]
  have leafPos : 0 < leaf := Nat.two_pow_pos _
  have Kpos : 0 < K := Nat.two_pow_pos _
  have lb : leaf ≤ b := blocks ▸ Nat.le_mul_of_pos_left _ Kpos
  have Kb : K ≤ b := blocks ▸ Nat.le_mul_of_pos_right _ leafPos
  have np : 0<n := (leafPos.trans_le lb).trans_le bn
  have xlo : 10^12 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have xp : 0 ≤ x := by linarith
  have logz : z = Real.log 2+x := Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr np.ne')
  have xz : x ≤ z := by rw [logz]; linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have zp : 1 ≤ z := by linarith
  have z₂ : 2 ≤ z^2 := by nlinarith only [xz,xlo,sq_nonneg (z-1)]
  have er : 0 ≤ ε := by dsimp [ε]; positivity
  have smallExp : 2*ε ≤ 1/500 := by
    dsimp [ε]; rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have node (u a t : ℕ) (lo : leaf ≤ a+t) (hi : a+t ≤ K*leaf) :
      P {w | Real.sqrt leaf < ‖intervalJoin cfg u a t w‖} ≤ η := by
    let m := a+t
    have mn : m ≤ n := by rw [blocks] at hi; exact hi.trans bn
    have mp : 0 < m := leafPos.trans_le lo
    have ml : 0.05*x ≤ Real.log m := logleaf.trans (Real.log_le_log (Nat.cast_pos.mpr leafPos) (Nat.cast_le.mpr lo))
    have ml₂ : 0.05*x ≤ Real.log (2*(m:ℝ)) := ml.trans (Real.log_le_log (Nat.cast_pos.mpr mp) (by linarith [Nat.cast_nonneg (α:=ℝ) m]))
    have en (y : ℝ) (hy : 0.05*x ≤ y) : Real.exp (-y^2/20) ≤ E := by
      apply Real.exp_le_exp.mpr
      nlinarith only [pow_le_pow_left₀ (show 0 ≤ 0.05*x by positivity) hy 2]
    by_cases above : baseHorizon α d < m
    · have earlier (j : ℕ) (hj : j ∈ Finset.Ioc (d^100) (min t (m-1))) :=
        prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by have := (Finset.mem_Ioc.mp hj).2; omega⟩)
      have htail := upperJoin u a t above hp hc earlier (windows m above mn)
      have mag : (m:ℝ)^(2*ε) ≤ Real.sqrt leaf := (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr mn) (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast np) smallExp).trans upperScale)
      apply (measure_mono (show {w | Real.sqrt leaf < ‖intervalJoin cfg u a t w‖} ⊆
        {w | ∃ j ≤ t, (m:ℝ)^(2*ε) < ‖intervalJoin cfg u a j w‖} from fun w bad => ⟨t,le_rfl,mag.trans_lt bad⟩)).trans
      apply htail.trans
      dsimp only [η]; rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9),ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (en _ ml)) _
    · have htail := baseJoin hp hc u a t mp (le_of_not_gt above)
      have mlog : Real.log (2*(m:ℝ)) ≤ z := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mn) (by norm_num))
      have mag : 26*unitVolumeRadius d*Real.log (2*(m:ℝ))^2 ≤ Real.sqrt leaf :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (2*(m:ℝ))) mlog 2) (by positivity [unitVolumeRadius_pos d])).trans baseScale
      apply (measure_mono (show {w | Real.sqrt leaf < ‖intervalJoin cfg u a t w‖} ⊆
        {w | ∃ j ≤ t, 26*unitVolumeRadius d*Real.log (2*(m:ℝ))^2 < ‖intervalJoin cfg u a j w‖} from fun w bad => ⟨t,le_rfl,mag.trans_lt bad⟩)).trans
      apply htail.trans
      dsimp only [η]; rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9),ENNReal.ofReal_ofNat]
      apply mul_le_mul' (by norm_num) (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr ?_).trans (en _ ml₂)))
      nlinarith only [sq_nonneg (Real.log (2*(m:ℝ)))]
  have v := (variance n hp hc prior windows).2.2 leaf (lb.trans bn)
  have kl : (k:ℝ) ≤ 2*x := (Nat.cast_le.mpr (Nat.sub_le e l)).trans levels
  have kn : k ≤ n := by
    have ex₂ := Real.pow_div_factorial_le_exp x xp 2
    norm_num at ex₂
    have id : Real.exp x = n := Real.exp_log (Nat.cast_pos.mpr np)
    exact_mod_cast (show (k:ℝ) ≤ n by nlinarith only [kl,ex₂,id,sq_nonneg (x-2),xlo])
  have dn : d ≤ n := by
    have h' := Real.add_one_le_exp x
    rw [show Real.exp x = n from Real.exp_log (Nat.cast_pos.mpr np)] at h'
    exact_mod_cast (show (d:ℝ) ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have threshold := induction_block_spatial_budget hd blocks v zp
    (kl.trans (mul_le_mul_of_nonneg_left xz (by norm_num))) leafSq
  have budget := induction_block_failure_budget bn kn (Kb.trans bn) dn np xlo leafBig
  let M := 100*(d:ℝ)^2*Real.sqrt b*z^3
  rw [← intervalPath_law hp hc hd 0,Measure.map_apply (measurable_intervalPath hc 0) (measurableSet_pathExcursion b M)]
  have tree := maximal_block_of_join_tails hp hc hd 0 k leaf leafPos (zero_lt_one.trans_le zp) z₂
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr leafPos)) η node
  apply (measure_mono ?_).trans (tree.trans ?_)
  · rintro w ⟨j,hj,large⟩
    exact ⟨j,blocks ▸ hj,threshold.trans_lt large⟩
  · rw [blocks]; exact budget

end Capacity.Paper62
