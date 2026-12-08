import Paper62.ConsecutiveBlockJoins
import Paper62.InductionMaximalBlock
import Paper62.LocalJoinScales

/-! The ordinary path and the sum of consecutive fresh blocks on p. 18. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- On the original proposal stream all prefixes up to n agree with their
completed fresh block sums within the accumulated join and block errors. -/
theorem induction_prefix_blocks.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∀ s : ℕ, let z := Real.log (2*(n:ℝ))
      let b : ℕ := 2^⌊(3/4)*(Real.log n/Real.log 2)⌋₊
      let k := n/b
      let X (w : ℕ → Ω) (i : Fin k) := intervalEndpoint cfg (s+i.val*b) b w
      (Measure.infinitePi (fun _ : ℕ => μ)) {w | ∃ i ≤ k, ∃ j ≤ b, i*b+j ≤ n ∧
        k*(n:ℝ)^(2*ε)+100*(d:ℝ)^2*Real.sqrt b*z^3 <
          ‖intervalEndpoint cfg s (i*b+j) w-exitPrefixSum (X w) i‖} ≤
        ENNReal.ofReal (218*Real.exp (-(Real.log n)^2/32000)) := by
  obtain ⟨H,hH,maxBlock⟩ := induction_maximal_block.{u}
  obtain ⟨G,hG,base⟩ := base_maximal_join.{u}
  refine ⟨min H G,lt_min hH hG,?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  filter_upwards [maxBlock h₁ h₁p (small.trans (min_le_left ..)) α A B h hα sep hA hB hh gap,
    base h₁ h₁p (small.trans (min_le_right ..)) α hα sep,induction_maximal_join_tail.{u} hα hA hB hh gap,
    local_base_join_scale hα (show (0:ℝ)<1 by norm_num) hB,free_window_log_size hα (10^9) (by positivity),
    eventually_ge_atTop 1] with d maxBlock base upper scale size hd
  intro n hn Ω _ μ _ cfg hp hc ε prior windows s z b k X
  let x := Real.log n
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let R := 100*(d:ℝ)^2*Real.sqrt b*z^3
  let r := (n:ℝ)^(2*ε)
  let E := Real.exp (-x^2/16000)
  let η := ENNReal.ofReal (9*E)
  let δ := ENNReal.ofReal (100*E)
  have big : 10^12*((d:ℝ)+1) ≤ x := by nlinarith only [size n hn,Nat.cast_nonneg (α:=ℝ) d]
  have large : 10^12 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨leExp,bn,_,logleaf,_⟩ := induction_block_scales hd big
  change b ≤ n at bn
  have bp : 0 < b := Nat.two_pow_pos _
  have np := bp.trans_le bn
  have xp : 0 ≤ x := by linarith
  have leB : 0.05*x ≤ Real.log b := logleaf.trans (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) leExp)))
  have absorb : 26*unitVolumeRadius d*z^2 ≤ r := by
    apply scale
    have lo := ((baseHorizon_spec α d).1.1.2.trans (Nat.cast_lt.mpr hn)).le
    have d1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    rw [Real.rpow_neg (by positivity),Real.rpow_one]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ d1)).trans ((Real.le_log_iff_exp_le (by exact_mod_cast np)).mpr lo)
  have joins (i : ℕ) (hi : i ≤ k) (ip : 0 < i) :
      P {w | ∃ j ≤ min b (n-i*b), r < ‖intervalJoin cfg s (i*b) j w‖} ≤ η := by
    let t := min b (n-i*b)
    let m := i*b+t
    have ib : i*b ≤ n := (Nat.mul_le_mul_right b hi).trans (Nat.div_mul_le_self ..)
    have bm : b ≤ m := (Nat.le_mul_of_pos_left b ip).trans (Nat.le_add_right ..)
    have mn : m ≤ n := by dsimp only [m,t]; have := min_le_right b (n-i*b); omega
    have mp := bp.trans_le bm
    have logm := leB.trans (Real.log_le_log (Nat.cast_pos.mpr bp) (Nat.cast_le.mpr bm))
    have en (y : ℝ) (lo : 0.05*x ≤ y) : Real.exp (-y^2/20) ≤ E := by
      apply Real.exp_le_exp.mpr
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 0.05*x) lo 2]
    dsimp only [η]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),ENNReal.ofReal_ofNat]
    by_cases above : baseHorizon α d < m
    · have earlier (j : ℕ) (hj : j ∈ Finset.Ioc (d^100) (min t (m-1))) :=
        prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by have := (Finset.mem_Ioc.mp hj).2; omega⟩)
      have htail := upper s (i*b) t above hp hc earlier (windows m above mn)
      have ep : 0 ≤ 2*ε := by dsimp only [ε]; positivity
      have mag := Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr mn) ep
      apply (measure_mono ?_).trans (htail.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (en _ logm)) _))
      rintro w ⟨j,hj,bad⟩; exact ⟨j,hj,mag.trans_lt bad⟩
    · have htail := base hp hc s (i*b) t mp (le_of_not_gt above)
      have lo : Real.log m ≤ Real.log (2*(m:ℝ)) := Real.log_le_log (Nat.cast_pos.mpr mp) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
      have hi := Real.log_le_log (by positivity : 0 < 2*(m:ℝ)) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mn : (m:ℝ)≤n) (by norm_num : (0:ℝ)≤2))
      have mag := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (2*(m:ℝ))) hi 2) (by positivity [unitVolumeRadius_pos d] : 0 ≤ 26*unitVolumeRadius d)).trans absorb
      apply (measure_mono ?_).trans (htail.trans ?_)
      · rintro w ⟨j,hj,bad⟩; exact ⟨j,hj,mag.trans_lt bad⟩
      · apply mul_le_mul' (by norm_num) (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr ?_).trans (en _ (logm.trans lo))))
        change -(Real.log (2*(m:ℝ)))^2 ≤ -(Real.log (2*(m:ℝ)))^2/20
        nlinarith only [sq_nonneg (Real.log (2*(m:ℝ)))]
  have blocks (i : ℕ) (_ : i ≤ k) : P {w | ∃ j ≤ b, R < ‖intervalEndpoint cfg (s+i*b) j w‖} ≤ δ := by
    have htail := maxBlock n hn hp hc prior windows
    change poissonGreedyLaw μ cfg 0 (pathExcursion b R) ≤ δ at htail
    rw [← intervalPath_law hp hc hd (s+i*b),Measure.map_apply (measurable_intervalPath hc _) (measurableSet_pathExcursion b R)] at htail
    exact htail
  apply (consecutive_blocks_prefix_tail cfg P s b k n (Real.rpow_nonneg (Nat.cast_nonneg n) _) η δ joins blocks).trans
  have pk : (n:ℝ)*E ≤ Real.exp (-x^2/32000) := by
    dsimp only [E]
    rw [← Real.exp_log (Nat.cast_pos.mpr np),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change x + -x^2/16000 ≤ -x^2/32000
    nlinarith only [mul_nonneg (show 0 ≤ x-32000 by linarith) xp]
  have kn : k ≤ n := Nat.div_le_self ..
  have factor : (k:ℝ)+1 ≤ 2*n := by linarith only [show (k:ℝ) ≤ n from Nat.cast_le.mpr kn,show (1:ℝ) ≤ n by exact_mod_cast np]
  dsimp only [η,δ]
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
  simp (disch := first | positivity | finiteness) only [ENNReal.toReal_mul,ENNReal.toReal_add,ENNReal.toReal_natCast,ENNReal.toReal_ofReal,ENNReal.toReal_one,Nat.cast_add,Nat.cast_one]
  change _ ≤ 218*Real.exp (-x^2/32000)
  nlinarith only [pk,mul_le_mul_of_nonneg_right factor (show 0 ≤ E from (Real.exp_pos _).le)]

end Capacity.Paper62
