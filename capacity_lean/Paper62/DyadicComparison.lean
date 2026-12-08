import Paper62.CutoffComparison
import Mathlib.Probability.Independence.Integration

/-! Second moments of independent children and the balanced bisection
estimate used in the proof of (2.2). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology RealInnerProductSpace

namespace Capacity.Paper62

theorem eLpNorm_two_toReal_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f : Ω → Space d} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal^2 = ∫ w, ‖f w‖^2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,← one_div,← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt (integral_nonneg (fun w => sq_nonneg ‖f w‖))]

theorem independent_centered_L2_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {f g : Ω → Space d} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hind : IndepFun f g μ)
    (hz : ∫ w, f w ∂μ = 0) : (eLpNorm (f+g) 2 μ).toReal^2 =
      (eLpNorm f 2 μ).toReal^2 + (eLpNorm g 2 μ).toReal^2 := by
  have hfi := hf.integrable (by norm_num)
  have hgi := hg.integrable (by norm_num)
  have hin := hind.integral_bilin hfi hgi (innerSL ℝ)
  change (∫ w, ⟪f w,g w⟫ ∂μ) = ⟪∫ w, f w ∂μ, ∫ w, g w ∂μ⟫ at hin
  rw [hz,inner_zero_left] at hin
  have hinner : (∫ w, ⟪f w,g w⟫ ∂μ) = 0 := hin
  have hi : Integrable (fun w => ⟪f w,g w⟫) μ := by
    apply (hf.norm.integrable_mul hg.norm).mono' (hf.1.inner hg.1)
    exact ae_of_all _ (fun w => by
      change ‖⟪f w,g w⟫‖ ≤ ‖f w‖*‖g w‖
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm (f w) (g w))
  have hf₂ : Integrable (fun w => ‖f w‖^2) μ := by
    simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hg₂ : Integrable (fun w => ‖g w‖^2) μ := by
    simpa using hg.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [eLpNorm_two_toReal_sq (hf.add hg),eLpNorm_two_toReal_sq hf,eLpNorm_two_toReal_sq hg]
  simp only [Pi.add_apply,norm_add_sq_real]
  have hadd := integral_add (hf₂.add (hi.const_mul 2)) hg₂
  simp only [Pi.add_apply] at hadd
  rw [hadd,integral_add hf₂ (hi.const_mul 2),integral_const_mul,hinner]
  ring

theorem independent_centered_second_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {f g : Ω → Space d} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hind : IndepFun f g μ)
    (hz : ∫ w, f w ∂μ = 0) : (∫ w, ‖f w+g w‖^2 ∂μ) =
      (∫ w, ‖f w‖^2 ∂μ) + ∫ w, ‖g w‖^2 ∂μ := by
  simpa only [eLpNorm_two_toReal_sq (hf.add hg),eLpNorm_two_toReal_sq hf,eLpNorm_two_toReal_sq hg,Pi.add_apply]
    using independent_centered_L2_add hf hg hind hz

theorem cutoffDifference_bisection {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) {a : ℝ} (ha : 0 ≤ a) (s b l : ℕ) :
    let D := cutoffDifference a config
    let π := cutoffInnovationLaw hd μ
    (eLpNorm (D s (b+l)) 2 π).toReal ≤ (eLpNorm (cutoffJoin a config s b l) 2 π).toReal +
      Real.sqrt ((eLpNorm (D s b) 2 π).toReal^2 + (eLpNorm (D (s+b) l) 2 π).toReal^2) := by
  intro D π
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => μ.prod (uniformDirection d))))
  have hD (t j : ℕ) : MemLp (D t j) 2 π := MemLp.of_bound (cutoffDifference_measurable a hc t j).aestronglyMeasurable
    _ (ae_of_all _ (cutoffDifference_le_length ha config t j))
  have hJ : MemLp (cutoffJoin a config s b l) 2 π := MemLp.of_bound (cutoffJoin_measurable a hc s b l).aestronglyMeasurable
    _ (ae_of_all _ (cutoffJoin_le_length ha config s b l))
  have hdis : Disjoint (Finset.Ico s (s+b)) (Finset.Ico (s+b) ((s+b)+l)) :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_Ico.mp h₁).2.not_ge (Finset.mem_Ico.mp h₂).1)
  have hs := independent_centered_L2_add (hD s b) (hD (s+b) l)
    (cutoffDifference_indep hd a hc _ _ _ _ hdis) (cutoffDifference_centered hd ha hp hc s b).2
  have he : D s (b+l) = cutoffJoin a config s b l + (D s b + D (s+b) l) := funext (cutoffDifference_split a config s b l)
  rw [he,← hs,Real.sqrt_sq (by positivity)]
  have hsum := (hD s b).add (hD (s+b) l)
  apply (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJ.2.ne,hsum.2.ne⟩)
    (eLpNorm_add_le hJ.1 hsum.1 (by norm_num : (1 : ℝ≥0∞) ≤ 2))).trans_eq
  exact ENNReal.toReal_add hJ.2.ne hsum.2.ne

/-- A square-root gain from two children per level. All integer lengths
are allowed, including the two unequal children of an odd interval. -/
theorem balanced_bisection_bound (F : ℕ → ℕ → ℝ) {n B : ℕ} (hB : 0 < B) {A J : ℝ}
    (hJ : 0 ≤ J) (hF : ∀ s m, 0 ≤ F s m)
    (hleaf : ∀ s m, m ≤ B → m ≤ n → F s m ≤ A)
    (hsplit : ∀ s b l, b+l ≤ n → F s (b+l) ≤ J + Real.sqrt ((F s b)^2 + (F (s+b) l)^2))
    (s m : ℕ) (hm : m ≤ n) (hlarge : B < m) :
    (B : ℝ)*(F s m)^2 ≤ 2*m*(A+3*J)^2 := by
  let q := Real.sqrt 2
  have hq : 4/3 ≤ q := by dsimp [q]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hq₂ : q^2 = 2 := Real.sq_sqrt (by norm_num)
  have hlevel (h : ℕ) : ∀ s m, m ≤ n → m ≤ 2^h*B → F s m ≤ (A+3*J)*q^h-3*J := by
    induction h with
    | zero => intro i j hj hsize; simpa using hleaf i j (by simpa using hsize) hj
    | succ h ih =>
      intro i j hj hsize
      let l := j/2
      let r := j-l
      have hsize' : j ≤ 2*(2^h*B) := by simpa only [pow_succ',Nat.mul_assoc] using hsize
      have hl : l ≤ 2^h*B := by dsimp [l]; omega
      have hr : r ≤ 2^h*B := by dsimp [r,l]; omega
      have he : l+r = j := by dsimp [r,l]; omega
      let K := (A+3*J)*q^h-3*J
      have hf₁ : F i l ≤ K := ih i l (by omega) hl
      have hf₂ : F (i+l) r ≤ K := ih (i+l) r (by omega) hr
      have hK : 0 ≤ K := (hF i l).trans hf₁
      have hroot : Real.sqrt ((F i l)^2+(F (i+l) r)^2) ≤ q*K := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨mul_nonneg (by linarith) hK,?_⟩
        rw [mul_pow,hq₂]
        linarith only [pow_le_pow_left₀ (hF i l) hf₁ 2,pow_le_pow_left₀ (hF (i+l) r) hf₂ 2]
      have hh := hsplit i l r (by omega)
      rw [he] at hh
      rw [pow_succ]
      dsimp [K] at hroot
      linarith only [hh,hroot,mul_le_mul_of_nonneg_right hq hJ]
  have hex : ∃ h : ℕ, m ≤ 2^h*B := ⟨m,(show m < 2^m from Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hB)⟩
  let h := Nat.find hex
  have hfit : m ≤ 2^h*B := Nat.find_spec hex
  have hpos : 0 < h := by
    by_contra! hz
    have he : h = 0 := by omega
    simp [he] at hfit
    omega
  have hprev := Nat.find_min hex (show h-1 < h by omega)
  have hbound : 2^h*B ≤ 2*m := by
    have he : h = (h-1)+1 := by omega
    calc
      2^h*B = 2*(2^(h-1)*B) := by nth_rw 1 [he]; rw [pow_succ',Nat.mul_assoc]
      _ ≤ _ := by omega
  have hlin : F s m ≤ (A+3*J)*q^h := by linarith only [hlevel h s m hm hfit,hJ]
  have hsq := pow_le_pow_left₀ (hF s m) hlin 2
  rw [mul_pow,← pow_mul,Nat.mul_comm h 2,pow_mul,hq₂] at hsq
  have hbound' : (2 : ℝ)^h*B ≤ 2*m := by exact_mod_cast hbound
  have h₁ := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
  have h₂ := mul_le_mul_of_nonneg_right hbound' (sq_nonneg (A+3*J))
  linarith only [h₁,h₂]

end Capacity.Paper62
