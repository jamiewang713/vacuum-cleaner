import Paper62.TwoPointMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! The dimension-independent moment inequality (2.6) of Section 2.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Capacity.Paper62

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lpNorm_pow_eq_moment {F : Type*} [NormedAddCommGroup F] {f : Ω → F}
    {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    lpNorm f (.ofReal p) μ ^ p = ∫ w, ‖f w‖^p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le,
    ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

theorem integrable_moment {F : Type*} [NormedAddCommGroup F] {f : Ω → F}
    {p : ℝ} (hp : 0 < p) (hf : MemLp f (.ofReal p) μ) :
    Integrable (fun w => ‖f w‖^p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top

private theorem symmetric_increment {f g : Ω → E} {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal p) μ)
    (hsym : (∫ w, ‖f w+g w‖^p ∂μ) = ∫ w, ‖f w-g w‖^p ∂μ) :
    lpNorm (f+g) (.ofReal p) μ ^ 2 ≤ lpNorm f (.ofReal p) μ ^ 2 +
      (p-1)*lpNorm g (.ofReal p) μ ^ 2 := by
  let r := p/2
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hpos : 0 < p := by linarith
  have hrpos : 0 < r := by linarith
  have hcoef : 0 ≤ p-1 := by linarith
  let sqn (v : Ω → E) (w : Ω) := ‖v w‖^2
  have hsq {v : Ω → E} (hv : MemLp v (.ofReal p) μ) : MemLp (sqn v) (.ofReal r) μ := by
    simpa only [sqn,r,ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat,ENNReal.toReal_ofNat,Real.rpow_two] using hv.norm_rpow_div 2
  have hnorm {v : Ω → E} (hv : MemLp v (.ofReal p) μ) :
      lpNorm (sqn v) (.ofReal r) μ = lpNorm v (.ofReal p) μ ^ 2 := by
    rw [← toReal_eLpNorm (hsq hv).1,← toReal_eLpNorm hv.1]
    have h := eLpNorm_norm_rpow (p := .ofReal r) (μ := μ) v (by norm_num : (0 : ℝ) < 2)
    rw [← ENNReal.ofReal_mul hrpos.le,show r*2=p by dsimp [r];ring] at h
    simpa only [sqn,← ENNReal.toReal_rpow,Real.rpow_two] using congrArg ENNReal.toReal h
  let S := sqn f + (p-1) • sqn g
  have hS : MemLp S (.ofReal r) μ := (hsq hf).add ((hsq hg).const_smul _)
  have hSnon (w : Ω) : 0 ≤ S w := add_nonneg (sq_nonneg _) (mul_nonneg hcoef (sq_nonneg _))
  have hi := integral_mono
    (((integrable_moment hpos (hf.add hg)).add (integrable_moment hpos (hf.sub hg))).div_const 2)
    (integrable_moment hrpos hS) (fun w => by
      change (‖f w+g w‖^p+‖f w-g w‖^p)/2 ≤ ‖S w‖^r
      rw [Real.norm_eq_abs,abs_of_nonneg (hSnon _)]
      exact hilbert_two_point_moment _ _ hp)
  rw [integral_div] at hi
  change (∫ w, ‖(f+g) w‖^p+‖(f-g) w‖^p ∂μ)/2 ≤ _ at hi
  rw [integral_add (integrable_moment hpos (hf.add hg)) (integrable_moment hpos (hf.sub hg))] at hi
  change ((∫ w, ‖f w+g w‖^p ∂μ)+(∫ w, ‖f w-g w‖^p ∂μ))/2 ≤ _ at hi
  rw [← hsym,add_self_div_two,← lpNorm_pow_eq_moment hrpos hS.1] at hi
  have hleft : (lpNorm (f+g) (.ofReal p) μ ^ 2)^r ≤ lpNorm S (.ofReal r) μ ^ r := by
    rw [← Real.rpow_two,← Real.rpow_mul lpNorm_nonneg,show 2*r=p by dsimp [r];ring,
      lpNorm_pow_eq_moment hpos (hf.add hg).1]
    exact hi
  apply ((Real.rpow_le_rpow_iff (sq_nonneg _) lpNorm_nonneg hrpos).mp hleft).trans
  have ht := lpNorm_add_le (hsq hf) (g := (p-1) • sqn g) (ENNReal.one_le_ofReal.mpr hr)
  rw [lpNorm_const_smul,hnorm hf,hnorm hg] at ht
  simpa only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hcoef] using ht

private theorem norm_integral_pow_le [IsProbabilityMeasure μ] {g : Ω → E} {p : ℝ}
    (hp : 1 ≤ p) (hg : MemLp g (.ofReal p) μ) :
    ‖∫ w, g w ∂μ‖^p ≤ ∫ w, ‖g w‖^p ∂μ := by
  have hp₀ : 0 < p := by linarith
  have h := ENNReal.toReal_mono hg.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp) hg.1)
  rw [toReal_eLpNorm hg.1,toReal_eLpNorm hg.1,lpNorm_one_eq_integral_norm hg.1] at h
  rw [← lpNorm_pow_eq_moment hp₀ hg.1]
  exact Real.rpow_le_rpow (norm_nonneg _) ((norm_integral_le_integral_norm _).trans h) hp₀.le

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem copy_difference_symmetric {f g : Ω → E} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g μ) (p : ℝ) :
    (∫ w : Ω × Ω, ‖f w.1 + (g w.1-g w.2)‖^p ∂μ.prod μ) =
      ∫ w : Ω × Ω, ‖f w.1 - (g w.1-g w.2)‖^p ∂μ.prod μ := by
  let ν := μ.map f
  let η := μ.map g
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  let : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hpair : MeasurePreserving (fun w => (f w,g w)) μ (ν.prod η) :=
    ⟨hf.prodMk hg,hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable⟩
  have hcopy : MeasurePreserving g μ η := ⟨hg,rfl⟩
  let τ := ν.prod (η.prod η)
  let T (w : Ω × Ω) := (f w.1,g w.1,g w.2)
  have hT : MeasurePreserving T (μ.prod μ) τ :=
    (measurePreserving_prodAssoc ν η η).comp (hpair.prod hcopy)
  let swap (z : E × E × E) := (z.1,z.2.2,z.2.1)
  have hs : MeasurePreserving swap τ τ :=
    (MeasurePreserving.id ν).prod Measure.measurePreserving_swap
  let test (z : E × E × E) := ‖z.1 + (z.2.1-z.2.2)‖^p
  have hm : Measurable test := by dsimp [test]; fun_prop
  have h := (hT.hasLaw.integral_comp hm.aestronglyMeasurable).trans
    ((hs.comp hT).hasLaw.integral_comp hm.aestronglyMeasurable).symm
  simpa only [Function.comp_apply,test,T,swap,sub_sub_eq_add_sub,sub_eq_add_neg,
    neg_add_rev,neg_neg,add_comm (g _) (-g _)] using h

private theorem independent_increment {f g : Ω → E} {p : ℝ} (hp : 2 ≤ p)
    (mf : Measurable f) (mg : Measurable g) (hf : MemLp f (.ofReal p) μ)
    (hg : MemLp g (.ofReal p) μ) (hind : IndepFun f g μ) (hc : ∫ w, g w ∂μ = 0) :
    lpNorm (f+g) (.ofReal p) μ ^ 2 ≤ lpNorm f (.ofReal p) μ ^ 2 +
      4*(p-1)*lpNorm g (.ofReal p) μ ^ 2 := by
  let ν := μ.prod μ
  let A := f ∘ (Prod.fst : Ω × Ω → Ω)
  let B := g ∘ (Prod.fst : Ω × Ω → Ω)
  let C := g ∘ (Prod.snd : Ω × Ω → Ω)
  let P := ENNReal.ofReal p
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 ≤ P := ENNReal.one_le_ofReal.mpr (by linarith)
  have hf₁ : MeasurePreserving (Prod.fst : Ω × Ω → Ω) ν μ := measurePreserving_fst
  have hf₂ : MeasurePreserving (Prod.snd : Ω × Ω → Ω) ν μ := measurePreserving_snd
  have hA : MemLp A P ν := hf.comp_measurePreserving hf₁
  have hB : MemLp B P ν := hg.comp_measurePreserving hf₁
  have hC : MemLp C P ν := hg.comp_measurePreserving hf₂
  have hcopy {v : Ω → E} (hv : MemLp v P μ) {π : Ω × Ω → Ω} (hπ : MeasurePreserving π ν μ) :
      lpNorm (v ∘ π) P ν = lpNorm v P μ := by
    rw [← toReal_eLpNorm (hv.comp_measurePreserving hπ).1,← toReal_eLpNorm hv.1,
      eLpNorm_comp_measurePreserving hv.1 hπ]
  have habc := integrable_moment hp₀ (hA.add (hB.sub hC))
  have hj : lpNorm (f+g) P μ ≤ lpNorm (A+(B-C)) P ν := by
    apply (Real.rpow_le_rpow_iff lpNorm_nonneg lpNorm_nonneg hp₀).mp
    rw [lpNorm_pow_eq_moment hp₀ (hf.add hg).1,lpNorm_pow_eq_moment hp₀ (hA.add (hB.sub hC)).1,
      integral_prod _ habc]
    apply integral_mono (integrable_moment hp₀ (hf.add hg)) habc.integral_prod_left
    intro w
    let k (z : Ω) := f w+g w-g z
    have hk : MemLp k P μ := (memLp_const _).sub hg
    have hmean : (∫ z, k z ∂μ) = f w+g w := by
      dsimp only [k]
      rw [integral_sub (integrable_const _) (hg.integrable hp₁), integral_const,hc]
      simp
    have h := norm_integral_pow_le (by linarith : 1 ≤ p) hk
    rw [hmean] at h
    simpa only [Pi.add_apply,Pi.sub_apply,A,B,C,k,Function.comp_apply,add_sub_assoc] using h
  have hd := lpNorm_sub_le (g := C) hB hp₁
  change lpNorm (B-C) P ν ≤ lpNorm (g ∘ Prod.fst) P ν + lpNorm (g ∘ Prod.snd) P ν at hd
  rw [hcopy hg hf₁,hcopy hg hf₂] at hd
  have h2 := symmetric_increment hp hA (hB.sub hC) (copy_difference_symmetric mf mg hind p)
  change _ ≤ lpNorm (f ∘ Prod.fst) P ν ^ 2 + (p-1)*lpNorm (B-C) P ν ^ 2 at h2
  rw [hcopy hf hf₁] at h2
  have hdsq := pow_le_pow_left₀ lpNorm_nonneg hd 2
  have hjsq := pow_le_pow_left₀ lpNorm_nonneg hj 2
  nlinarith only [hjsq,h2,mul_le_mul_of_nonneg_left hdsq (show 0 ≤ p-1 by linarith)]

/-- Equation (2.6) with absolute prefactor 2, for every finite family of
independent centered vectors and every real moment order at least two. -/
theorem independent_hilbert_sum_Lp {ι : Type*} {U : ι → Ω → E} {p : ℝ} (hp : 2 ≤ p)
    (hind : iIndepFun U μ) (hm : ∀ i, Measurable (U i)) (s : Finset ι)
    (hLp : ∀ i ∈ s, MemLp (U i) (.ofReal p) μ) (hc : ∀ i ∈ s, ∫ w, U i w ∂μ = 0) :
    lpNorm (∑ i ∈ s, U i) (.ofReal p) μ ≤ 2*Real.sqrt p*
      Real.sqrt (∑ i ∈ s, lpNorm (U i) (.ofReal p) μ ^ 2) := by
  classical
  let P := ENNReal.ofReal p
  have h (t : Finset ι) (ht : t ⊆ s) :
      lpNorm (∑ i ∈ t, U i) P μ ^ 2 ≤ 4*(p-1)*∑ i ∈ t, lpNorm (U i) P μ ^ 2 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have hsub := Finset.insert_subset_iff.mp ht
      have mt : Measurable (∑ j ∈ t, U j) := by
        change Measurable (fun w => (∑ j ∈ t, U j) w)
        simpa only [Finset.sum_apply] using (Finset.measurable_sum t fun j _ => hm j)
      have hu := independent_increment hp mt (hm i)
        (memLp_finsetSum' t fun j hj => hLp j (hsub.2 hj)) (hLp i hsub.1)
        (hind.indepFun_finsetSum_of_notMem hm hi) (hc i hsub.1)
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (U i)]
      linarith only [hu,ih hsub.2]
  have hsum : 0 ≤ ∑ i ∈ s, lpNorm (U i) P μ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ p),Real.sq_sqrt hsum]
  linarith only [h s Finset.Subset.rfl,hsum]

end Capacity.Paper62
