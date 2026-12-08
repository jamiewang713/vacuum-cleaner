import Paper62.DyadicComparison
import Capacity.SymmetricEndpointTail

/-! The second and fourth moments behind the positive-radius estimate (2.3). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology RealInnerProductSpace

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem bounded_norm_pow_integrable {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Space d}
    (hf : Measurable f) {R : ℝ} (hR : ∀ w, ‖f w‖ ≤ R) (q : ℕ) :
    Integrable (fun w => ‖f w‖^q) μ := by
  apply (integrable_const (R^q)).mono' (hf.norm.pow_const q).aestronglyMeasurable
  exact ae_of_all _ (fun w => by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR w) q)

/-- Symmetrizing the new independent step bounds the fourth moment of a
sum using the second moment of the prefix and the deterministic step cap. -/
theorem independent_symmetric_fourth_step {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → Space d}
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g μ)
    (hsym : μ.map (fun w => -g w) = μ.map g) {K R : ℝ} (hK : ∀ w, ‖f w‖ ≤ K) (hR : ∀ w, ‖g w‖ ≤ R) :
    (∫ w, ‖f w+g w‖^4 ∂μ) ≤ (∫ w, ‖f w‖^4 ∂μ) + 6*R^2*(∫ w, ‖f w‖^2 ∂μ) + R^4 := by
  let ng (w : Ω) := -g w
  have hng : Measurable ng := hg.neg
  have hp : μ.map (fun w => (f w,g w)) = μ.map (fun w => (f w,ng w)) := by
    have hi : IndepFun f ng μ := hind.comp measurable_id measurable_neg
    change μ.map ng = μ.map g at hsym
    rw [hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
      hi.map_prod_eq_prod_map_map hf.aemeasurable hng.aemeasurable,hsym]
  let G (p : Space d × Space d) := ‖p.1+p.2‖^4
  have hG : Measurable G := (measurable_fst.add measurable_snd).norm.pow_const 4
  have he : (∫ w, ‖f w+g w‖^4 ∂μ) = ∫ w, ‖f w-g w‖^4 ∂μ := by
    have h := congrArg (fun ν : Measure (Space d × Space d) => ∫ p, G p ∂ν) hp
    simpa only [integral_map (hf.prodMk hg).aemeasurable hG.aestronglyMeasurable,
      integral_map (hf.prodMk hng).aemeasurable hG.aestronglyMeasurable,G,ng,sub_eq_add_neg] using h
  have hpI := bounded_norm_pow_integrable (μ := μ) (hf.add hg) (fun w => (norm_add_le _ _).trans (add_le_add (hK w) (hR w))) 4
  have hmI := bounded_norm_pow_integrable (μ := μ) (hf.sub hg) (fun w => (norm_sub_le _ _).trans (add_le_add (hK w) (hR w))) 4
  have hf₂ := bounded_norm_pow_integrable (μ := μ) hf hK 2
  have hf₄ := bounded_norm_pow_integrable (μ := μ) hf hK 4
  have hpt (w : Ω) : ‖f w+g w‖^4+‖f w-g w‖^4 ≤ 2*(‖f w‖^4 + (6*R^2)*‖f w‖^2 + R^4) := by
    have hinner : ⟪f w,g w⟫^2 ≤ (‖f w‖*‖g w‖)^2 := sq_le_sq.mpr (by
      simpa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using abs_real_inner_le_norm (f w) (g w))
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR w) 2) (sq_nonneg ‖f w‖)
    have hu := pow_le_pow_left₀ (norm_nonneg _) (hR w) 4
    rw [show ‖f w+g w‖^4 = (‖f w+g w‖^2)^2 by ring,show ‖f w-g w‖^4 = (‖f w-g w‖^2)^2 by ring,
      norm_add_sq_real,norm_sub_sq_real]
    linarith only [hinner,hx,hu]
  have h := integral_mono (hpI.add hmI) (((hf₄.add (hf₂.const_mul _)).add (integrable_const _)).const_mul 2) hpt
  have he₁ := integral_add hpI hmI
  have he₂ := integral_add (hf₄.add (hf₂.const_mul (6*R^2))) (integrable_const (μ := μ) (R^4))
  have he₃ := integral_add hf₄ (hf₂.const_mul (6*R^2))
  simp only [Pi.add_apply,Pi.sub_apply] at he₁ he₂ he₃ h
  rw [he₁,integral_const_mul,he₂,he₃,integral_const_mul,integral_const,probReal_univ,one_smul] at h
  linarith only [h,he]

private theorem freeIncrement_lower_of_void {a : ℝ} (ha : 0 ≤ a) (q : Configuration d)
    (θ : sphere (0 : Space d) 1) (hvoid : Disjoint q.1 (ball 0 a)) :
    a ≤ ‖freeCutoffIncrement a q θ‖ := by
  let K := cutoffCandidates a 0 ∅ q
  by_cases h : K.1.Nonempty
  · let z := nearestUnvisited K.1 0 ∅
    have hm := (nearestUnvisited_isGreedyChoice K.2 0 ∅ (by simpa using h)).1.1
    have hq : z ∈ q.1 := hm.1
    have hn : z ∉ ball 0 a := fun hz => Set.disjoint_left.mp hvoid hq hz
    simpa [freeCutoffIncrement,cutoffStep,← show K = cutoffCandidates a 0 ∅ q from rfl,h,z,K] using
      (show a ≤ ‖z‖ from le_of_not_gt (by simpa [mem_ball] using hn))
  · have hn : ¬(cutoffCandidates a 0 ∅ q).1.Nonempty := h
    simp [freeCutoffIncrement,cutoffStep,hn,norm_smul,abs_of_nonneg ha]

theorem free_step_second_lower {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hd : 0 < d) (hp : UnitPoissonCountLaw μ config) (hc : Measurable config) (i : ℕ) :
    let a := unitVolumeRadius d
    let π := cutoffInnovationLaw hd μ
    a^2/4 ≤ ∫ w, ‖(cutoffBlockState a config i w (i+1)).1‖^2 ∂π := by
  intro a π
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν)))
  let E : PoissonWindow d := ⟨ball 0 a,measurableSet_ball,isBounded_ball⟩
  let S := {ω | Disjoint (config ω).1 E.1}
  let T := (fun w : ℕ → Ω × sphere (0 : Space d) 1 => (w i).1) ⁻¹' S
  have hs : MeasurableSet S := by
    have he : S = {ω | configurationCount E (config ω) = 0} := by ext; exact (configurationCount_eq_zero_iff ..).symm
    rw [he]; exact measurableSet_eq_fun ((measurable_configurationCount E).comp hc) measurable_const
  have ht : MeasurableSet T := hs.preimage (measurable_fst.comp (measurable_pi_apply i))
  have hT : π T = ENNReal.ofReal (Real.exp (-1)) := by
    have he : π.map (fun w : ℕ → Ω × sphere (0 : Space d) 1 => (w i).1) = μ := by
      rw [show (fun w : ℕ → Ω × sphere (0 : Space d) 1 => (w i).1) = Prod.fst ∘ (fun w => w i) from rfl,
        ← Measure.map_map measurable_fst (measurable_pi_apply i),show π.map (fun w => w i) = ν from
          Measure.infinitePi_map_eval _ _]
      simp [ν]
    have hev : Measurable (fun w : ℕ → Ω × sphere (0 : Space d) 1 => (w i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    rw [show π T = _ from (Measure.map_apply hev hs).symm,he,hp.void_probability E]
    simp [E,a,volume_ball_unitVolumeRadius hd]
  let g (w : ℕ → Ω × sphere (0 : Space d) 1) := (cutoffBlockState a config i w (i+1)).1
  have hg : Measurable g := cutoffBlockState_measurable a hc i (i+1)
  have ha : 0 < a := unitVolumeRadius_pos d
  have hstep (w) : g w = freeCutoffIncrement a (config (w i).1) (w i).2 := by
    simp [g,cutoffBlockState,sampledCutoffRun,noiseTail,cutoffRun,freeCutoffIncrement]
  have hb (w) : ‖g w‖ ≤ 1.05*a := by
    rw [hstep]; exact (by simpa [freeCutoffIncrement] using (cutoffStep_invariants ha.le (0,∅) (config (w i).1) (w i).2).1)
  have h := integral_mono ((integrable_const (a^2)).indicator ht) (bounded_norm_pow_integrable (μ := π) hg hb 2)
    (show ∀ w, T.indicator (fun _ => a^2) w ≤ ‖g w‖^2 by
      intro w; by_cases hw : w ∈ T
      · rw [indicator_of_mem hw,hstep]
        exact pow_le_pow_left₀ ha.le (freeIncrement_lower_of_void ha.le _ _ hw) 2
      · rw [indicator_of_notMem hw]; positivity)
  rw [integral_indicator_const _ ht,smul_eq_mul,Measure.real,hT,ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  apply le_trans _ h
  have he : 1/4 ≤ Real.exp (-1) := by rw [Real.exp_neg,← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith only [Real.exp_one_lt_three])
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg a)]

end Capacity.Paper62
