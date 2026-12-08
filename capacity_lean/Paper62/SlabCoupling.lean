import Paper62.BlockGridComparison
import Paper62.SlabPrefixGrid
import Paper62.SlabDiffusion
import Paper62.SlabScales

/-! The joint law of a dyadic slab in equation (2.9). -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace Capacity.Paper62

private theorem mean_window {d : ℕ} {W : Measure (Path d)} {b : ℕ} (hb : 0 < b)
    (β : ℝ≥0) (hβ : (β : ℝ) = normalizedDiffusion W b) (hβ₂ : (β : ℝ) ≤ 2)
    {H : ℝ≥0} (hH : 4*(b : ℝ) ≤ H) (q r : ℕ) (hr : r ≤ b) :
    let u := (q : ℝ≥0)*((∫ w, ‖w b‖^2 ∂W)/(unitVolumeRadius d)^2).toNNReal
    β^2*(q*b+r : ℕ) ∈ Icc (u-H) (u+H) := by
  intro u
  have hu : u = β^2*(q*b : ℕ) := by
    apply NNReal.eq
    simp only [u,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,Nat.cast_mul,hβ,
      ← normalizedDiffusion_clock W hb,Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    ring
  have hlast : β^2*(r : ℝ≥0) ≤ H := by
    change (β : ℝ)^2*r ≤ (H : ℝ)
    have h₂ : (β : ℝ)^2 ≤ 4 := ((sq_le_sq₀ β.coe_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr hβ₂).trans_eq (by norm_num)
    calc
      _ ≤ 4*(b : ℝ) := mul_le_mul h₂ (by exact_mod_cast hr) (Nat.cast_nonneg _) (by norm_num)
      _ ≤ _ := hH
  rw [hu,Nat.cast_add,mul_add]
  exact ⟨tsub_le_self.trans (le_add_of_nonneg_right zero_le),add_le_add_right hlast _⟩

private theorem compare_with_coefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y g : E) (β γ : ℝ) :
    ‖x-γ • g‖ ≤ ‖x-y‖+‖y-β • g‖+|β-γ| * ‖g‖ := by
  have ht := norm_add_le (x-y+(y-β • g)) ((β-γ) • g)
  rw [sub_smul,show x-y+(y-β • g)+(β • g-γ • g) = x-γ • g by abel] at ht
  rw [← sub_smul,norm_smul,Real.norm_eq_abs] at ht
  exact ht.trans (add_le_add_left (norm_add_le _ _) _)

/-- Equation (2.9) in units of a_d. The innovation stream retains its
original law. The standard Brownian trajectory on the other coordinate
uses the terminal dyadic coefficient and the coupling precedes p. -/
theorem dyadic_slab_coupling_through_base.{u,v} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
      (hp : UnitPoissonCountLaw μ cfg) {Ξ : Type v} [MeasurableSpace Ξ]
      {P : Measure Ξ} {B : ℝ≥0 → Ξ → Space d}, StandardBrownianMotion B P →
      letI := hp.completion.isProbabilityMeasure
      let cfg' : NullMeasurableSpace Ω μ → Configuration d := cfg
      let ν := Measure.infinitePi (fun _ : ℕ => μ.completion)
      let a := unitVolumeRadius d
      let W := poissonGreedyLaw μ cfg 0
      let N := baseHorizon α d
      ∀ l h L : ℕ, h ≤ L → 2^L ≤ N →
      let m : ℕ := 2^h
      ∃ M : Measure ((ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d),
        IsProbabilityMeasure M ∧ HasLaw Prod.fst ν M ∧
        StandardBrownianMotion (fun t z => z.2 t) M ∧
        ∀ p : ℝ, 2 ≤ p → 2*Real.log (2*m) ≤ p → 2*p ≤ 100*Real.log (4*N)^2 →
          M {z | ∃ j ≤ m, 1000000000*(m : ℝ)^(1/3 : ℝ)*p^3 <
            ‖a⁻¹ • intervalEndpoint cfg' l j z.1 -
              normalizedDiffusion W (2^L) • ((Real.sqrt d)⁻¹ • z.2 (j : ℕ))‖} ≤ 5*ENNReal.ofReal (Real.exp (-p)) := by
  obtain ⟨hA,hAp,A⟩ := fresh_blocks_grid_comparison_through_base.{u,v}
  obtain ⟨hC,hCp,C⟩ := slab_prefix_grid_tail_through_base.{u}
  obtain ⟨hD,hDp,D⟩ := normalized_diffusion_bounds_through_base.{u}
  obtain ⟨hV,hVp,V⟩ := midpoint_variance_through_base.{u}
  refine ⟨min (min hA hC) (min hD hV),lt_min (lt_min hAp hCp) (lt_min hDp hVp),?_⟩
  intro h₁ hp₁ hh α hα hα₁
  obtain ⟨⟨ha,hc⟩,hd,hv⟩ := (show (h₁ ≤ hA ∧ h₁ ≤ hC) ∧ (h₁ ≤ hD ∧ h₁ ≤ hV) by simpa only [le_min_iff] using hh)
  filter_upwards [A h₁ hp₁ ha α hα hα₁,C h₁ hp₁ hc α hα hα₁,D h₁ hp₁ hd α hα hα₁,
    V h₁ hp₁ hv α hα hα₁,eventually_ge_atTop 1] with d hgrid hwalk hcoef hvar hd
  intro Ω _ μ cfg hp Ξ _ P B hB
  let := hp.completion.isProbabilityMeasure
  intro cfg' ν a W N l h L hhL hLN m
  let b : ℕ := 2^(h/3)
  let n : ℕ := 2^(h-h/3)
  have hb : 1 ≤ b := Nat.one_le_two_pow
  have hn : 1 ≤ n := Nat.one_le_two_pow
  have hm : 1 ≤ m := Nat.one_le_two_pow
  obtain ⟨hnb,_,hnup,hroot⟩ := dyadic_slab_sizes h
  change n*b = m at hnb
  change n ≤ 4*b^2 at hnup
  change (b : ℝ) ≤ (m : ℝ)^(1/3 : ℝ) at hroot
  have hmN : m ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) hhL).trans hLN
  have hbN : b ≤ N := (Nat.le_mul_of_pos_left b hn).trans (hnb ▸ hmN)
  have hbnp : b*n = m := (Nat.mul_comm ..).trans hnb
  obtain ⟨M,hM,hν,hBM,hG⟩ := hgrid hp hB l b n hb hn (hbnp ▸ hmN)
  let Z := (ℕ → NullMeasurableSpace Ω μ) × ((Fin n → Space d) × BrownianTrajectory d)
  let β : ℝ≥0 := ⟨normalizedDiffusion W b,normalizedDiffusion_nonneg ..⟩
  let γ := normalizedDiffusion W (2^L)
  have hβbounds := hcoef hp b hb hbN
  have hβ : 0 < β := by
    change (0 : ℝ) < normalizedDiffusion W b
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hβbounds.1
  have hdiff : |(β : ℝ)-γ| ≤ 288/Real.sqrt b := by
    have he : 2^(L-h/3)*b = 2^L := by dsimp [b]; rw [← pow_add,Nat.sub_add_cancel ((Nat.div_le_self ..).trans hhL)]
    have hv := (hvar hp).2 b (L-h/3) hb (he ▸ hLN)
    rw [he] at hv
    change |normalizedDiffusion W b-normalizedDiffusion W (2^L)| ≤ _
    rw [normalizedDiffusion,normalizedDiffusion,← sub_div,abs_div,abs_of_pos (unitVolumeRadius_pos d),abs_sub_comm]
    apply (div_le_iff₀ (unitVolumeRadius_pos d)).mpr
    exact hv.trans_eq (by ring)
  let F (z : Z) : BrownianTrajectory d := ⟨fun t => (β : ℝ)⁻¹ • z.2.2 (β^2*t),
    (z.2.2.continuous.comp (show Continuous (fun t : ℝ≥0 => β^2*t) from continuous_const.mul continuous_id)).const_smul (β : ℝ)⁻¹⟩
  have hF : StandardBrownianMotion (fun t z => F z t) M := standardBrownian_diffusion_rescale hBM hβ
  have mF : Measurable F := measurable_trajectory hF.measurable
  let π (z : Z) := (z.1,F z)
  have mπ : Measurable π := measurable_fst.prodMk mF
  let := hM
  let M' := M.map π
  have hF' : HasLaw (Prod.snd : (ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d → _) (M.map F) M' :=
    ⟨measurable_snd.aemeasurable,Measure.map_map measurable_snd mπ⟩
  refine ⟨M',Measure.isProbabilityMeasure_map mπ.aemeasurable,⟨measurable_fst.aemeasurable,?_⟩,
    (standardBrownian_trajectory_law hF (fun z => (F z).continuous)).pullback measurable_snd hF',?_⟩
  · exact (Measure.map_map measurable_fst mπ).trans hν.map_eq
  intro p hp₂ hlog hup
  have hp' : 0 < p := by linarith
  let H : ℝ≥0 := ⟨10000000000*(b : ℝ)^2*p^5,by positivity⟩
  have hbb : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  obtain ⟨hclock,hwide,hbudget⟩ := dyadic_slab_error_budget (m := (m : ℝ)) hbb (Nat.cast_nonneg n)
    (by exact_mod_cast hnup) (by exact_mod_cast hnb.symm) hp₂
  have hcfg : Measurable cfg' := hp.configuration_measurable_completion
  have hW := hwalk hp.completion hcfg l b (h-h/3) hb (hnb ▸ hmN) p hp₂
    (show 2*Real.log (2*(n*b : ℕ)) ≤ p by rwa [hnb])
    (by linarith only [hup,hp₂])
  have hGrid := hG p hp₂ (by rwa [hbnp]) hup H hclock
  have hMax := brownian_slab_max_tail (F := F) hF hd hm hp₂
  let Y (w : ℕ → NullMeasurableSpace Ω μ) (q : ℕ) :=
    exitPrefixSum (fun i : Fin n => a⁻¹ • intervalEndpoint cfg' (l+i.val*b) b w) q
  let T (q : ℕ) := (q : ℝ≥0)*((∫ w, ‖w b‖^2 ∂W)/a^2).toNNReal
  let J := Real.exp 1*p*Real.sqrt p*(432*Real.sqrt n+720*Real.sqrt b)
  let K := 1024*Real.exp 1*Real.sqrt (H*p)
  let U := Real.exp 1*(64*Real.sqrt (m*p))
  let E₁ := {w | ∃ q < n, ∃ r ≤ b, J < ‖a⁻¹ • intervalEndpoint cfg' l (q*b+r) w-Y w q‖}
  let E₂ := {z : Z | ∃ q ≤ n, ∃ t ∈ Icc (T q-H) (T q+H), K < ‖Y z.1 q-(Real.sqrt d)⁻¹ • z.2.2 t‖}
  let E₃ := {z : Z | ∃ j ≤ m, U < ‖(Real.sqrt d)⁻¹ • F z (j : ℕ)‖}
  let ε := ENNReal.ofReal (Real.exp (-p))
  have hE₁ : M (Prod.fst ⁻¹' E₁) ≤ 2*ε := (Measure.le_map_apply measurable_fst.aemeasurable _).trans
    (by rw [hν.map_eq]; exact hW)
  have hE₂ : M E₂ ≤ 2*ε := hGrid
  have hE₃ : M E₃ ≤ ε := hMax
  let bad := {z : (ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d | ∃ j ≤ m,
    1000000000*(m : ℝ)^(1/3 : ℝ)*p^3 < ‖a⁻¹ • intervalEndpoint cfg' l j z.1-γ • ((Real.sqrt d)⁻¹ • z.2 j)‖}
  have mbad : MeasurableSet bad := by
    have he : bad = ⋃ j : ℕ, ⋃ (_ : j ≤ m), {z | 1000000000*(m : ℝ)^(1/3 : ℝ)*p^3 <
        ‖a⁻¹ • intervalEndpoint cfg' l j z.1-γ • ((Real.sqrt d)⁻¹ • z.2 j)‖} := by ext z; simp [bad]
    rw [he]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ?_
    have mX : Measurable (intervalEndpoint cfg' l j) := (measurable_pi_apply j).comp (measurable_intervalPath hcfg l)
    exact (((mX.comp measurable_fst).const_smul a⁻¹).sub
      (((measurable_trajectory_eval j).comp measurable_snd).const_smul (Real.sqrt d)⁻¹ |>.const_smul γ)).norm
  change M.map π bad ≤ 5*ε
  rw [Measure.map_apply mπ mbad]
  apply (measure_mono (t := Prod.fst ⁻¹' E₁ ∪ (E₂ ∪ E₃)) ?_).trans
  · exact ((measure_union_le _ _).trans (add_le_add hE₁ ((measure_union_le _ _).trans (add_le_add hE₂ hE₃)))).trans_eq (by ring)
  rintro z ⟨j,hj,hbad⟩
  by_contra hnone
  obtain ⟨q,hq,r,hr,hj'⟩ := slab_block_of_le hn hb (hnb ▸ hj)
  let x := a⁻¹ • intervalEndpoint cfg' l j z.1
  let y := Y z.1 q
  let g := (Real.sqrt d)⁻¹ • F z j
  have h₁ : ‖x-y‖ ≤ J := le_of_not_gt (fun h => hnone (Or.inl ⟨q,hq,r,hr,hj' ▸ h⟩))
  have ht : β^2*(j : ℝ≥0) ∈ Icc (T q-H) (T q+H) :=
    hj' ▸ mean_window (W := W) (H := H) hb β rfl hβbounds.2 hwide q r hr
  have hg : (β : ℝ) • g = (Real.sqrt d)⁻¹ • z.2.2 (β^2*j) := by
    dsimp only [g,F,ContinuousMap.coe_mk]
    rw [smul_comm (β : ℝ) (Real.sqrt d)⁻¹,smul_inv_smul₀ (show (β : ℝ) ≠ 0 from ne_of_gt hβ)]
  have h₂ : ‖y-(β : ℝ) • g‖ ≤ K := by
    rw [hg]
    exact le_of_not_gt (fun h => hnone (Or.inr (Or.inl ⟨q,hq.le,_,ht,h⟩)))
  have h₃ : ‖g‖ ≤ U := le_of_not_gt (fun h => hnone (Or.inr (Or.inr ⟨j,hj,h⟩)))
  have hsum := (compare_with_coefficient x y g β γ).trans
    (add_le_add (add_le_add h₁ h₂) (mul_le_mul hdiff h₃ (norm_nonneg _) (by positivity)))
  change 1000000000*(m : ℝ)^(1/3 : ℝ)*p^3 < ‖x-γ • g‖ at hbad
  apply (not_lt_of_ge (hsum.trans hbudget |>.trans ?_)) hbad
  gcongr

end Capacity.Paper62
