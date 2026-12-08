import Paper62.FreeVolumeTail
import Paper62.IntervalJoin
import Paper62.CutoffBlockFamily
import Capacity.Section4TravelingFar928

/-! The independent leaf contribution to the maximal block estimate (5.2). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Function
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {cfg : Ω → Configuration d}

/-- All prefixes of one leaf, including a partially used leaf of length one,
are controlled by the same total swept volume. -/
theorem fresh_leaf_excursion (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (s h : ℕ) (hh : 0 < h) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {w | ∃ j ≤ h, 2*unitVolumeRadius d*h^2 < ‖intervalEndpoint cfg s j w‖} ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)*h))) := by
  let R := 2*unitVolumeRadius d*(h:ℝ)^2
  change (Measure.infinitePi _) (intervalPath cfg s ⁻¹' pathExcursion h R) ≤ _
  rw [← Measure.map_apply (measurable_intervalPath hc s) (measurableSet_pathExcursion h R),
    intervalPath_law hp hc hd s,poissonGreedyLaw,Measure.map_apply (measurable_greedyPath hc measurable_const)
      (measurableSet_pathExcursion h R)]
  apply (measure_mono ?_).trans (free_volume_tail hp hc hd 0 h)
  rintro z ⟨j,hj,ex⟩
  change 2*(h:ℝ) < freshVolumeSum (cfg z).1 0 h
  by_contra! small
  have fv : 0 ≤ freshVolumeSum (cfg z).1 0 h := by rw [freshVolumeSum_eq hd]; exact measureReal_nonneg
  have h₁ : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have d₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have power := (Real.rpow_le_rpow fv small (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans
    (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ 2*(h:ℝ)) (inv_le_one_of_one_le₀ d₁))
  have dist := displacement_le_freshVolumeSum hd (cfg z).1 0 hj
  rw [dist_zero_left] at dist
  apply ex.not_ge (dist.trans ?_)
  calc
    _ ≤ (h:ℝ)*(unitVolumeRadius d*(2*h)) := mul_le_mul (Nat.cast_le.mpr hj)
      (mul_le_mul_of_nonneg_left power (unitVolumeRadius_pos d).le)
      (mul_nonneg (unitVolumeRadius_pos d).le (Real.rpow_nonneg fv _)) (Nat.cast_nonneg h)
    _ = R := by dsimp [R]; ring

/-- Bernstein on the original stream for complete leaves. The input variance
is the actual second moment of the untruncated h-step walk. -/
theorem fresh_leaf_coordinate_bernstein (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (s K h : ℕ) (hh : 0 < h) {R x : ℝ} (hR : 0 < R) (hx : 0 < x)
    (i : Fin d) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let V := ∫ Y, ‖Y h‖^2 ∂poissonGreedyLaw μ cfg 0
    P.real {w | ∃ k ≤ K, x ≤ |∑ l ∈ Finset.range k, truncateVector R (intervalEndpoint cfg (s+l*h) h w) i|} ≤
      2*(K+1:ℕ)*Real.exp (-x^2/(4*(K*V+R*x))) := by
  intro P V
  let ν := poissonGreedyLaw μ cfg 0
  let := hp.greedyLaw_isProbabilityMeasure (0:Space d)
  let X (l : ℕ) (w : ℕ → Ω) := truncateVector R (intervalEndpoint cfg (s+l*h) h w) i
  have mX (l : ℕ) : Measurable (X l) := (EuclideanSpace.proj i).continuous.measurable.comp
    ((measurable_truncateVector R).comp ((measurable_pi_apply h).comp (measurable_intervalPath hc _)))
  have indep : iIndepFun X P := by
    apply iIndepFun_of_disjoint_innovations μ (fun l => Finset.Ico (s+l*h) (s+(l+1)*h)) _ X mX
    · intro l w z same
      apply congrArg (fun y => truncateVector R y i)
      apply intervalEndpoint_congr
      intro j hj
      apply same
      rw [Nat.add_mul,Nat.one_mul]
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · intro l m ne
      apply Finset.disjoint_left.mpr
      intro n hl hm
      obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ico.mp hl
      obtain ⟨hm₁,hm₂⟩ := Finset.mem_Ico.mp hm
      rcases lt_or_gt_of_ne ne with less | more
      · have := Nat.mul_le_mul_right h (show l+1 ≤ m from less)
        omega
      · have := Nat.mul_le_mul_right h (show m+1 ≤ l from more)
        omega
  have law (l : ℕ) : HasLaw (fun w => truncateVector R (intervalEndpoint cfg (s+l*h) h w))
      (truncatedEndpointLaw ν h R) P := by
    change HasLaw (truncatedEndpoint h R ∘ intervalPath cfg (s+l*h)) _ _
    exact (HasLaw.comp ⟨(measurable_truncatedEndpoint h R).aemeasurable,rfl⟩
      ⟨(measurable_intervalPath hc _).aemeasurable,intervalPath_law hp hc hd _⟩)
  have bounded (l : ℕ) (w : ℕ → Ω) : |X l w| ≤ R := (PiLp.norm_apply_le _ i).trans (norm_truncateVector_le hR.le _)
  have orig := Draft928.UnitPoissonCountLaw.cleaner_coordinate_second_integrable928 hp hc hd h hh i
  have integ : Integrable (fun Y : Path d => ‖Y h‖^2) ν := by
    apply (Draft928.UnitPoissonCountLaw.cleaner_second_displacement_integrable hp hc hd 0 h hh).congr
    filter_upwards [hp.greedyLaw_starts_ae (0:Space d)] with Y hy
    simp [hy]
  have var (l : ℕ) : (∫ w, X l w^2 ∂P) ≤ V := by
    have ms : Measurable (fun y : Space d => (y i)^2) := (EuclideanSpace.proj i).continuous.measurable.pow_const 2
    exact ((law l).integral_comp ms.aestronglyMeasurable).le.trans <|
      (Draft928.truncatedEndpoint_secondMoment_le ν h R i orig).trans <|
        integral_mono orig integ fun Y => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ((Y h) i)) (PiLp.norm_apply_le (Y h) i) 2
  refine Draft928.measure_max_abs_partialSum_ge_le_bernstein (X:=X) K mX indep
    (fun l _ => ae_of_all _ (bounded l)) ?_ hR (by dsimp [V]; positivity) hx ?_
  · intro l _
    exact ((law l).integral_comp (EuclideanSpace.proj i).continuous.measurable.aestronglyMeasurable).trans
      (Draft928.UnitPoissonCountLaw.truncatedEndpoint_coordinate_mean_zero928 hp hd h hR.le i)
  · simpa using Finset.sum_le_sum (s:=Finset.range K) (fun l _ => var l)

/-- The sum of complete independent leaves and the current partial leaf,
simultaneously for all prefixes of the partition on the actual proposals. -/
theorem fresh_leaf_prefix_tail (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (s K h : ℕ) (hh : 0 < h) {x : ℝ} (hx : 0 < x) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let R := 2*unitVolumeRadius d*(h:ℝ)^2
    let V := ∫ Y, ‖Y h‖^2 ∂poissonGreedyLaw μ cfg 0
    P.real {w | ∃ k < K, ∃ j ≤ h, Real.sqrt d*x+R <
      ‖(∑ l ∈ Finset.range k, intervalEndpoint cfg (s+l*h) h w) + intervalEndpoint cfg (s+k*h) j w‖} ≤
      K*Real.exp (-((1-Real.log 2)*h)) + 2*d*(K+1:ℕ)*Real.exp (-x^2/(4*(K*V+R*x))) := by
  intro P R V
  let E (k : ℕ) := {w | ∃ j ≤ h, R < ‖intervalEndpoint cfg (s+k*h) j w‖}
  let F (i : Fin d) := {w | ∃ k ≤ K, x ≤ |∑ l ∈ Finset.range k, truncateVector R (intervalEndpoint cfg (s+l*h) h w) i|}
  have hR : 0 < R := by dsimp [R]; positivity [unitVolumeRadius_pos d]
  have exc : P.real (⋃ k ∈ Finset.range K, E k) ≤ K*Real.exp (-((1-Real.log 2)*h)) := by
    have bound := (measure_biUnion_finset_le (Finset.range K) E (μ:=P)).trans
      (Finset.sum_le_sum (fun k _ => fresh_leaf_excursion hp hc hd (s+k*h) h hh))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bound
    have realBound := ENNReal.toReal_mono (by finiteness) bound
    simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (Real.exp_pos _).le] using realBound
  have coords := (measureReal_iUnion_fintype_le (μ:=P) F).trans
    (Finset.sum_le_sum (fun i _ => fresh_leaf_coordinate_bernstein hp hc hd s K h hh hR hx i))
  have sub : {w | ∃ k < K, ∃ j ≤ h, Real.sqrt d*x+R <
      ‖(∑ l ∈ Finset.range k, intervalEndpoint cfg (s+l*h) h w) + intervalEndpoint cfg (s+k*h) j w‖} ⊆
      (⋃ k ∈ Finset.range K, E k) ∪ ⋃ i, F i := by
    rintro w ⟨k,hk,j,hj,far⟩
    by_contra outside
    have safe (l : ℕ) (hl : l < K) (t : ℕ) (ht : t ≤ h) : ‖intervalEndpoint cfg (s+l*h) t w‖ ≤ R := by
      by_contra! bad
      exact outside (Or.inl (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr hl,t,ht,bad⟩))
    let S := ∑ l ∈ Finset.range k, intervalEndpoint cfg (s+l*h) h w
    have coord (i : Fin d) : |S i| ≤ x := by
      have good : |∑ l ∈ Finset.range k, truncateVector R (intervalEndpoint cfg (s+l*h) h w) i| < x := by
        by_contra! neg
        exact outside (Or.inr (mem_iUnion.mpr ⟨i,k,hk.le,neg⟩))
      change |(EuclideanSpace.proj i) S| ≤ x
      dsimp only [S]
      rw [map_sum]
      have same := Finset.sum_congr (s₁:=Finset.range k) rfl (fun l hl =>
        congrArg (fun y : Space d => y i) (show truncateVector R (intervalEndpoint cfg (s+l*h) h w) = _ from
          if_pos (safe l ((Finset.mem_range.mp hl).trans hk) h le_rfl)))
      exact same ▸ good.le
    have sq : ‖S‖^2 ≤ (Real.sqrt d*x)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (show (S i)^2 ≤ x^2 by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (coord i) 2))
    have norm := (sq_le_sq₀ (norm_nonneg S) (mul_nonneg (Real.sqrt_nonneg _) hx.le)).mp sq
    exact far.not_ge ((norm_add_le ..).trans (add_le_add norm (safe k hk j hj)))
  apply (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add exc
  simpa [mul_left_comm,mul_assoc] using coords

/-- The two Bernstein terms at confidence parameter z. -/
theorem fresh_leaf_prefix_concentration (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (s K h : ℕ) (hh : 0 < h) {z : ℝ} (hz : 0 < z) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let R := 2*unitVolumeRadius d*(h:ℝ)^2
    let V := ∫ Y, ‖Y h‖^2 ∂poissonGreedyLaw μ cfg 0
    let x := 8*(Real.sqrt (K*V)*z + R*z^2)
    P.real {w | ∃ k < K, ∃ j ≤ h, Real.sqrt d*x+R <
      ‖(∑ l ∈ Finset.range k, intervalEndpoint cfg (s+l*h) h w) + intervalEndpoint cfg (s+k*h) j w‖} ≤
      K*Real.exp (-((1-Real.log 2)*h)) + 2*d*(K+1:ℕ)*Real.exp (-z^2) := by
  intro P R V x
  have rp : 0 < R := by dsimp [R]; positivity [unitVolumeRadius_pos d]
  have vp : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have xp : 0 < x := by dsimp [x]; positivity
  apply (fresh_leaf_prefix_tail hp hc hd s K h hh xp).trans
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [div_le_iff₀ (by positivity : 0 < 4*((K:ℝ)*V+R*x))]
  have a : 8*(Real.sqrt (K*V)*z) ≤ x := by dsimp [x]; nlinarith only [mul_nonneg rp.le (sq_nonneg z)]
  have b : 8*(R*z^2) ≤ x := by dsimp [x]; nlinarith only [mul_nonneg (Real.sqrt_nonneg (K*V)) hz.le]
  have sq := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg K) vp)] at sq
  nlinarith only [sq,mul_le_mul_of_nonneg_right b xp.le,mul_nonneg (mul_nonneg (Nat.cast_nonneg K) vp) (sq_nonneg z)]

end Capacity.Paper62
