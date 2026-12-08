import Paper62.HeavyBallSourceLaw
import Paper62.HeavyBallRetainedMass

/-! The first test of Proposition 6.1 at the radii and times of Proposition 6.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

/-- Retained cells carry the required integrated source mass under the strictly
earlier induction estimates and the unit cover of the stopped history. -/
theorem heavy_ball_source_test.{u} :
    ∃ G h₀ : ℝ, 0<G ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ α A B h J : ℝ,
      0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 → 0<J →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*((d:ℝ)+1))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ)≤s → 1000*s≤R →
      let ℓ := s^γ
      let e := fun i : ℕ => ℓ/2+J*(s^2+i)^(3*ε)
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε δ →
      ∀ (o x : Space d) (F : Set (Space d)), dist x o≤2.7*R →
      let E := cthickening 1 F ∩ ball x s
      (∀ v ∈ E, ∀ u : ℝ, 1≤u → ∃ K : Finset (Space d), (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ z ∈ K, ball z 1 ∧
        (K.card:ℝ)≤(5000000*Real.sqrt d)^(8*d)*(max s (u+2))^6) →
      let T := ⌊(1/4096)*s^2/d⌋₊
      let m := ⌈40*s^2/d⌉₊
      let H := 2*⌈(R:ℝ)^2/d⌉₊
      let q := ⌊ℓ^(1/4:ℝ)⌋₊
      let b := fun k => ⌈(infDist (bufferedCubeCenter ℓ k) F)^2⌉₊
      ENNReal.ofReal (Real.exp (-G*d))*volume E ≤
        ∫⁻ v in E, ∑ t ∈ Finset.Icc q T, ∑ k ∈ retainedCubeIndices x s ℓ F, poissonGreedyLaw μ cfg v
          (bufferedLastCut (ball o (4*(R:ℝ))) (ball o (R:ℝ)) (ball x (3*s)) F (bufferedCube ℓ k) ℓ e t T (b k) m H) := by
  obtain ⟨G,h₀,Gp,hp,source⟩ := heavy_ball_source_route.{u}
  refine ⟨G+1,h₀,by positivity,hp,?_⟩
  intro h₁ h1 small α A B h J ap sep hA hB hpos gap Jp
  filter_upwards [source h₁ h1 small α A B h J ap sep hA hB hpos gap Jp,
    heavy_ball_early_cut_mass (b:=G+1) ap hB,heavy_ball_source_widths ap Jp (by norm_num : (0:ℝ)<1) 5,
    heavy_ball_buffer_log_scale ap hB,entrance_log_scale ap 5 3,induction_log_scales ap,eventually_ge_atTop 8192]
    with d route discard widths logscale grow scales hd
  intro n beyond R γ ε δ s band ratio ℓ e Ω _ μ _ cfg poisson hc prior windows o x F center E packed T m H q b
  by_cases ne : F.Nonempty
  · have dr : (8192:ℝ)≤d := by exact_mod_cast hd
    have dp : (0:ℝ)<d := by linarith only [dr]
    have gp : 0<γ := by dsimp only [γ]; positivity
    have g1 : γ≤1/5 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dr,hB]
    have ep : 0<ε := by dsimp only [ε]; positivity
    have ge : γ/100=ε := by dsimp only [γ,ε]; field_simp; ring
    have de : γ/(100*(10*((d:ℝ)+1)))=δ := by dsimp only [δ]; rw [← ge]; field_simp
    have xg : 2*(3*ε)≤γ/2 := by rw [← ge]; linarith only [gp]
    have r1 : (1:ℝ)≤R := by
      have hR := (scales n beyond).1
      change Real.exp (α*d)/3≤Real.log R at hR
      have rp : 0<R := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Real.log_zero] at hR; linarith [Real.exp_pos (α*d)]
      exact_mod_cast rp
    have s1 : 1≤s := (Real.one_le_rpow r1 (by dsimp only [δ]; positivity)).trans ((Nat.le_ceil _).trans band)
    have sp := zero_lt_one.trans_le s1
    have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
    have range := logscale n beyond s (by rwa [de])
    obtain ⟨_,ls,early,_⟩ := widths s1 ratio gp.le g1 (by positivity) xg range
    have big : (d:ℝ)^3≤ℓ := (grow.trans range).trans (by linarith only [Real.log_le_sub_one_of_pos lp])
    have dim : 8192*(d:ℝ)≤s := by
      nlinarith only [big,ls,mul_le_mul_of_nonneg_right dr dp.le,mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ))]
    have l4 : 4≤ℓ := by nlinarith only [big,dr,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8192) dr 3]
    have square : ℓ^2≤s := by
      dsimp only [ℓ]
      rw [← Real.rpow_mul_natCast sp.le]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 (show γ*(2:ℕ)≤1 by push_cast; linarith only [g1])
    obtain ⟨_,qT,clocks⟩ := heavy_ball_retained_clocks (d:=d) (by omega) dim ratio l4 square
    have hH : 0<H := by
      have rp : 0<(R:ℝ) := zero_lt_one.trans_le r1
      have := Nat.ceil_pos.mpr (show 0<(R:ℝ)^2/d by positivity)
      dsimp only [H]; omega
    have mono : Monotone e := by
      intro i j ij
      have bases : s^2+(i:ℝ)≤s^2+(j:ℝ) := by linarith only [(Nat.cast_le.mpr ij : (i:ℝ)≤j)]
      have pow := Real.rpow_le_rpow (by positivity : 0≤s^2+(i:ℝ)) bases (by positivity : 0≤3*ε)
      dsimp only [e]
      linarith only [mul_le_mul_of_nonneg_left pow Jp.le]
    apply heavy_ball_retained_mass poisson (by omega) _ _ _ F ne x lp ls mono qT hH early b _ (Real.exp (-(G+1)*d)).toNNReal
    · intro v hv
      apply le_trans _ (route n beyond s band ratio poisson hc prior windows o x v F center hv.2.le (packed v hv))
      change 2*ENNReal.ofReal (Real.exp (-(G+1)*d))≤_
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have id : Real.exp (-G*d)=Real.exp (-(G+1)*d)*Real.exp d := by rw [← Real.exp_add]; congr 1; ring
      rw [id,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (d:ℝ),dr]) (Real.exp_pos _).le
    · exact discard n beyond s (by rwa [de]) poisson hc F x
    · intro k hk
      have radii := ((mem_retainedCubeIndices (by omega) x s lp F k).mp hk).2
      have times := clocks _ radii.1 radii.2
      exact ⟨times.2.1,times.2.2.1⟩
  · have void : F=∅ := Set.not_nonempty_iff_eq_empty.mp ne
    simp [E,void]

end Capacity.Paper62
