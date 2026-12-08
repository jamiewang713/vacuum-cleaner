import Paper62.AllScaleInduction
import Paper62.DyadicVarianceLimit

/-! The dyadic diffusion coefficient of the original walk and the squared
relative calibration (1.2), with the post-base tail from page 26. -/
noncomputable section
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
namespace Capacity.Paper62

private theorem diffusion_square_error {d u s g l e : ℝ} (dp : 0<d) (up : 0<u) (slo : 1/2≤s)
    (sg : s^2=g) (ep : 0≤e) (eu : e≤1) (lp : 0≤l) (close : |l-u*s|≤3*u*e) :
    |d*(l/Real.sqrt d)^2/(u^2*g)-1|≤48*e := by
  let z := l/(u*s)
  have sp : 0<s := by linarith only [slo]
  have us := mul_pos up sp
  have rel : |z-1|≤6*e := by
    dsimp only [z]; rw [div_sub_one us.ne',abs_div,abs_of_pos us,div_le_iff₀ us]
    exact close.trans (by nlinarith only [mul_le_mul_of_nonneg_left slo (mul_nonneg up.le ep)])
  have zz : 0≤z := div_nonneg lp us.le
  have plus : |z+1|≤8 := by rw [abs_of_nonneg (by linarith only [zz])]; linarith only [(abs_le.mp rel).2,eu]
  have eq : d*(l/Real.sqrt d)^2/(u^2*g)=z^2 := by dsimp only [z]; rw [div_pow,Real.sq_sqrt dp.le,← sg]; field_simp
  rw [eq,show z^2-1=(z-1)*(z+1) by ring,abs_mul]
  nlinarith only [mul_le_mul rel plus (abs_nonneg _) (by linarith only [ep])]

theorem poisson_dyadic_diffusion_limit.{u} :
    ∃ a c h₀ : ℝ, 0<a ∧ 0<c ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ h α : ℝ,
      0<h → 6*h<Real.log 1.02 → 0<α → 20*α<h₁ → 6*α<h/4 →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let ε := 1/(1000*((d:ℝ)+a+1))
      let V (m : ℕ) := ∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0
      let β (m : ℕ) := Real.sqrt (V m/m)
      ∃ σ∈Icc (0.1:ℝ) 0.4, Tendsto (fun k : ℕ => β (2^k*N)/Real.sqrt d) atTop (𝓝 σ) ∧
        |d*σ^2/(unitVolumeRadius d^2*Real.Gamma (1+2/(d:ℝ)))-1|≤48*Real.exp (-c*d) ∧
        ∀ k : ℕ, |β (2^k*N)-Real.sqrt d*σ|≤16*((2^k*N:ℕ):ℝ)^(2*ε-1/2) := by
  obtain ⟨A,a,hI,A1,ap,hIp,all⟩ := all_scale_return_and_windows.{u,0}
  obtain ⟨c,hV,cp,hVp,variance⟩ := induction_variance_estimates.{u}
  refine ⟨a,c,min hI hV,ap,cp,lt_min hIp hVp,?_⟩
  intro h₁ h1 low h α hp gap pos sep small
  have A0 := zero_le_one.trans A1
  have arg : Tendsto (fun d : ℕ => 1+2/(d:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have gam : ContinuousAt Real.Gamma 1 := (Real.differentiableAt_Gamma (fun n => by linarith only [Nat.cast_nonneg (α:=ℝ) n])).continuousAt
  have glim : Tendsto (fun d : ℕ => Real.sqrt (Real.Gamma (1+2/(d:ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (gam.tendsto.comp arg)
  filter_upwards [all h₁ h1 (low.trans (min_le_left ..)) h α hp gap pos sep small,
    variance h₁ h1 (low.trans (min_le_right ..)) α A a h pos sep A0 ap.le hp gap,induction_join_estimates.{u} pos A0 ap.le hp gap,
    glim.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1)),eventually_ge_atTop 1] with d all variance joins gmin hd
  intro Ω _ μ _ cfg poisson hc N ε V β
  let s₀ := Real.exp (h*d)
  let δ := ε/(10*(d+1))
  obtain ⟨returns,windows⟩ := all poisson hc
  have ef : (1/(10*((d:ℝ)+a+1)))/100=ε := by dsimp only [ε]; field_simp; ring
  have previous (T : ℕ) : earlierCoreWindows μ cfg N T A s₀ ε δ := by
    intro n _ _ r lower _ o π ν _
    simpa only [ef] using windows r lower o π ν
  have prior (j : ℕ) (hj : d^100<j) := returns j hj.le
  have np : 0<N := by dsimp only [N,baseHorizon]; positivity
  have dr : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have sp := Real.sqrt_pos.mpr dr
  have u := unitVolumeRadius_pos d
  have e : 2*ε≤1/4 := by dsimp only [ε]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dr,ap]
  have add (p q : ℕ) (hi : N<p+q) : |Real.sqrt (V (p+q))-Real.sqrt (V p+V q)|≤2*((p+q:ℕ):ℝ)^(2*ε) := by
    have bound := (joins 0 p q hi poisson hc (fun j hj => prior j (Finset.mem_Ioc.mp hj).1) (previous (p+q) (p+q) hi le_rfl)).2
    exact (ordinary_split_rms poisson hc hd 0 p q).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) bound)
  obtain ⟨l,lim,tail⟩ := dyadic_variance_limit V (fun n => integral_nonneg fun _ => sq_nonneg _) np e add
  let s := Real.sqrt (Real.Gamma (1+2/(d:ℝ)))
  have ctl (k : ℕ) := (variance (2^k*N) poisson hc (fun j hj => prior j (Finset.mem_Ioc.mp hj).1) (previous (2^k*N))).2.1
    (2^k*N) (Nat.mul_pos (by positivity) np) le_rfl
  have slim : Tendsto (fun k : ℕ => β (2^k*N)/Real.sqrt d) atTop (𝓝 (l/Real.sqrt d)) := lim.div_const _
  have band : l/Real.sqrt d∈Icc (0.1:ℝ) 0.4 := isClosed_Icc.mem_of_tendsto slim (Eventually.of_forall fun k => (ctl k).2)
  have close : |l-unitVolumeRadius d*s|≤3*unitVolumeRadius d*Real.exp (-c*d) :=
    le_of_tendsto ((lim.sub_const (unitVolumeRadius d*s)).abs) (Eventually.of_forall fun k => (ctl k).1)
  have eq : Real.sqrt d*(l/Real.sqrt d)=l := by field_simp
  have lp : 0≤l := eq ▸ mul_nonneg sp.le (by linarith only [band.1] : 0≤l/Real.sqrt d)
  have gp : 0<Real.Gamma (1+2/(d:ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨l/Real.sqrt d,band,slim,diffusion_square_error dr u gmin.le (Real.sq_sqrt gp.le) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg cp.le dr.le])) lp close,?_⟩
  simpa only [eq] using tail

end Capacity.Paper62

