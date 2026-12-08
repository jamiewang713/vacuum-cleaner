import Paper62.HeavyBallBufferedCapacity
import Paper62.HeavyBallMonitorTail

/-! The original protected play at one large monitor, including partial final queries. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal
namespace Capacity.Paper62.ProtectedPolicy

def bufferedMonitorExceedance {d : ℕ} {E Ω : Type*} [MeasurableSpace E] (o : Space d) (R : ℝ)
    (π : ProtectedPolicy d (ball o (4*R)) E) (cfg : Ω → Configuration d) (x : Space d) (s a : ℝ) : Set (E × Ω) :=
  {z | ∃ (j : ℕ) (l : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) j (ball o R)≤⌈R^2*(Real.log R)^3⌉₊ ∧
    l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) j).radius:ℝ) ∧
    let F := π.partialHistory z.1 (cfg z.2) j l
    (∀ v ∈ cthickening 1 F ∩ ball x s, ∀ u : ℝ, 1≤u → ∃ J : Finset (Space d),
      (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ y ∈ J, ball y 1 ∧
      (J.card:ℝ)≤(5000000*Real.sqrt d)^(8*d)*(max s (u+2))^6) ∧
    a<π.partialMonitorMass z.1 (cfg z.2) j l (ball x s)}

/-- Uniform probability bound at a single monitor, simultaneous in every
partial query before the regional spending cutoff. -/
theorem heavy_ball_protected_monitor.{u,v} :
    ∃ G C a h₀ : ℝ, 0<G ∧ 0<C ∧ 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*((d:ℝ)+1))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ)≤s → 1000*s≤R →
      let ℓ := s^γ
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε δ →
      ∀ (o x : Space d), dist x o≤2.7*R →
      let m := ⌈40*s^2/d⌉₊
      let H := 2*⌈(R:ℝ)^2/d⌉₊
      let K := ⌈(R:ℝ)^2*(Real.log R)^3⌉₊
      let w := (512:ℝ)^d*s^2*ℓ^d/(Real.exp (-G*d)*(Real.exp (-C*(d:ℝ)^4)*ℓ^(-a)))
      ∀ {E : Type v} [MeasurableSpace E] (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E)
        (ν : Measure E) [IsProbabilityMeasure ν], ∀ u : ℝ, 1≤u →
      let b := Real.exp (20*d*Real.log (2*d))*m*(1+(K:ℝ)/H+u)*Real.log (2*s)
      (ν.prod μ) (π.bufferedMonitorExceedance o R cfg x s (Real.exp 1*w*b+u)) ≤
        ENNReal.ofReal ((Real.exp (20*d*Real.log (2*d))*Real.log (2*s)+1)*Real.exp (-u)) := by
  obtain ⟨G,C,a,h₀,Gp,Cp,ap,hp,lower⟩ := heavy_ball_buffered_capacity.{u}
  refine ⟨G,C,a,h₀,Gp,Cp,ap,hp,?_⟩
  intro h₁ h1 small α A B h pos sep hA hB hpos gap
  filter_upwards [lower h₁ h1 small α A B h pos sep hA hB hpos gap,
    induction_log_scales pos,heavy_ball_buffer_log_scale pos hB,entrance_log_scale pos 5 2,
    large_route_scales (by norm_num : (0:ℝ)<1),eventually_ge_atTop 25] with d cap scales cut grow clocks hd
  intro n beyond R γ ε δ s band ratio ℓ Ω _ μ _ cfg poisson hc prior windows o x center m H K w E _ π ν _ u up b
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have dp : (0:ℝ)<d := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have gp : 0<γ := by dsimp only [γ]; positivity
  have ge : γ/100=ε := by dsimp only [γ,ε]; field_simp; ring
  have de : γ/(100*(10*((d:ℝ)+1)))=δ := by dsimp only [δ]; rw [← ge]; field_simp
  have r1 : (1:ℝ)≤R := by
    have hR := (scales n beyond).1
    change Real.exp (α*d)/3≤Real.log R at hR
    have rp : 0<R := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Real.log_zero] at hR; linarith [Real.exp_pos (α*d)]
    exact_mod_cast rp
  have s1 : 1≤s := (Real.one_le_rpow r1 (by dsimp only [δ]; positivity)).trans ((Nat.le_ceil _).trans band)
  have sp := zero_lt_one.trans_le s1
  have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
  have ls : ℓ≤s := by
    have g1 : γ≤1 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dr,hB]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 g1
  have long := grow.trans (cut n beyond s (by rwa [de]))
  have sbig : Real.exp (1*(d:ℝ))≤s := by
    rw [one_mul]; apply (Real.le_log_iff_exp_le sp).mp
    exact (le_self_pow₀ d1 (by decide : 2≠0)).trans (long.trans (Real.log_le_log lp ls))
  have ss : 20≤s := by rw [one_mul] at sbig; linarith only [dr,Real.add_one_le_exp (d:ℝ),sbig]
  have sc := clocks (N:=⌈100*(R:ℝ)^2⌉₊) sbig ratio (Nat.le_ceil _)
  have inside : ball x (2*s+10) ⊆ ball o (4*(R:ℝ)) := by
    intro y hy; change dist y x<2*s+10 at hy; change dist y o<_
    linarith only [dist_triangle y x o,center,hy,ratio,ss]
  let g := Real.exp (-G*d)*(Real.exp (-C*(d:ℝ)^4)*ℓ^(-a))
  have gpos : 0<g := by dsimp only [g]; positivity
  have wp : 0≤w := by dsimp only [w]; positivity
  have inv : ENNReal.ofReal g⁻¹*ENNReal.ofReal g=1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr gpos.le),inv_mul_cancel₀ gpos.ne',ENNReal.ofReal_one]
  apply (measure_mono ?_).trans (buffered_monitor_mass_tail poisson hc (by omega) o R π ν x ss inside
    (Nat.ceil_pos.mpr (show 0<40*s^2/d by positivity)) sc.avoid_lt_half (even_two_mul _) K up wp)
  rintro z ⟨j,l,spend,range,packed,high⟩
  refine ⟨j,l,spend,range,?_,high⟩
  let F := π.partialHistory z.1 (cfg z.2) j l
  let V := volume (cthickening 1 F ∩ ball x s)
  let c := bufferedEscapeCapacity μ cfg (ball o (4*(R:ℝ))) (ball o (R:ℝ)) x s F m H
  have h := cap n beyond s band ratio poisson hc prior windows o x F (isClosed_prospectiveSweep ..) center packed
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  change ENNReal.ofReal g*V≤ENNReal.ofReal ((512:ℝ)^d*s^2*ℓ^d)*c at h
  calc
    V = ENNReal.ofReal g⁻¹*(ENNReal.ofReal g*V) := by rw [← mul_assoc,inv,one_mul]
    _ ≤ ENNReal.ofReal g⁻¹*(ENNReal.ofReal ((512:ℝ)^d*s^2*ℓ^d)*c) := mul_le_mul_right h _
    _ = ENNReal.ofReal w*c := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr gpos.le)]
      congr 2; exact (div_eq_inv_mul ..).symm

end Capacity.Paper62.ProtectedPolicy
