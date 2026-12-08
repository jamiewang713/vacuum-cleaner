import Paper62.RelaxedLateReturns
import Paper62.ParentWindowScales

/-! The late restart error for the protected trial on page 24. Truncation
of the old trace lets every packing estimate use a radius at most R. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem trial_restricted_history_cover {d : ℕ} (hd : 0<d) (D : Set (Space d)) (tr : ℕ → ProtectedQuery d)
    (n : ℕ) (w : Space d) {s₀ R : ℝ} (cut : s₀≤R) (room : 10≤R)
    (relaxed : ∀ s∈Icc s₀ R, protectedMass D tr n (ball w s)≤ENNReal.ofReal (s^6)) (u : ℝ) :
    ∃ S : Finset (Space d), (protectedHistory D tr n ∩ ball w (0.95*R)) ∩ ball w u ⊆ ⋃ z∈S, ball z 1 ∧
      (S.card:ℝ)≤(Real.sqrt d)^d*(max s₀ (u+2))^6 := by
  let F := protectedHistory D tr n
  let A := (F ∩ ball w (0.95*R)) ∩ ball w u
  let s := min R (max s₀ (u+2))
  have mem : s∈Icc s₀ R := ⟨le_min cut (le_max_left ..),min_le_left ..⟩
  have margin (x : Space d) (hx : x∈A) : ball x (1/2)⊆ball w s := by
    intro z hz
    apply mem_ball.mpr
    apply lt_min
    · linarith only [mem_ball.mp hx.1.2,mem_ball.mp hz,dist_triangle z x w,room]
    · linarith only [mem_ball.mp hx.2,mem_ball.mp hz,dist_triangle z x w,le_max_right s₀ (u+2)]
  obtain ⟨S,_,cover,size⟩ := unit_cover_of_thickened_volume hd F A (ball w s) (fun _ h => h.1.1) margin isBounded_ball
  have vol : volume (cthickening 1 F ∩ ball w s)≤ENNReal.ofReal (s^6) :=
    (le_add_right le_rfl : _≤protectedMass D tr n (ball w s)).trans (relaxed s mem)
  have bound := ENNReal.toReal_le_of_le_ofReal (by positivity) vol
  have side : s^6≤(max s₀ (u+2))^6 := by
    by_cases small : R≤max s₀ (u+2)
    · dsimp only [s]; rw [min_eq_left small]; exact pow_le_pow_left₀ (by linarith only [room]) small _
    · rw [show s=max s₀ (u+2) from min_eq_right (le_of_not_ge small)]
  exact ⟨S,cover,size.trans (mul_le_mul_of_nonneg_left (bound.trans side) (by positivity))⟩

theorem child_trial_late_history.{u} {α a h η : ℝ} (hp : 0<α) (ap : 0≤a) (hpos : 0<h) (hu : h≤1) (price : 0<η) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let δ := ((1/(10*((d:ℝ)+a+1)))/100)/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let b := ⌊(r:ℝ)^(0.1:ℝ)⌋₊
      let H := 2*⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg →
      (∀ j∈Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      ∀ (D : Set (Space d)) (tr : ℕ → ProtectedQuery d) (n : ℕ) (w : Space d),
      (∀ s∈Icc (Real.exp (h*d)) (R:ℝ), protectedMass D tr n (ball w s)≤ENNReal.ofReal (s^6)) →
      poissonGreedyLaw μ cfg w {Y | ∃ j∈Finset.Ioc b H, Y j∈protectedHistory D tr n ∩ ball w (0.95*(R:ℝ))}≤ENNReal.ofReal η := by
  filter_upwards [covered_late_returns.{u} price,heavy_ball_monitor_scales hp ap 0,
    parent_window_scales hp ap h,eventually_ge_atTop 1000] with d late sizes scales hd
  intro T beyond R δ r b H Ω _ μ cfg poisson prior D tr n w relaxed
  obtain ⟨two,ratio,all⟩ := sizes T beyond
  change 2≤(r:ℝ) at two
  change 1000*(r:ℝ)≤(R:ℝ) at ratio
  have dr : (1000:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by linarith only [dr]
  have d1 : 1≤(d:ℝ) := by linarith only [dr]
  have rr : (r:ℝ)≤R := by linarith only [two,ratio]
  have rp : 0<(r:ℝ) := by linarith only [two]
  obtain ⟨big,_,_⟩ := all r le_rfl rr
  have init := (scales T beyond).2.2.2.1
  change Real.exp (2*h*d)≤(r:ℝ) at init
  have cut : Real.exp (h*d)≤(R:ℝ) :=
    (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hpos.le dp.le] : h*d≤2*h*d)).trans (init.trans rr)
  have room : 10≤(R:ℝ) := by linarith only [two,ratio]
  have bmin : d^100≤b := by
    apply Nat.le_floor
    rw [Nat.cast_pow,← Real.rpow_natCast,Real.rpow_def_of_pos dp,Real.rpow_def_of_pos rp]
    apply Real.exp_le_exp.mpr
    have dsq := pow_le_pow_right₀ d1 (by decide : 2≤8)
    nlinarith only [big,dsq,mul_le_mul_of_nonneg_right dr dp.le,Real.log_le_sub_one_of_pos dp]
  have horizon : H≤T-1 := by
    have frac : (R:ℝ)^2/(d:ℝ)^2≤(R:ℝ)^2 := div_le_self (sq_nonneg _) (one_le_pow₀ d1)
    have cap := Nat.ceil_lt_add_one (div_nonneg (sq_nonneg (R:ℝ)) (sq_nonneg (d:ℝ)))
    have hcast : (H:ℝ)<2*((R:ℝ)^2+1) := by dsimp only [H]; push_cast; linarith only [cap,frac]
    have sb : 10*(R:ℝ)≤Real.sqrt T := by
      have fl := Nat.floor_le (by positivity : 0≤Real.sqrt (T:ℝ)/10)
      change (R:ℝ)≤_ at fl; linarith only [fl]
    have sq := pow_le_pow_left₀ (by positivity : 0≤10*(R:ℝ)) sb 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at sq
    have : H<T := by exact_mod_cast (show (H:ℝ)<T by nlinarith only [sq,hcast,room,sq_nonneg ((R:ℝ)-10)])
    omega
  let F := protectedHistory D tr n ∩ ball w (0.95*(R:ℝ))
  have mF : MeasurableSet F := by
    dsimp only [F]; rw [← completedSweep_eq_protectedHistory]; exact (isClosed_completedSweep ..).measurableSet.inter measurableSet_ball
  apply (measure_mono (t:={Y : Path d | ∃ j∈Finset.Ioc (d^100) H, Y j∈F}) ?_).trans
    (late poisson F mF w hpos.le hu (fun u _ => trial_restricted_history_cover (by omega) D tr n w cut room relaxed u) H
      (fun j hj => prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,(Finset.mem_Ioc.mp hj).2.trans horizon⟩)))
  rintro Y ⟨j,hj,hit⟩
  exact ⟨j,Finset.mem_Ioc.mpr ⟨bmin.trans_lt (Finset.mem_Ioc.mp hj).1,(Finset.mem_Ioc.mp hj).2⟩,hit⟩

end Capacity.Paper62

