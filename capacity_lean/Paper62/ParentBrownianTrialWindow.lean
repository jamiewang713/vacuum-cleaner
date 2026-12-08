import Paper62.ParentBrownianInward
import Paper62.ParentWindowScales

/-! The inward Brownian event at the rounded Section 7 burn-in and trial
horizon, in coordinates centered on the original relaxed landing. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
namespace Capacity.Paper62

theorem parent_brownian_trial_window.{u} :
    ∃ p : ℝ, 0<p ∧ p≤1 ∧ ∀ (α a : ℝ), 0<α → 0≤a → ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let r := ⌈(R:ℝ)^(ε/(10*((d:ℝ)+1)))⌉₊
      let b := ⌊(r:ℝ)^(0.1:ℝ)⌋₊
      let H := 2*⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d},
      StandardBrownianMotion B P → (∀ x, Continuous (fun t => B t x)) →
      ∀ {σ : ℝ}, σ∈Icc 0.1 0.4 → ∀ o w v : Space d, dist w o≤(R:ℝ)+R/d → dist v w≤(r:ℝ)/10 →
      p≤P.real {x | (∀ j∈Finset.Icc b H, dist (v+σ • B (j-b:ℕ) x) w<0.8*(R:ℝ)) ∧
        ∀ j∈Finset.Icc (H/2) H, dist (v+σ • B (j-b:ℕ) x) o≤(R:ℝ)-R/d} := by
  obtain ⟨p,pp,pu,inward⟩ := parent_brownian_inward.{u}
  refine ⟨p,pp,pu,?_⟩
  intro α a hp ap
  filter_upwards [inward,parent_window_scales hp ap 0,eventually_ge_atTop 25] with d inward scale hd
  intro T beyond R ε r b H Ω _ P B hB cont σ diff o w v start burn
  let := hB.gaussian.isProbabilityMeasure
  obtain ⟨dd,ratio,margin,_⟩ := scale T beyond
  change (d:ℝ)^2≤(r:ℝ) at dd
  change 1000*(r:ℝ)≤(R:ℝ) at ratio
  change 4*(r:ℝ)*↑⌈(R:ℝ)^ε⌉₊+3*r<(R:ℝ)/d at margin
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have rp : 1≤(r:ℝ) := by nlinarith only [dd,dr,sq_nonneg ((d:ℝ)-25)]
  have Rp : 0<(R:ℝ) := by linarith only [rp,ratio]
  let s := (R:ℝ)/d
  have rx : 3*(r:ℝ)≤s := by linarith only [margin,mul_nonneg (show 0≤4*(r:ℝ) by positivity) (Nat.cast_nonneg (α:=ℝ) ⌈(R:ℝ)^ε⌉₊)]
  have hs : 1≤s := by linarith only [rx,rp]
  have bs : (b:ℝ)≤(r:ℝ) := (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le rp (by norm_num : (0.1:ℝ)≤1))
  have Form : H=2*⌈s^2⌉₊ := by simp only [H,s,div_pow]
  have lower : 2*s^2≤(H:ℝ) := by rw [Form]; push_cast; linarith only [Nat.le_ceil (s^2)]
  have upper : (H:ℝ)≤4*s^2 := by
    rw [Form]; push_cast
    linarith only [Nat.ceil_lt_add_one (sq_nonneg s),one_le_pow₀ hs (n:=2)]
  have small : 6*(b:ℝ)≤(H:ℝ) := by linarith only [bs,rx,lower,le_self_pow₀ hs (by decide : 2≠0)]
  have bH : b≤H := by exact_mod_cast (show (b:ℝ)≤(H:ℝ) by linarith only [small,Nat.cast_nonneg (α:=ℝ) b])
  have mid : 2*(H/2)=H := by rw [Form]; omega
  let endTime : ℝ≥0 := (H-b:ℕ)
  have endEq : (endTime:ℝ)=(H:ℝ)-b := by change ((H-b:ℕ):ℝ)=(H:ℝ)-b; exact Nat.cast_sub bH
  have times : (endTime:ℝ)∈Icc (s^2) (4*s^2) := by
    rw [endEq]; constructor
    · linarith only [lower,small]
    · linarith only [upper,Nat.cast_nonneg (α:=ℝ) b]
  have vz : ‖v-o‖≤(R:ℝ)+2*s := by
    rw [← dist_eq_norm]; linarith only [dist_triangle v w o,start,burn,rx,rp]
  apply (inward hB cont diff Rp (v-o) vz endTime times).trans
  refine measureReal_mono ?_ (measure_ne_top P _)
  rintro x ⟨near,late⟩
  have elapsed (j : ℕ) (leH : j≤H) : ((j-b:ℕ):ℝ≥0)≤endTime := by
    change ((j-b:ℕ):ℝ≥0)≤((H-b:ℕ):ℝ≥0)
    exact_mod_cast Nat.sub_le_sub_right leH b
  constructor
  · intro j hj
    have step := near _ (elapsed j (Finset.mem_Icc.mp hj).2)
    have close := dist_triangle (v+σ • B (j-b:ℕ) x) v w
    rw [dist_eq_norm (v+_) v,add_sub_cancel_left] at close
    linarith only [step,close,burn,rp,ratio]
  · intro j hj
    obtain ⟨half,leH⟩ := Finset.mem_Icc.mp hj
    have twice : H≤2*j := by omega
    have linear : (H:ℝ)≤2*(j:ℝ) := by exact_mod_cast twice
    have bj : b≤j := by exact_mod_cast (show (b:ℝ)≤(j:ℝ) by linarith only [linear,small,Nat.cast_nonneg (α:=ℝ) b])
    have lag : 0.4*(endTime:ℝ)≤(((j-b:ℕ):ℝ≥0):ℝ) := by
      simpa only [endEq,NNReal.coe_natCast,Nat.cast_sub bj] using
        (show 0.4*((H:ℝ)-b)≤(j:ℝ)-b by linarith only [small,linear])
    rw [dist_eq_norm,show v+σ • B (j-b:ℕ) x-o=(v-o)+σ • B (j-b:ℕ) x by abel]
    exact late _ (elapsed j leH) lag

end Capacity.Paper62

