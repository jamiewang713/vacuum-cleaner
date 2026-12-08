import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! The dimension-free two-point moment inequality used in Section 2.3. -/

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Capacity.Paper62

private theorem quadratic_upper_of_second_derivative {f g h : ℝ → ℝ} {B : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (h₀ : g 0 = 0) (hbound : ∀ t, h t ≤ 2*B) : f 1 ≤ f 0+B := by
  have hmono : Monotone (fun t => 2*B*t-g t) :=
    monotone_of_hasDerivAt_nonneg (fun t => ((hasDerivAt_id t).const_mul (2*B)).sub (hg t))
      (fun t => by simpa using sub_nonneg.mpr (hbound t))
  have hle (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 2*B*t-g t := by simpa [h₀] using hmono ht
  have hq (t : ℝ) : HasDerivAt (fun s => B*s^2-f s) (2*B*t-g t) t := by
    apply ((((hasDerivAt_id t).pow 2).const_mul B).sub (hf t)).congr_deriv
    simp; ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (D := Ici 0) (convex_Ici _)
    (continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)).continuousOn
    (fun t _ => (hq t).hasDerivWithinAt) (fun t ht => hle t (interior_subset ht))
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 : ℝ) ∈ Ici 0 by norm_num) zero_le_one
  dsimp at h
  linarith

private theorem average_lower_power {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 1 ≤ r) :
    (x^(r-1)+y^(r-1))/2 ≤ ((x^r+y^r)/2)^((r-1)/r) := by
  have hr₀ : 0 < r := by linarith
  have hq := Real.concaveOn_rpow (div_nonneg (sub_nonneg.mpr hr) hr₀.le)
    ((div_le_one hr₀).mpr (by linarith))
  have h := hq.2 (show x^r ∈ Ici (0 : ℝ) from Real.rpow_nonneg hx.le _) (show y^r ∈ Ici (0 : ℝ) from Real.rpow_nonneg hy.le _)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,← Real.rpow_mul hx.le,← Real.rpow_mul hy.le,
    show r*((r-1)/r) = r-1 by field_simp] at h
  have he (a b : ℝ) : 1/2*a+1/2*b = (a+b)/2 := by ring
  simpa only [he] using h

private theorem regularized_two_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) :
    (((δ+‖x+y‖^2)^r+(δ+‖x-y‖^2)^r)/2)^(1/r) ≤ δ+‖x‖^2+(2*r-1)*‖y‖^2 := by
  let b := ‖y‖^2
  let c := ⟪x,y⟫
  let Q (t : ℝ) := δ+‖x‖^2+2*c*t+b*t^2
  let V (t : ℝ) := 2*c+2*b*t
  have hb : 0 ≤ b := sq_nonneg _
  have hr₀ : 0 < r := by linarith
  have hQ (t : ℝ) : Q t = δ+‖x+t • y‖^2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    dsimp [Q,b,c]
    ring
  have hpos (t : ℝ) : 0 < Q t := by rw [hQ]; positivity
  have hQ' (t : ℝ) : HasDerivAt Q (V t) t := by
    apply (((hasDerivAt_const t (δ+‖x‖^2)).add ((hasDerivAt_id t).const_mul (2*c))).add
      (((hasDerivAt_id t).pow 2).const_mul b)).congr_deriv
    simp [V]; ring
  have hV (t : ℝ) : HasDerivAt V (2*b) t := by
    exact ((hasDerivAt_const t (2*c)).add ((hasDerivAt_id t).const_mul (2*b))).congr_deriv (by ring)
  have hV2 (t : ℝ) : V t^2 ≤ 4*b*Q t := by
    have hinner : c^2 ≤ ‖x‖^2*b := by
      have hi : |c| ≤ ‖x‖*‖y‖ := abs_real_inner_le_norm x y
      simpa only [sq_abs,mul_pow,b] using pow_le_pow_left₀ (abs_nonneg c) hi 2
    dsimp only [V,Q]
    nlinarith only [hinner,mul_nonneg hδ.le hb]
  let D (t : ℝ) := V t*r*Q t^(r-1)
  let D₂ (t : ℝ) := 2*b*r*Q t^(r-1) + r*(r-1)*Q t^(r-2)*(V t)^2
  have hD (t : ℝ) : HasDerivAt (fun u => Q u^r) (D t) t :=
    (hQ' t).rpow_const (Or.inl (hpos t).ne')
  have hD₂ (t : ℝ) : HasDerivAt D (D₂ t) t := by
    apply (((hV t).mul_const r).mul ((hQ' t).rpow_const (p := r-1) (Or.inl (hpos t).ne'))).congr_deriv
    dsimp only [D₂]; ring_nf
  have hDbound (t : ℝ) : D₂ t ≤ 2*b*r*(2*r-1)*Q t^(r-1) := by
    have hnr : 0 ≤ r*(r-1)*Q t^(r-2) := by
      exact mul_nonneg (mul_nonneg hr₀.le (sub_nonneg.mpr hr)) (Real.rpow_nonneg (hpos t).le _)
    have hv := mul_le_mul_of_nonneg_left (hV2 t) hnr
    have he : Q t^(r-2)*Q t = Q t^(r-1) := by
      rw [← Real.rpow_add_one (hpos t).ne']; congr 1; ring
    dsimp [D₂]
    nlinarith only [hv,congrArg (fun z => 4*b*r*(r-1)*z) he]
  let A (t : ℝ) := (Q t^r+Q (-t)^r)/2
  let A₁ (t : ℝ) := (D t-D (-t))/2
  let A₂ (t : ℝ) := (D₂ t+D₂ (-t))/2
  have hA (t : ℝ) : 0 < A t := div_pos (add_pos (Real.rpow_pos_of_pos (hpos _) _) (Real.rpow_pos_of_pos (hpos _) _)) two_pos
  have hdA (t : ℝ) : HasDerivAt A (A₁ t) t := by
    apply (((hD t).add ((hD (-t)).comp t (hasDerivAt_id t).neg)).div_const 2).congr_deriv
    simp [A₁,sub_eq_add_neg]
  have hdA₁ (t : ℝ) : HasDerivAt A₁ (A₂ t) t := by
    apply (((hD₂ t).sub ((hD₂ (-t)).comp t (hasDerivAt_id t).neg)).div_const 2).congr_deriv
    simp [A₂]
  have hAbound (t : ℝ) : A₂ t ≤ (2*b*r*(2*r-1))*A t^((r-1)/r) := by
    have hh := mul_le_mul_of_nonneg_left (average_lower_power (hpos t) (hpos (-t)) hr)
      (show 0 ≤ 2*b*r*(2*r-1) by
        exact mul_nonneg (by positivity) (by linarith))
    dsimp only [A₂,A]
    linarith only [hDbound t,hDbound (-t),hh]
  let q := 1/r
  have hq : 0 < q := one_div_pos.mpr hr₀
  have hq₁ : q ≤ 1 := (div_le_one hr₀).mpr hr
  let F (t : ℝ) := A t^q
  let G (t : ℝ) := A₁ t*q*A t^(q-1)
  let K (t : ℝ) := A₂ t*q*A t^(q-1)+q*(q-1)*A t^(q-2)*A₁ t^2
  have hF (t : ℝ) : HasDerivAt F (G t) t := (hdA t).rpow_const (Or.inl (hA t).ne')
  have hG (t : ℝ) : HasDerivAt G (K t) t := by
    apply (((hdA₁ t).mul_const q).mul ((hdA t).rpow_const (p := q-1) (Or.inl (hA t).ne'))).congr_deriv
    dsimp only [K]; ring_nf
  have hK (t : ℝ) : K t ≤ 2*((2*r-1)*b) := by
    have hn := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hq₁))
      (mul_nonneg (Real.rpow_nonneg (hA t).le (q-2)) (sq_nonneg (A₁ t)))
    have hm := mul_le_mul_of_nonneg_right (hAbound t) (mul_nonneg hq.le (Real.rpow_nonneg (hA t).le (q-1)))
    have he : A t^((r-1)/r)*A t^(q-1) = 1 := by
      rw [← Real.rpow_add (hA t),show (r-1)/r+(q-1) = 0 by dsimp [q]; field_simp; ring,Real.rpow_zero]
    have hqr : r*q = 1 := by dsimp [q]; field_simp
    have H : (2*b*r*(2*r-1)*A t^((r-1)/r))*(q*A t^(q-1)) = 2*((2*r-1)*b) := by
      calc
        _ = 2*((2*r-1)*b)*(r*q)*(A t^((r-1)/r)*A t^(q-1)) := by ring
        _ = _ := by rw [he,hqr]; ring
    dsimp [K]
    linarith only [hm,H,hn]
  have H := quadratic_upper_of_second_derivative hF hG (by simp [G,A₁]) hK
  have hinit : F 0 = δ+‖x‖^2 := by
    simp only [F,A,neg_zero,hQ,zero_smul,add_zero,add_self_div_two]
    rw [← Real.rpow_mul (by positivity),show r*q = 1 by dsimp [q]; field_simp,Real.rpow_one]
  rw [hinit] at H
  simpa [F,A,hQ,q,b,sub_eq_add_neg] using H

/-- Averaging the two signs of a Hilbert-space increment gives the
quadratic moment bound for every real order at least two. -/
theorem hilbert_two_point_moment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {p : ℝ} (hp : 2 ≤ p) :
    (‖x+y‖^p+‖x-y‖^p)/2 ≤ (‖x‖^2+(p-1)*‖y‖^2)^(p/2) := by
  let r := p/2
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hδ (δ : ℝ) (h : 0 < δ) :
      ((δ+‖x+y‖^2)^r+(δ+‖x-y‖^2)^r)/2 ≤ (δ+‖x‖^2+(2*r-1)*‖y‖^2)^r := by
    have h₀ : 0 ≤ ((δ+‖x+y‖^2)^r+(δ+‖x-y‖^2)^r)/2 := by positivity
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg h₀ _) (regularized_two_point x y hr h) (by linarith : 0 ≤ r)
    rwa [← Real.rpow_mul h₀,show 1/r*r = 1 by field_simp [show r ≠ 0 by linarith],Real.rpow_one] at hh
  have h := le_of_tendsto_of_tendsto (f := fun δ : ℝ => ((δ+‖x+y‖^2)^r+(δ+‖x-y‖^2)^r)/2)
    (g := fun δ : ℝ => (δ+‖x‖^2+(2*r-1)*‖y‖^2)^r) (b := 𝓝[>] 0)
    (Continuous.tendsto (by fun_prop (disch := positivity)) 0 |>.mono_left nhdsWithin_le_nhds)
    (Continuous.tendsto (by fun_prop (disch := positivity)) 0 |>.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono (fun δ h => hδ δ h))
  simpa only [zero_add,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _),Nat.cast_ofNat,
    show 2*r = p by dsimp [r];ring] using h

end Capacity.Paper62
