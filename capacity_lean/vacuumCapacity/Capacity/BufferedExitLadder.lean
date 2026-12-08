import Capacity.EarlyLastExit
import Capacity.BufferedLastExit
import Capacity.SquareRootJumpScales
import Capacity.LocalExitScales

/-! Nested finite last exits provide distinct indices and a deterministic
clearance margin from the original capacity obstacle. No last exit is
treated as a stopping time. All suffix conclusions retain their horizon. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

theorem lastExitWithin_mono {X : Type*} (v : ℕ → X) {E F : Set X}
    (hEF : E ⊆ F) (J : ℕ) : lastExitWithin v E J ≤ lastExitWithin v F J := by
  apply lastExitWithin_le_of_no_late_visits _ _ _ _ (lastExitWithin_pos _ _ _)
  intro n hn hJ hmem
  exact no_return_after_lastExitWithin hn hJ (hEF hmem)

theorem lastExitWithin_strict_of_separated_levels {d : ℕ} (v : Path d)
    (A : Set (Space d)) {J : ℕ} {c₁ c₂ b : ℝ}
    (hc₁ : 0 ≤ c₁) (hb : 0 ≤ b) (hgap : c₁ + b ≤ c₂)
    (hstart : v 0 ∈ A)
    (hJ : lastExitWithin v (cthickening c₂ A) J ≤ J)
    (hstep : ∀ n < J, dist (v n) (v (n + 1)) ≤ b) :
    lastExitWithin v (cthickening c₁ A) J < lastExitWithin v (cthickening c₂ A) J := by
  have hm := lastExitWithin_mono v (cthickening_mono (by linarith : c₁ ≤ c₂) A) J
  apply lt_of_le_of_ne hm
  intro heq
  let θ := lastExitWithin v (cthickening c₁ A) J
  have hpos : 0 < θ := lastExitWithin_pos _ _ _
  have htJ : θ ≤ J := hm.trans hJ
  have hprev := lastExitWithin_predecessor_mem (H := J)
    (self_subset_cthickening A hstart : v 0 ∈ cthickening c₁ A)
  have hjump : dist (v (θ - 1)) (v θ) ≤ b := by
    simpa only [Nat.sub_add_cancel hpos] using hstep (θ - 1) (by omega)
  have hmem := mem_larger_cthickening_of_short_step hb hc₁ hprev hjump
  have hmem₂ : v θ ∈ cthickening c₂ A :=
    cthickening_mono (by linarith : b + c₁ ≤ c₂) A hmem
  exact no_return_after_lastExitWithin heq.ge htJ hmem₂

theorem buffered_lastExit_clearance {d : ℕ} (v : Path d) (A : Set (Space d))
    {L a c : ℝ} {J k : ℕ} {z : Space d}
    (ha : 0 ≤ a) (haL : a ≤ L) (hc : L - a / 2 ≤ c)
    (hk : lastExitWithin v (cthickening c A) J ≤ k) (hkJ : k ≤ J)
    (herror : dist (v k) z ≤ a / 4) :
    ENNReal.ofReal (a / 4) < infEDist z (cthickening (L - a) A) := by
  have hout := no_return_after_lastExitWithin hk hkJ
  have hclear : ENNReal.ofReal ((L - a) + 2 * (a / 4)) < infEDist (v k) A := by
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith : (L - a) + 2 * (a / 4) ≤ c))
    exact lt_of_not_ge hout
  exact buffered_clearance_transfer (by linarith : 0 ≤ L - a) (by positivity)
    (le_refl (L - a)) hclear herror

theorem buffered_lastExit_annular_endpoint {d : ℕ} (v : Path d) (A : Set (Space d))
    {L a b c : ℝ} {J N : ℕ} (ha : 0 ≤ a) (haL : a ≤ L) (hb : 0 ≤ b)
    (hc : L - a / 2 ≤ c) (hcL : c + b ≤ L) (hstart : v 0 ∈ A)
    (hN : lastExitWithin v (cthickening c A) J ≤ N) (hNJ : N ≤ J)
    (hstep : ∀ n < N, dist (v n) (v (n + 1)) ≤ b) :
    v (lastExitWithin v (cthickening c A) J) ∈
      cthickening L A \ cthickening (L - a) A := by
  let θ := lastExitWithin v (cthickening c A) J
  have hpos : 0 < θ := lastExitWithin_pos _ _ _
  have hprev := lastExitWithin_predecessor_mem (H := J)
    (self_subset_cthickening A hstart : v 0 ∈ cthickening c A)
  have hjump : dist (v (θ - 1)) (v θ) ≤ b := by
    simpa only [Nat.sub_add_cancel hpos] using hstep (θ - 1) (by omega)
  have hmem := mem_larger_cthickening_of_short_step hb (by linarith : 0 ≤ c) hprev hjump
  refine ⟨cthickening_mono (by linarith : b + c ≤ L) A hmem, ?_⟩
  intro hbad
  exact no_return_after_lastExitWithin le_rfl (hN.trans hNJ)
    (cthickening_mono (by linarith : L - a ≤ c) A hbad)

theorem Parameters.buffered_lastExit_early_transfer {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (v : Path d) (A : Set (Space d)) {c : ℝ} {J n k : ℕ} {z : Space d}
    (hc : p.L - p.a / 2 ≤ c) (hk : lastExitWithin v (cthickening c A) J ≤ k)
    (hkJ : k ≤ J) (hclock : (n : ℝ) + k ≤ p.r ^ 2)
    (herror : dist (v k) z ≤ ((n : ℝ) + k) ^ (3 * p.xi)) :
    ENNReal.ofReal (p.a / 4) < infEDist z (p.obstacle A) := by
  have hbuf := p.chosen_buffer_bounds hp
  change 0 < p.L / (5 * (d : ℝ)) ∧ _ at hbuf
  have ha0 : 0 ≤ p.a := by rw [ha]; exact hbuf.1.le
  have haL : p.a ≤ p.L := by
    have hh := hbuf.2.2
    change p.L / 2 ≤ p.L - p.L / (5 * (d : ℝ)) at hh
    rw [ha]
    linarith [zero_le_one.trans (p.admissible_scale_bounds hp).2.1]
  have he : dist (v k) z ≤ p.a / 4 := by
    apply (herror.trans (p.local_concatenation_error_le_quarter_sqrt hp hd hclock)).trans
    have hs := p.sqrt_L_le_quarter_buffer hp hd ha
    linarith
  exact buffered_lastExit_clearance v A ha0 haL hc hk hkJ he

theorem Parameters.early_suffix_coupling_clock {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {t s : ℕ} (ht : t ≤ p.localExitTime)
    (hs : (s : ℝ) ≤ p.r ^ 2 / 2) : (t : ℝ) + (t + s : ℕ) ≤ p.r ^ 2 := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hr16 : 16 ≤ p.r := by
    have := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  have hroot : 4 ≤ Real.sqrt p.r := by
    have h := Real.sqrt_le_sqrt hr16
    norm_num at h
    exact h
  have heq : p.r ^ (3 / 2 : ℝ) = p.r * Real.sqrt p.r := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have htime : (t : ℝ) ≤ p.r * Real.sqrt p.r := by
    have htR : (t : ℝ) ≤ (p.localExitTime : ℝ) := by exact_mod_cast ht
    have hf : (p.localExitTime : ℝ) ≤ p.r ^ (3 / 2 : ℝ) := Nat.floor_le (by positivity)
    exact htR.trans (by simpa only [heq] using hf)
  have hrootSq := Real.sq_sqrt hr.le
  have hbound : 4 * Real.sqrt p.r ≤ p.r := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hbound hr.le
  push_cast
  nlinarith

theorem Parameters.buffered_lastExit_early_suffix {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (v : Path d) (A : Set (Space d)) {c : ℝ} {J s : ℕ} {z : Space d}
    (hc : p.L - p.a / 2 ≤ c)
    (ht : lastExitWithin v (cthickening c A) J ≤ p.localExitTime)
    (hs : (s : ℝ) ≤ p.r ^ 2 / 2)
    (hJ : lastExitWithin v (cthickening c A) J + s ≤ J)
    (herror : dist (v (lastExitWithin v (cthickening c A) J + s)) z ≤
      ((lastExitWithin v (cthickening c A) J : ℝ) +
        (lastExitWithin v (cthickening c A) J + s : ℕ)) ^ (3 * p.xi)) :
    ENNReal.ofReal (p.a / 4) < infEDist z (p.obstacle A) :=
  p.buffered_lastExit_early_transfer hp hd ha v A hc (Nat.le_add_right _ _) hJ
    (p.early_suffix_coupling_clock hp ht hs) herror

end Capacity
