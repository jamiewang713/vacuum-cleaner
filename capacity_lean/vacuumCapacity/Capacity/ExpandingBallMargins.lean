import Capacity.Definitions
import Mathlib.Tactic

/-! Deterministic error margins for the growing local exclusion radius.
Clock bounds are explicit; this file does not identify distinct restart clocks. -/

noncomputable section
namespace Capacity

theorem expanding_error_early {r b s α q : ℝ} (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hα : 0 ≤ α) (hαmax : α ≤ 2 / 5)
    (hq : 0 ≤ q) (hbmax : b ≤ q * r ^ 2) (hsmax : s ≤ r ^ (5 / 2 : ℝ)) :
    (b + s) ^ α ≤ (q + 1) * r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpow : r ^ (2 : ℕ) ≤ r ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hbase : b + s ≤ (q + 1) * r ^ (5 / 2 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hpow hq]
  have hbase1 : 1 ≤ (q + 1) * r ^ (5 / 2 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hr (by norm_num))
  have hproduct : ((q + 1) * r ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) =
      (q + 1) ^ (2 / 5 : ℝ) * r := by
    rw [Real.mul_rpow (by linarith : 0 ≤ q + 1) (by positivity), ← Real.rpow_mul hr0.le]
    norm_num
  calc
    _ ≤ ((q + 1) * r ^ (5 / 2 : ℝ)) ^ α :=
      Real.rpow_le_rpow (by positivity) hbase hα
    _ ≤ ((q + 1) * r ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 hαmax
    _ = (q + 1) ^ (2 / 5 : ℝ) * r := hproduct
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)) hr0.le

theorem expanding_error_late {r b s α q : ℝ} (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hαmax : α ≤ 2 / 5)
    (hq : 0 ≤ q) (hbmax : b ≤ q * r ^ 2) (hsmin : r ^ (5 / 2 : ℝ) ≤ s) :
    r ≤ s ^ (2 / 5 : ℝ) ∧ (b + s) ^ α ≤ (q + 1) * s ^ (2 / 5 : ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs1 : 1 ≤ s := (Real.one_le_rpow hr (by norm_num : (0 : ℝ) ≤ 5 / 2)).trans hsmin
  have hr2 : r ^ (2 : ℕ) ≤ s := by
    apply le_trans _ hsmin
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hbase : b + s ≤ (q + 1) * s := by nlinarith [mul_le_mul_of_nonneg_left hr2 hq]
  have hbase1 : 1 ≤ (q + 1) * s := one_le_mul_of_one_le_of_one_le (by linarith) hs1
  constructor
  · have h := Real.rpow_le_rpow (by positivity : 0 ≤ r ^ (5 / 2 : ℝ)) hsmin (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul hr0.le] at h
    norm_num at h
    exact h
  · calc
      _ ≤ ((q + 1) * s) ^ α := Real.rpow_le_rpow (by positivity) hbase hα
      _ ≤ ((q + 1) * s) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase1 hαmax
      _ = (q + 1) ^ (2 / 5 : ℝ) * s ^ (2 / 5 : ℝ) :=
        Real.mul_rpow (by linarith) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)) (by positivity)

theorem Parameters.local_exclusion_error_exponents {d : ℕ} (p : Parameters d) (hd : 1 ≤ d) :
    0 ≤ 1 / 3 + 5 * p.xi ∧ 1 / 3 + 5 * p.xi ≤ (2 / 5 : ℝ) ∧
      0 ≤ 3 * p.xi ∧ 3 * p.xi ≤ (2 / 5 : ℝ) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hxi0 : 0 ≤ p.xi := by unfold xi; positivity
  have hxi : p.xi ≤ (1 / 100 : ℝ) := by
    unfold xi
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨by positivity, by linarith, by positivity, by linarith⟩

/-- Both discrepancies can be absorbed in a radius-eight early exclusion ball.
The Brownian clock has offset at most r², and the concatenation clock has
offset at most 2r². The late exclusion radius is eight times s^(2/5). -/
theorem Parameters.local_exclusion_error_radius {d : ℕ} (p : Parameters d)
    (hd : 1 ≤ d) (hr : 1 ≤ p.r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hamax : a ≤ p.r ^ 2) (hbmax : b ≤ 2 * p.r ^ 2) (s : ℕ) :
    3 * p.r + (a + s) ^ (1 / 3 + 5 * p.xi) + (b + s) ^ (3 * p.xi) ≤
      if s ≤ ⌊p.r ^ (5 / 2 : ℝ)⌋₊ then 8 * p.r else 8 * (s : ℝ) ^ (2 / 5 : ℝ) := by
  obtain ⟨hα0, hα, hγ0, hγ⟩ := p.local_exclusion_error_exponents hd
  split_ifs with hs
  · have hsmax : (s : ℝ) ≤ p.r ^ (5 / 2 : ℝ) :=
      (by exact_mod_cast hs : (s : ℝ) ≤ (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h₁ := expanding_error_early hr ha (show (0 : ℝ) ≤ s by positivity) hα0 hα
      (by norm_num : (0 : ℝ) ≤ 1) (by simpa using hamax) hsmax
    have h₂ := expanding_error_early hr hb (show (0 : ℝ) ≤ s by positivity) hγ0 hγ
      (by norm_num : (0 : ℝ) ≤ 2) hbmax hsmax
    linarith
  · have hsmin : p.r ^ (5 / 2 : ℝ) ≤ (s : ℝ) := by
      have hf := Nat.lt_floor_add_one (p.r ^ (5 / 2 : ℝ))
      have hi : (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ s := by exact_mod_cast (show ⌊p.r ^ (5 / 2 : ℝ)⌋₊ + 1 ≤ s by omega)
      linarith
    have h₁ := expanding_error_late hr ha hα0 hα (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa using hamax) hsmin
    have h₂ := expanding_error_late hr hb hγ0 hγ (by norm_num : (0 : ℝ) ≤ 2) hbmax hsmin
    linarith

theorem Parameters.local_exclusion_transfer {d : ℕ} (p : Parameters d)
    (hd : 1 ≤ d) (hr : 1 ≤ p.r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hamax : a ≤ p.r ^ 2) (hbmax : b ≤ 2 * p.r ^ 2) (s : ℕ)
    (B W V center : Space d)
    (hBW : dist B W ≤ (a + s) ^ (1 / 3 + 5 * p.xi))
    (hWV : dist W V ≤ (b + s) ^ (3 * p.xi))
    (hfar : (if s ≤ ⌊p.r ^ (5 / 2 : ℝ)⌋₊ then 8 * p.r else
      8 * (s : ℝ) ^ (2 / 5 : ℝ)) < dist B center) :
    3 * p.r < dist V center := by
  have hmargin := p.local_exclusion_error_radius hd hr ha hb hamax hbmax s
  have htriangle := dist_triangle B W center
  have htriangle' := dist_triangle W V center
  linarith

/-- A route obtained by restarting at a common deterministic time incurs
two concatenation discrepancies when transferred to another candidate suffix. -/
theorem Parameters.local_exclusion_three_error_radius {d : ℕ} (p : Parameters d)
    (hd : 1 ≤ d) (hr : 1 ≤ p.r) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hamax : a ≤ p.r ^ 2) (hbmax : b ≤ 2 * p.r ^ 2) (hcmax : c ≤ 2 * p.r ^ 2) (s : ℕ) :
    3 * p.r + (a + s) ^ (1 / 3 + 5 * p.xi) + (b + s) ^ (3 * p.xi) +
      (c + s) ^ (3 * p.xi) ≤
      if s ≤ ⌊p.r ^ (5 / 2 : ℝ)⌋₊ then 12 * p.r else 12 * (s : ℝ) ^ (2 / 5 : ℝ) := by
  have hbase := p.local_exclusion_error_radius hd hr ha hb hamax hbmax s
  obtain ⟨_, _, hγ0, hγ⟩ := p.local_exclusion_error_exponents hd
  split_ifs at hbase ⊢ with hs
  · have hsmax : (s : ℝ) ≤ p.r ^ (5 / 2 : ℝ) :=
      (by exact_mod_cast hs : (s : ℝ) ≤ (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hthird := expanding_error_early hr hc (show (0 : ℝ) ≤ s by positivity) hγ0 hγ
      (by norm_num : (0 : ℝ) ≤ 2) hcmax hsmax
    linarith
  · have hsmin : p.r ^ (5 / 2 : ℝ) ≤ (s : ℝ) := by
      have hf := Nat.lt_floor_add_one (p.r ^ (5 / 2 : ℝ))
      have hi : (⌊p.r ^ (5 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ s := by
        exact_mod_cast (show ⌊p.r ^ (5 / 2 : ℝ)⌋₊ + 1 ≤ s by omega)
      linarith
    have hthird := expanding_error_late hr hc hγ0 hγ (by norm_num : (0 : ℝ) ≤ 2) hcmax hsmin
    linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ s by positivity) (2 / 5 : ℝ)]

theorem Parameters.local_exclusion_three_error_transfer {d : ℕ} (p : Parameters d)
    (hd : 1 ≤ d) (hr : 1 ≤ p.r) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hamax : a ≤ p.r ^ 2) (hbmax : b ≤ 2 * p.r ^ 2) (hcmax : c ≤ 2 * p.r ^ 2) (s : ℕ)
    (B W X V center : Space d)
    (hBW : dist B W ≤ (a + s) ^ (1 / 3 + 5 * p.xi))
    (hWX : dist W X ≤ (b + s) ^ (3 * p.xi))
    (hXV : dist X V ≤ (c + s) ^ (3 * p.xi))
    (hfar : (if s ≤ ⌊p.r ^ (5 / 2 : ℝ)⌋₊ then 12 * p.r else
      12 * (s : ℝ) ^ (2 / 5 : ℝ)) < dist B center) :
    3 * p.r < dist V center := by
  have hmargin := p.local_exclusion_three_error_radius hd hr ha hb hc hamax hbmax hcmax s
  have htriangle := dist_triangle B W center
  have htriangle' := dist_triangle W X center
  have htriangle'' := dist_triangle X V center
  linarith

/-- Global time t+u is read at common-restart time s=t+u-N.
In particular, s never exceeds the candidate suffix time u. -/
theorem candidate_suffix_route_clock {r : ℝ} {t N u : ℕ}
    (ht : t ≤ N) (hN : (N : ℝ) ≤ r ^ 2 / 2) (hu : 40 * r ^ 2 ≤ (u : ℝ)) :
    N ≤ t + u ∧ 30 * r ^ 2 ≤ ((t + u - N : ℕ) : ℝ) ∧ t + u - N ≤ u ∧
      N + (t + u) = 2 * N + (t + u - N) ∧
      t + (t + u) = (t + N) + (t + u - N) ∧
      ((2 * N : ℕ) : ℝ) ≤ r ^ 2 ∧ ((t + N : ℕ) : ℝ) ≤ r ^ 2 := by
  have hNuR : (N : ℝ) ≤ u := by nlinarith [sq_nonneg r]
  have hNu : N ≤ u := by exact_mod_cast hNuR
  have hNt : N ≤ t + u := by omega
  have heq : (t + u - N : ℕ) + N = t + u := Nat.sub_add_cancel hNt
  have heqR : ((t + u - N : ℕ) : ℝ) + N = (t : ℝ) + u := by exact_mod_cast heq
  have htR : (t : ℝ) ≤ N := by exact_mod_cast ht
  refine ⟨hNt, ?_, by omega, by omega, by omega, ?_, ?_⟩
  · nlinarith [show (0 : ℝ) ≤ t by positivity, sq_nonneg r]
  · push_cast; linarith
  · push_cast; linarith

theorem candidate_inner_route_clock {R : ℝ} {t N u : ℕ}
    (ht : t ≤ N) (hN : (N : ℝ) ≤ R ^ 2 / 2) (hu : R ^ 2 ≤ (u : ℝ)) :
    N ≤ t + u ∧ R ^ 2 / 2 ≤ ((t + u - N : ℕ) : ℝ) ∧ t + u - N ≤ u := by
  have hNuR : (N : ℝ) ≤ u := by nlinarith [sq_nonneg R]
  have hNu : N ≤ u := by exact_mod_cast hNuR
  have hNt : N ≤ t + u := by omega
  have heq : (t + u - N : ℕ) + N = t + u := Nat.sub_add_cancel hNt
  have heqR : ((t + u - N : ℕ) : ℝ) + N = (t : ℝ) + u := by exact_mod_cast heq
  refine ⟨hNt, ?_, by omega⟩
  linarith [show (0 : ℝ) ≤ t by positivity]

end Capacity
