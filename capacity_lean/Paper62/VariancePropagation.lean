import Paper62.SplitVariance

/-! Summing the rms joining errors over dyadic scales above the base horizon. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Capacity.Paper62

/-- The normalized rms of the two independent pieces stays between the two
child coefficients. An error in the joined rms then costs its size divided
by the square root of the whole length. -/
theorem split_coefficient_error (V : ℕ → ℝ) (pos : ∀ i, 0 ≤ V i) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) {b e r : ℝ} :
    let β (i : ℕ) := Real.sqrt (V i / i)
    |β p-b| ≤ e → |β q-b| ≤ e →
    |Real.sqrt (V (p+q))-Real.sqrt (V p+V q)| ≤ r →
    |β (p+q)-b| ≤ e + r/Real.sqrt ((p+q:ℕ):ℝ) := by
  intro β child₁ child₂ joined
  let n := p+q
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by dsimp [n]; omega)
  have mass (i : ℕ) (hi : 0 < i) : V i = (i:ℝ)*(β i)^2 := by
    dsimp [β]
    rw [Real.sq_sqrt (div_nonneg (pos i) (Nat.cast_nonneg i))]
    field_simp
  let z := Real.sqrt ((V p+V q)/n)
  have h₁ := abs_le.mp child₁
  have h₂ := abs_le.mp child₂
  have bn (i : ℕ) : 0 ≤ β i := Real.sqrt_nonneg _
  have average : |z-b| ≤ e := by
    apply abs_le.mpr
    have weights (c : ℝ) : (n:ℝ)*c^2 = (p:ℝ)*c^2+(q:ℝ)*c^2 := by dsimp [n]; push_cast; ring
    constructor
    · by_cases low : 0 ≤ b-e
      · have h : b-e ≤ z := by
          apply (Real.le_sqrt low (div_nonneg (add_nonneg (pos _) (pos _)) np.le)).mpr
          apply (le_div_iff₀ np).mpr
          rw [mul_comm,weights,mass p hp,mass q hq]
          exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low (by linarith : b-e ≤ β p) 2) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low (by linarith : b-e ≤ β q) 2) (Nat.cast_nonneg _))
        linarith
      · have zn : 0 ≤ z := Real.sqrt_nonneg _
        linarith
    · have upper : z ≤ b+e := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by linarith [bn p],(div_le_iff₀ np).mpr ?_⟩
        rw [mul_comm,weights,mass p hp,mass q hq]
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bn p) (by linarith : β p ≤ b+e) 2) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bn q) (by linarith : β q ≤ b+e) 2) (Nat.cast_nonneg _))
      linarith
  have distance : |β n-z| ≤ r/Real.sqrt n := by
    dsimp only [β,z]
    rw [Real.sqrt_div (pos _),Real.sqrt_div (add_nonneg (pos _) (pos _)),← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right joined (Real.sqrt_nonneg _)
  exact (abs_sub_le (β n) z b).trans (by linarith)

private theorem dyadic_rate {N m : ℕ} (hN : 0 < N) (k : ℕ) (hm : 2^k*N ≤ m) {a : ℝ} (ha : a ≤ 1/4) :
    (m:ℝ)^a/Real.sqrt m ≤ (N:ℝ)^(a-1/2)*(7/8:ℝ)^k := by
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have num : 0 < ((2^k*N:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by positivity) hN)
  have mp := num.trans_le (Nat.cast_le.mpr hm)
  have ratio : (2:ℝ)^(a-1/2) ≤ 7/8 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : a-1/2 ≤ -(1/4:ℝ))).trans
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (by norm_num) (by decide : 4 ≠ 0)).mp
    rw [← Real.rpow_natCast ((2:ℝ)^(-(1/4:ℝ))) 4,← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Real.sqrt_eq_rpow,← Real.rpow_sub mp]
  apply (Real.rpow_le_rpow_of_nonpos num (Nat.cast_le.mpr hm) (by linarith)).trans
  push_cast
  rw [Real.mul_rpow (by positivity) np.le,← Real.rpow_natCast (2:ℝ) k,← Real.rpow_mul (by norm_num),
    mul_comm (k:ℝ),Real.rpow_mul (by norm_num),Real.rpow_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) ratio k) (Real.rpow_nonneg np.le _)

/-- The full sum of absolute midpoint changes. Cancellation of successive
variance increments is unnecessary. -/
theorem dyadic_coefficient_variation (V : ℕ → ℝ) (pos : ∀ i, 0 ≤ V i)
    {N T : ℕ} (hN : 0 < N) {a : ℝ} (ha : a ≤ 1/4)
    (join : ∀ p q : ℕ, N < p+q → p+q ≤ T →
      |Real.sqrt (V (p+q))-Real.sqrt (V p+V q)| ≤ 2*((p+q:ℕ):ℝ)^a) (k : ℕ) (hk : 2^k*N ≤ T) :
    let β (i : ℕ) := Real.sqrt (V i / i)
    ∑ j ∈ Finset.range k, |β (2^(j+1)*N)-β (2^j*N)| ≤ 16*(N:ℝ)^(a-1/2) := by
  intro β
  let r := (N:ℝ)^(a-1/2)
  have rp : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have term (j : ℕ) (hj : j ∈ Finset.range k) : |β (2^(j+1)*N)-β (2^j*N)| ≤ 2*r*(7/8:ℝ)^j := by
    let m := 2^j*N
    have mp : 0 < m := Nat.mul_pos (by positivity) hN
    have Nle : N ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
    have eq : m+m=2^(j+1)*N := by dsimp [m]; ring
    have stop : m+m ≤ T := eq ▸ (Nat.mul_le_mul_right N
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.mem_range.mp hj))).trans hk
    have diff := split_coefficient_error V pos mp mp (b:=β m) (e:=0) (by simp [β]) (by simp [β]) (join m m (by omega) stop)
    have rate := dyadic_rate hN j (m:=m+m) (by change m ≤ m+m; omega) ha
    rw [← eq]
    change |β (m+m)-β m| ≤ _
    change |β (m+m)-β m| ≤ 0+_ at diff
    dsimp only [r]
    linarith only [diff,rate,show 2*((m+m:ℕ):ℝ)^a/Real.sqrt (m+m:ℕ) = 2*(((m+m:ℕ):ℝ)^a/Real.sqrt (m+m:ℕ)) by ring]
  apply (Finset.sum_le_sum term).trans
  have geom (i : ℕ) : ∑ j ∈ Finset.range i, (7/8:ℝ)^j = 8*(1-(7/8:ℝ)^i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [← Finset.mul_sum,geom]
  change _ ≤ 16*r
  nlinarith only [mul_nonneg rp (pow_nonneg (by norm_num : (0:ℝ) ≤ 7/8) k)]

/-- Balanced bisection gives the same uniform variance control at odd lengths.
It stops as soon as a child is in the base interval. -/
theorem all_length_coefficient_error (V : ℕ → ℝ) (pos : ∀ i, 0 ≤ V i)
    {N T : ℕ} (hN : 0 < N) {a b e : ℝ} (ha : a ≤ 1/4)
    (base : ∀ i, 0 < i → i ≤ N → |Real.sqrt (V i/i)-b| ≤ e)
    (join : ∀ p q : ℕ, N < p+q → p+q ≤ T →
      |Real.sqrt (V (p+q))-Real.sqrt (V p+V q)| ≤ 2*((p+q:ℕ):ℝ)^a) :
    ∀ m, 0 < m → m ≤ T → |Real.sqrt (V m/m)-b| ≤ e+16*(N:ℝ)^(a-1/2) := by
  let r := (N:ℝ)^(a-1/2)
  let bound (k : ℕ) := e+16*r*(1-(7/8:ℝ)^k)
  have rp : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have incr (k : ℕ) : bound (k+1) = bound k+2*r*(7/8:ℝ)^k := by simp only [bound,pow_succ]; ring
  have band (k : ℕ) : ∀ m, 0 < m → m ≤ T → m ≤ 2^k*N → |Real.sqrt (V m/m)-b| ≤ bound k := by
    induction k with
    | zero => intro m hm _ fit; simpa [bound] using base m hm (by simpa using fit)
    | succ k ih =>
      intro m hm stop fit
      rw [incr]
      by_cases old : m ≤ 2^k*N
      · exact (ih m hm stop old).trans (le_add_of_nonneg_right (by positivity))
      let p := m/2
      let q := m-p
      have cap : m ≤ 2*(2^k*N) := by simpa only [pow_succ',Nat.mul_assoc] using fit
      have Nm : N ≤ 2^k*N := Nat.le_mul_of_pos_left _ (by positivity)
      have lp : 0 < p := by dsimp [p]; omega
      have lq : 0 < q := by dsimp [q,p]; omega
      have sum : p+q=m := by dsimp [q,p]; omega
      have d₁ := ih p lp (by omega) (by dsimp [p]; omega)
      have d₂ := ih q lq (by omega) (by dsimp [q,p]; omega)
      have err := split_coefficient_error V pos lp lq d₁ d₂ (join p q (by omega) (by omega))
      rw [sum] at err
      have rate := dyadic_rate hN k (le_of_lt (lt_of_not_ge old)) ha
      apply err.trans (add_le_add le_rfl ?_)
      change 2*(m:ℝ)^a/Real.sqrt m ≤ 2*((N:ℝ)^(a-1/2))*(7/8:ℝ)^k
      linarith only [rate,show 2*(m:ℝ)^a/Real.sqrt m = 2*((m:ℝ)^a/Real.sqrt m) by ring]
  intro m hm stop
  have fit : m ≤ 2^m*N := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hN)
  apply (band m m hm stop fit).trans
  change e+16*r*(1-(7/8:ℝ)^m) ≤ e+16*r
  nlinarith only [mul_nonneg rp (pow_nonneg (by norm_num : (0:ℝ) ≤ 7/8) m)]

end Capacity.Paper62
