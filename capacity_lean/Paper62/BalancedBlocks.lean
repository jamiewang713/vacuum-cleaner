import Paper62.SparseOccupation

/-! The balanced cuts and four disjoint groups used on page 5. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Function

namespace Capacity.Paper62

theorem exists_balanced_cuts {k n : ℕ} (hk : 0 < k) :
    ∃ t : ℕ → ℕ, Monotone t ∧ t 0 = 0 ∧ t k = n ∧
      ∀ i, n/k ≤ t (i+1)-t i ∧ t (i+1)-t i ≤ n/k+1 := by
  let t := fun i : ℕ => i*(n/k) + min i (n%k)
  refine ⟨t, (fun i j hij => Nat.add_le_add (Nat.mul_le_mul_right _ hij) (min_le_min_right _ hij)),
    by simp [t], ?_, ?_⟩
  · simp [t, min_eq_right (Nat.mod_lt n hk).le, Nat.div_add_mod]
  · intro i
    dsimp [t]
    rw [Nat.add_mul, Nat.one_mul]
    generalize n/k = m
    generalize n%k = b
    omega

theorem exists_four_block_groups (k : ℕ) :
    ∃ G : Fin 4 → Finset (Fin k), Pairwise (Disjoint on G) ∧ ∀ j, (G j).card = k/4 := by
  let f (j : Fin 4) (i : Fin (k/4)) : Fin k := ⟨j.val*(k/4)+i.val, by
    have h₁ := Nat.mul_le_mul_right (k/4) (show j.val+1 ≤ 4 from j.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h₁
    have h₂ := Nat.mul_div_le k 4
    omega⟩
  let G := fun j => Finset.univ.image (f j)
  refine ⟨G, ?_, ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hz'
    have heq := congrArg Fin.val he
    change j.val*(k/4)+b.val = i.val*(k/4)+a.val at heq
    rcases lt_or_gt_of_ne hij with h | h
    · have hh := Nat.mul_le_mul_right (k/4) (show i.val+1 ≤ j.val from h)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
    · have hh := Nat.mul_le_mul_right (k/4) (show j.val+1 ≤ i.val from h)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
  · intro j
    have hinj : Function.Injective (f j) := by
      intro a b h
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val h)
    simp [G, Finset.card_image_of_injective _ hinj]

/-- Rounding the block lengths costs at most a factor two in the length and
the estimated cumulative join error stays on the prescribed physical scale. -/
theorem balanced_block_radius {n k : ℕ} (hk : 0 < k) (hkn : 2*k ≤ n)
    {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    4*(a*s+k*(2*(1.05*a)*k))/(a*Real.sqrt (n/k : ℕ)/6) ≤
      96*Real.sqrt k*(s+k^2)/Real.sqrt n := by
  let m := n/k
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hmod := Nat.mod_lt n hk
  have he := Nat.div_add_mod n k
  have hn : n ≤ (k*m)*2 := by
    have hmul := Nat.mul_le_mul_left k hm
    change k*m+n%k = n at he
    omega
  have hn' : (n : ℝ) ≤ (k:ℝ)*m*2 := by exact_mod_cast hn
  have hm₀ : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hn₀ : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  change 4*(a*s+k*(2*(1.05*a)*k))/(a*Real.sqrt m/6) ≤ _
  rw [div_le_div_iff₀ (by positivity) hn₀]
  calc
    _ ≤ 4*(a*s+k*(2*(1.05*a)*k)) * (Real.sqrt 2 * Real.sqrt k * Real.sqrt m) := by
      gcongr
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg k),
        Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    _ ≤ 4*(a*s+k*(2*(1.05*a)*k)) * ((3/2)*Real.sqrt k*Real.sqrt m) := by
      gcongr
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    _ ≤ _ := by
      have hmul := mul_nonneg (mul_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg k))
        (Real.sqrt_nonneg m)) (by positivity : 0 ≤ (k : ℝ)^2)
      have hs' := mul_nonneg (mul_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg k))
        (Real.sqrt_nonneg m)) hs
      nlinarith only [hmul,hs']

/-- Numerical failure terms for the balanced partition at every positive
time in the prescribed base horizon for which the partition is used. -/
theorem balanced_block_failures {d n k N : ℕ} (hd : 4 ≤ d) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hkn : k ≤ n) (hk : 32768*(d : ℝ)*Real.log (2*n) ≤ k)
    (hH : (d : ℝ) ≤ Real.log (4*N)) :
    (k : ℝ)*((1/2 : ℝ)^k + 2*Real.exp (-2*(Real.log (4*N))^8)) +
      4*(535/536 : ℝ)^(k/4) ≤ 2*((2*(n : ℝ))^(2*d))⁻¹ := by
  let L := Real.log (2*n)
  let H := Real.log (4*N)
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hL : 1/2 ≤ L := by
    have h₁ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 2*(n : ℝ) by linarith)
    dsimp [L]; linarith [Real.log_two_gt_d9]
  have hLH : L ≤ H := Real.log_le_log (by positivity) (by
    have : (n : ℝ) ≤ N := by exact_mod_cast hnN
    linarith)
  have hH' : (4 : ℝ) ≤ H := hd'.trans hH
  have hw : 0 ≤ (d : ℝ)*L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  change 32768*(d : ℝ)*L ≤ k at hk
  have h₈ : 8 ≤ k := by
    have hh := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    exact_mod_cast (show (8 : ℝ) ≤ k by linarith)
  have hdiv : k ≤ 8*(k/4) := by omega
  have hdiv' : (k : ℝ) ≤ 8*((k/4 : ℕ) : ℝ) := by exact_mod_cast hdiv
  let z := Real.exp (-4*((d : ℝ)*L))
  have hz := Real.exp_pos (-4*((d : ℝ)*L))
  have htail (p b : ℝ) (m : ℕ) (hp : 0 ≤ p) (hpb : p ≤ Real.exp (-b))
      (hm : 4*((d : ℝ)*L) ≤ m*b) : p^m ≤ z := by
    apply (pow_le_pow_left₀ hp hpb m).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have h₁ : (1/2 : ℝ)^k ≤ z := htail _ (1/2) k (by norm_num)
    (by linarith [Real.add_one_le_exp (-(1/2 : ℝ))]) (by linarith)
  have h₂ : (535/536 : ℝ)^(k/4) ≤ z := htail _ (1/536) _ (by norm_num)
    (by linarith [Real.add_one_le_exp (-(1/536 : ℝ))]) (by linarith)
  have h₃ : Real.exp (-2*H^8) ≤ z := by
    apply Real.exp_le_exp.mpr
    have hdL : (d : ℝ)*L ≤ H*H := mul_le_mul hH hLH (by linarith) (by linarith)
    have h₆ : (2 : ℝ) ≤ H^6 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hH' 6
      norm_num at this; linarith
    have hh := mul_le_mul_of_nonneg_left h₆ (sq_nonneg H)
    rw [show H^8 = H^2*H^6 by ring]
    linarith
  have hcoef : (k : ℝ)*3+4 ≤ 2*Real.exp (2*((d : ℝ)*L)) := by
    have hh : (2*(n : ℝ))^2 ≤ Real.exp (2*((d : ℝ)*L)) := by
      rw [← Real.exp_log (show 0 < 2*(n : ℝ) by positivity), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      change (2 : ℝ)*L ≤ 2*((d : ℝ)*L)
      nlinarith only [mul_nonneg (show 0 ≤ (d : ℝ)-1 by linarith) (show 0 ≤ L by linarith)]
    nlinarith [sq_nonneg ((n : ℝ)-1)]
  have hEq : Real.exp (-(2*((d : ℝ)*L))) = ((2*(n : ℝ))^(2*d))⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_log (show 0 < 2*(n : ℝ) by positivity), ← Real.exp_nat_mul]
    dsimp [L]; push_cast; ring_nf
  calc
    _ ≤ (k : ℝ)*(z+2*z) + 4*z := by gcongr
    _ = (k*3+4)*z := by ring
    _ ≤ (2*Real.exp (2*((d : ℝ)*L)))*z := mul_le_mul_of_nonneg_right hcoef hz.le
    _ = _ := by
      rw [mul_assoc, show Real.exp (2*((d : ℝ)*L))*z = Real.exp (-(2*((d : ℝ)*L))) by
        dsimp [z]; rw [← Real.exp_add]; congr 1; ring, hEq]

end Capacity.Paper62
