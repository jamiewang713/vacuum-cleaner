import Paper62.EntranceDoublingStep

/-! Selection of the last dyadic depth and the remaining integer clock in Lemma 6.2. -/
noncomputable section
namespace Capacity.Paper62

theorem entrance_final_depth {d a₀ : ℕ} (hd : 0<d) (ha : 0<a₀) {s K : ℝ} (hK : 1≤K)
    (enough : 100*K^2*d*a₀ ≤ s) :
    ∃ i : ℕ, let a := 2^i*a₀
      100*(K*Real.sqrt d)^2*(a:ℝ) ≤ s ∧ s < 200*K^2*d*(a:ℝ) ∧ (2:ℝ)^i ≤ s := by
  let b := 100*K^2*d*a₀
  have kp : 0<K := zero_lt_one.trans_le hK
  have bp : 0<b := by dsimp only [b]; positivity
  obtain ⟨i,lo,hi⟩ := exists_nat_pow_near ((one_le_div bp).mpr enough) (by norm_num : (1:ℝ)<2)
  refine ⟨i,?_⟩
  intro a
  have ac : (a:ℝ)=(2:ℝ)^i*a₀ := by dsimp only [a]; push_cast; rfl
  have lower := (le_div_iff₀ bp).mp lo
  have upper := (div_lt_iff₀ bp).mp hi
  rw [pow_succ] at upper
  rw [ac,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  dsimp only [b] at lower upper
  have b1 : 1≤b := by
    dsimp only [b]
    have d1 : (1:ℝ)≤d := by exact_mod_cast hd
    have a1 : (1:ℝ)≤a₀ := by exact_mod_cast ha
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)) d1) a1
  exact ⟨by linarith only [lower],by linarith only [upper],
    (le_mul_of_one_le_right (by positivity : 0≤(2:ℝ)^i) b1).trans lower⟩

theorem entrance_terminal_clock {d a : ℕ} (hd : 0<d) (ha : 0<a) {s K : ℝ} (hK : 1≤K)
    (low : 100*(K*Real.sqrt d)^2*(a:ℝ) ≤ s) (high : s < 200*K^2*d*(a:ℝ)) :
    let n := 1+a^2
    let T := ⌈s^2⌉₊-n
    0<T ∧ n+T=⌈s^2⌉₊ ∧ s ≤ 2*Real.sqrt T ∧ (1/(6400*K^2))*Real.sqrt T/d ≤ (a:ℝ)/16 := by
  intro n T
  have kp : 0<K := zero_lt_one.trans_le hK
  have d1 : (1:ℝ)≤d := by exact_mod_cast hd
  have dp := zero_lt_one.trans_le d1
  have a1 : (1:ℝ)≤a := by exact_mod_cast ha
  have ap := zero_lt_one.trans_le a1
  have big : 100*(a:ℝ) ≤ s := by
    have k1 := one_le_mul_of_one_le_of_one_le hK (Real.one_le_sqrt.mpr d1)
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ k1 (n:=2)) ap.le,low]
  have sp : 0<s := by linarith only [big,ap]
  have round := Nat.le_ceil (s^2)
  have upper := (Nat.ceil_lt_add_one (sq_nonneg s))
  have sq := pow_le_pow_left₀ (by positivity : 0≤100*(a:ℝ)) big 2
  have a2 : 1≤(a:ℝ)^2 := one_le_pow₀ a1
  have ncast : (n:ℝ)=1+(a:ℝ)^2 := by dsimp only [n]; push_cast; rfl
  have less : n < ⌈s^2⌉₊ := by
    exact_mod_cast (show (n:ℝ)<(⌈s^2⌉₊:ℝ) by linarith only [sq,a2,ncast,round])
  have tcast : (T:ℝ)=(⌈s^2⌉₊:ℝ)-(1+(a:ℝ)^2) := by
    dsimp only [T]; rw [Nat.cast_sub less.le,ncast]
  have root := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) T)
  have troot := Real.sqrt_nonneg (T:ℝ)
  have rlow : s ≤ 2*Real.sqrt T := by
    nlinarith only [root,troot,sq,round,a2,tcast,sq_nonneg (s-2*Real.sqrt T),sp]
  have rhigh : Real.sqrt T ≤ 2*s := by
    nlinarith only [root,upper,tcast,sq_nonneg (a:ℝ),sq_nonneg (Real.sqrt T-2*s),sp,troot]
  refine ⟨Nat.sub_pos_of_lt less,by dsimp only [T]; omega,rlow,?_⟩
  rw [div_le_iff₀ dp,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  nlinarith only [rhigh,high]

end Capacity.Paper62

