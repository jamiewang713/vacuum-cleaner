import Paper62.EntranceTolerances
import Paper62.EntranceTerminalBudget

/-! Fit every dyadic entrance cut and the terminal cut into the uniform comparison estimate. -/
noncomputable section
open MeasureTheory Filter
namespace Capacity.Paper62

theorem entrance_segment_ranges {K c C : ℝ} (k1 : 1≤K) (cp : 0<c) (Cp : 0<C) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
      (s : ℝ), (d:ℝ)^100 ≤ s →
      (∀ n T : ℕ, 2≤n → 2≤T → let m := n+T
        d^40≤m → m≤⌈s^2⌉₊ → m≤n^2 → m≤T^2 →
        entranceComparison μ cfg n T ((m:ℝ)^(0.49:ℝ)) (C*Real.exp (-c*(Real.log m)^2))) →
      let a : ℕ → ℕ := fun i => 2^i*d^20
      let n : ℕ → ℕ := fun i => 1+(a i)^2
      (∀ i : ℕ, 100*K^2*d*(a (i+1):ℝ) ≤ s → entranceComparison μ cfg (n i) (3*(a i)^2)
        ((a i:ℝ)/100) (C*Real.exp (-c*(Real.log (a i))^2))) ∧
      (∀ i : ℕ, 100*K^2*d*(a i:ℝ) ≤ s → s < 200*K^2*d*(a i:ℝ) →
        entranceComparison μ cfg (n i) (⌈s^2⌉₊-n i) ((a i:ℝ)/16) (C*Real.exp (-c*(Real.log s)^2))) := by
  filter_upwards [entrance_tolerances K k1,eventually_ge_atTop 100] with d tol large
  intro Ω _ μ cfg s huge cmp a n
  have hd : 0<d := by omega
  have d1 : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have d100 : (100:ℝ) ≤d := by exact_mod_cast large
  have root : 1≤K^2*(d:ℝ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ k1) d1
  have s100 := d100.trans ((le_self_pow₀ d1 (by decide : 100≠0)).trans huge)
  have round := Nat.le_ceil (s^2)
  have rnd := Nat.ceil_lt_add_one (sq_nonneg s)
  have base (i : ℕ) : d^20≤a i := Nat.le_mul_of_pos_left _ (pow_pos (by decide) i)
  have big (i : ℕ) : 100≤a i := large.trans ((Nat.le_self_pow (by decide) d).trans (base i))
  have poly (i : ℕ) : d^40≤(a i)^2 := by
    have h := Nat.pow_le_pow_left (base i) 2
    rwa [← pow_mul] at h
  have shrink {x y : ℝ} (x1 : 1≤x) (xy : x≤y) :
      C*Real.exp (-c*(Real.log y)^2) ≤ C*Real.exp (-c*(Real.log x)^2) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) Cp.le
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg x1)
      (Real.log_le_log (zero_lt_one.trans_le x1) xy) 2) cp.le
    linarith only [v]
  constructor
  · intro i room
    let T := 3*(a i)^2
    let m := n i+T
    have a100 := big i
    have h4 : 4≤(a i)^2 := (show 4≤a i by omega).trans (Nat.le_self_pow (by decide) _)
    have mEq : m=1+4*(a i)^2 := by dsimp only [m,n,T]; ring
    have n2 : m≤(n i)^2 := by rw [mEq]; dsimp only [n]; nlinarith only [Nat.mul_le_mul_right ((a i)^2) h4]
    have nt : n i≤T := by dsimp only [n,T]; omega
    have ref : (4:ℝ)*(a i:ℝ)≤s := by
      have nx : (a (i+1):ℝ)=2*(a i:ℝ) := by dsimp only [a]; push_cast; rw [pow_succ]; ring
      rw [nx] at room
      nlinarith only [room,mul_le_mul_of_nonneg_right root (Nat.cast_nonneg (α:=ℝ) (a i))]
    have mR : (m:ℝ)=1+4*(a i:ℝ)^2 := by exact_mod_cast mEq
    have aR : (100:ℝ)≤a i := by exact_mod_cast a100
    have mS : m≤⌈s^2⌉₊ := by
      have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤4*a i) ref 2
      exact_mod_cast ((show (m:ℝ)≤s^2 by nlinarith only [sq,mR,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) aR 2]).trans round)
    have n₂ : 2≤n i := by dsimp only [n]; omega
    have test := cmp (n i) T n₂ (n₂.trans nt) ((poly i).trans (by rw [mEq]; omega : (a i)^2 ≤ m)) mS n2 (n2.trans (Nat.pow_le_pow_left nt 2))
    exact entranceComparison_mono test ((tol (a i) (base i)).1 m mEq.le) (shrink (by linarith only [aR])
      (by rw [mR]; nlinarith only [aR,sq_nonneg ((a i:ℝ)-1)] : (a i:ℝ)≤m))
  · intro i room high
    have raw : 100*(K*Real.sqrt d)^2*(a i:ℝ) ≤ s := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]; linarith only [room]
    obtain ⟨tp,sum,clock,_⟩ := entrance_terminal_clock hd (by have h:=big i; omega) k1 raw high
    let T := ⌈s^2⌉₊-n i
    change n i+T=⌈s^2⌉₊ at sum
    have pair := (tol (a i) (base i)).2 s huge high
    have nR : (n i:ℝ)=1+(a i:ℝ)^2 := by dsimp only [n]; push_cast; rfl
    have tR : ((n i+T:ℕ):ℝ)=(⌈s^2⌉₊:ℝ) := by exact_mod_cast sum
    have t4 : s^2≤4*(T:ℝ) := by
      have t := pow_le_pow_left₀ (by linarith only [s100] : 0≤s) clock 2
      rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg (T:ℕ)),show (2:ℝ)^2=4 by norm_num] at t
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) s100 2
    have t8 : (8:ℝ)≤T := by linarith only [t4,sq]
    have orig := Nat.le_add_right (n i) T
    have n2 : n i+T≤(n i)^2 := by
      have h : 2*s≤(n i:ℝ) := by linarith only [pair.2,nR]
      have r := pow_le_pow_left₀ (by linarith only [s100] : 0≤2*s) h 2
      exact_mod_cast (show ((n i+T:ℕ):ℝ) ≤ (n i:ℝ)^2 by nlinarith only [r,sq,rnd,tR])
    have t2 : n i+T≤T^2 := by
      exact_mod_cast (show ((n i+T:ℕ):ℝ) ≤ (T:ℝ)^2 by
        nlinarith only [mul_le_mul_of_nonneg_right t8 (Nat.cast_nonneg (α:=ℝ) T),t8,rnd,t4,tR])
    have n₂ : 2≤n i := by dsimp only [n]; have h := big i; nlinarith [Nat.le_self_pow (by decide : 2≠0) (a i)]
    have h := cmp (n i) T n₂ (by exact_mod_cast (show (2:ℝ)≤T by linarith only [t8]))
      ((poly i).trans ((Nat.le_add_left _ 1).trans orig)) sum.le n2 t2
    apply entranceComparison_mono h
    · rw [tR]; exact pair.1
    · apply shrink (by linarith only [s100])
      rw [tR]; nlinarith only [round,s100,sq_nonneg (s-1)]

end Capacity.Paper62

