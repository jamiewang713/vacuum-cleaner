import Paper62.CapacityTestPrefix

/-! Summing the errors through a fixed observation using a short true prefix
and the later dyadic slab increments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

private theorem accumulate_test_slabs {E : Type*} [NormedAddCommGroup E] (X : ℕ → E) {n N b q : ℕ}
    (basePow : N=2^b) (qp : 0 < q) {D : ℝ} (dp : 0 ≤ D)
    (early : ∀ j ≤ q, ‖X j‖ ≤ D) (base : ∀ j ≤ n, j ≤ N → q < j → ‖X j‖ ≤ D)
    (step : ∀ l : ℕ, let m := 2^l*N
      m < n → q < 2*m → ∀ r ≤ m, ‖X (m+r)-X m‖ ≤ D) :
    ∀ j ≤ n, ‖X j‖ ≤ (n.log2+2:ℕ)*D := by
  have induction_bound (e : ℕ) : ∀ j ≤ n, j ≤ 2^e → ‖X j‖ ≤ ((e+1:ℕ):ℝ)*D := by
    induction e with
    | zero =>
      intro j _ hj
      simp only [pow_zero] at hj
      simpa using early j (by omega)
    | succ e ih =>
      intro j jn hj
      have keep : ((e+1:ℕ):ℝ)*D ≤ ((e+1+1:ℕ):ℝ)*D := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) dp
      have room : D ≤ ((e+1+1:ℕ):ℝ)*D := le_mul_of_one_le_left dp (by exact_mod_cast (by omega : 1 ≤ e+1+1))
      by_cases prev : j ≤ 2^e
      · exact (ih j jn prev).trans keep
      by_cases small : j ≤ q
      · exact (early j small).trans room
      by_cases atBase : j ≤ N
      · exact (base j jn atBase (by omega)).trans room
      have be : b ≤ e := by
        by_contra! gt
        have stop := Nat.pow_le_pow_right (by decide : 0<2) (show e+1 ≤ b by omega)
        omega
      let m := 2^e
      have eq : 2^(e-b)*N=m := by rw [basePow,← pow_add,Nat.sub_add_cancel be]
      have half : j ≤ 2*m := by simpa [m,pow_succ,Nat.mul_comm] using hj
      have before : m < j := Nat.lt_of_not_ge prev
      have inc := step (e-b)
      dsimp only at inc
      rw [eq] at inc
      have err := inc (before.trans_le jn) (by omega) (j-m) (by omega)
      rw [show m+(j-m)=j by omega] at err
      have old := ih m (before.le.trans jn) le_rfl
      have tri := norm_sub_norm_le (X j) (X m)
      push_cast at old ⊢
      linarith only [err,old,tri]
  have up : n < 2^(n.log2+1) := by rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) n
  exact fun j hj => induction_bound (n.log2+1) j hj (hj.trans up.le)

private theorem slab_observation_cost {n : ℕ} (np : 0 < n) :
    ((n.log2+2:ℕ):ℝ)*(10^8*(n:ℝ)^(0.46:ℝ)) ≤ 10^11*(n:ℝ)^(0.48:ℝ) := by
  have npos := (Nat.cast_pos.mpr np : 0 < (n:ℝ))
  have logp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have base := Real.log_le_log (by positivity : (0:ℝ)<(2^n.log2:ℕ)) (Nat.cast_le.mpr (Nat.log2_self_le np.ne'))
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at base
  have count : (n.log2:ℝ) ≤ 2*Real.log n := by
    nlinarith only [base,mul_le_mul_of_nonneg_left (show (0.5:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) n.log2)]
  have e := Real.add_one_le_exp (Real.log n*0.02)
  rw [← Real.rpow_def_of_pos npos] at e
  have bound : ((n.log2+2:ℕ):ℝ) ≤ 1000*(n:ℝ)^(0.02:ℝ) := by
    push_cast
    linarith only [count,e,Real.one_le_rpow (by exact_mod_cast np : (1:ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 0.02)]
  calc
    _ ≤ 1000*(n:ℝ)^(0.02:ℝ)*(10^8*(n:ℝ)^(0.46:ℝ)) := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = 10^11*((n:ℝ)^(0.02:ℝ)*(n:ℝ)^(0.46:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add npos]; norm_num

theorem test_observation_tail {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] (P : Measure Z)
    (X : Z → ℕ → E) {n N b : ℕ} (np : 0 < n) (basePow : N=2^b) (large : 10^8 ≤ Real.log n)
    (early : P {w | ∃ j ≤ 2*⌈(n:ℝ)^(0.1:ℝ)⌉₊, 10^8*(n:ℝ)^(0.46:ℝ) < ‖X w j‖} ≤
      ENNReal.ofReal (2*Real.exp (-(Real.log n)^2/3200000)))
    (base : let v := min n N
      (n:ℝ)^(0.1:ℝ) ≤ v → P {w | ∃ j ≤ v, 80002*(v:ℝ)^(0.46:ℝ) < ‖X w j‖} ≤
        ENNReal.ofReal (323*Real.exp (-(Real.log v)^2/32000)))
    (step : ∀ l : ℕ, let m := 2^l*N
      m < n → (n:ℝ)^(0.1:ℝ) ≤ m →
      P {w | ∃ r ≤ m, 80004*(m:ℝ)^(0.46:ℝ) < ‖X w (m+r)-X w m‖} ≤ ENNReal.ofReal (332*Real.exp (-(Real.log m)^2/32000))) :
    P {w | ∃ j ≤ n, 10^11*(n:ℝ)^(0.48:ℝ) < ‖X w j‖} ≤ ENNReal.ofReal (1000*Real.exp (-(Real.log n)^2/6400000)) := by
  let x := Real.log n
  let q := 2*⌈(n:ℝ)^(0.1:ℝ)⌉₊
  let v := min n N
  let D := 10^8*(n:ℝ)^(0.46:ℝ)
  let e := Real.exp (-x^2/3200000)
  have np' : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have xl : 10^8 ≤ x := large
  have root := Real.rpow_pos_of_pos np' (0.1:ℝ)
  have qp : 0 < q := Nat.mul_pos (by decide) (Nat.ceil_pos.mpr root)
  have qlo : 2*(n:ℝ)^(0.1:ℝ) ≤ q := by dsimp only [q]; push_cast; gcongr; exact Nat.le_ceil _
  have rare {m : ℕ} (lo : (n:ℝ)^(0.1:ℝ) ≤ m) : Real.exp (-(Real.log m)^2/32000) ≤ e := by
    have h := Real.log_le_log root lo
    rw [Real.log_rpow np'] at h
    change 0.1*x ≤ Real.log m at h
    apply Real.exp_le_exp.mpr
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 0.1*x) h 2]
  have within {m : ℕ} (le : m ≤ n) {c : ℝ} (small : c ≤ 10^8) : c*(m:ℝ)^(0.46:ℝ) ≤ D :=
    mul_le_mul small (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) (by norm_num)) (by positivity) (by norm_num)
  let F := {w | ∃ j ≤ q, D < ‖X w j‖}
  let B := {w | (n:ℝ)^(0.1:ℝ) ≤ v ∧ ∃ j ≤ v, D < ‖X w j‖}
  let A (l : ℕ) := {w | let m := 2^l*N
    m < n ∧ (n:ℝ)^(0.1:ℝ) ≤ m ∧ ∃ r ≤ m, D < ‖X w (m+r)-X w m‖}
  have hB : P B ≤ ENNReal.ofReal (323*e) := by
    by_cases h : (n:ℝ)^(0.1:ℝ) ≤ v
    · apply (measure_mono ?_).trans ((base h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rare h) (by norm_num))))
      rintro w ⟨_,j,hj,bad⟩; exact ⟨j,hj,(within (min_le_left ..) (by norm_num)).trans_lt bad⟩
    · simp [B,h]
  have hA (l : ℕ) : P (A l) ≤ ENNReal.ofReal (332*e) := by
    let m := 2^l*N
    by_cases h : m<n ∧ (n:ℝ)^(0.1:ℝ) ≤ m
    · apply (measure_mono ?_).trans ((step l h.1 h.2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rare h.2) (by norm_num))))
      rintro w ⟨_,_,r,hr,bad⟩; exact ⟨r,hr,(within h.1.le (by norm_num)).trans_lt bad⟩
    · have eq : A l=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro w ⟨h₁,h₂,_⟩; exact h ⟨h₁,h₂⟩
      simp [eq]
  have incl : {w | ∃ j ≤ n, 10^11*(n:ℝ)^(0.48:ℝ) < ‖X w j‖} ⊆ F ∪ (B ∪ ⋃ l ∈ Finset.range n, A l) := by
    rintro w ⟨j,hj,bad⟩
    by_contra miss
    apply bad.not_ge
    apply le_trans _ (slab_observation_cost np)
    apply accumulate_test_slabs (D:=D) (X w) basePow qp (by dsimp only [D]; positivity) _ _ _ j hj
    · intro r hr; exact le_of_not_gt fun high => miss (Or.inl ⟨r,hr,high⟩)
    · intro r rn rN qr
      have rv : r ≤ v := le_min rn rN
      have vr : (n:ℝ)^(0.1:ℝ) ≤ v := by linarith only [qlo,(show (q:ℝ) ≤ v from Nat.cast_le.mpr (qr.le.trans rv)),root]
      exact le_of_not_gt fun high => miss (Or.inr (Or.inl ⟨vr,r,rv,high⟩))
    · intro l m mn qm r hr
      have lr : (n:ℝ)^(0.1:ℝ) ≤ m := by
        have h : (q:ℝ) ≤ 2*m := by exact_mod_cast qm.le
        linarith only [qlo,h]
      have lm : l ≤ m := (Nat.le_of_lt (Nat.lt_two_pow_self (n:=l))).trans (Nat.le_mul_of_pos_right _ (basePow ▸ Nat.two_pow_pos _))
      exact le_of_not_gt fun high => miss (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr (lm.trans_lt mn),mn,lr,r,hr,high⟩)))
  have sum := (measure_biUnion_finset_le (μ:=P) (Finset.range n) A).trans (Finset.sum_le_sum (fun l _ => hA l))
  apply (measure_mono incl).trans ((measure_union_le ..).trans ((add_le_add early ((measure_union_le ..).trans (add_le_add hB sum))).trans ?_))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have spend : (n:ℝ)*e ≤ Real.exp (-x^2/6400000) := by
    dsimp only [e]; rw [← Real.exp_log np',← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change x+ -x^2/3200000 ≤ -x^2/6400000
    nlinarith only [mul_nonneg (show 0 ≤ x-6400000 by linarith) (show 0 ≤ x by linarith)]
  have single : e ≤ Real.exp (-x^2/6400000) := Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg x])
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
  simp (disch := first | positivity | finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal]
  change 2*e+(323*e+(n:ℝ)*(332*e)) ≤ 1000*Real.exp (-x^2/6400000)
  linarith only [spend,single,Real.exp_pos (-x^2/6400000)]

end Capacity.Paper62
