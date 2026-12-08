import Paper62.SparseOccupation

/-! The dimension-uniform logarithmic scale estimates at the beginning of Section 5. -/
noncomputable section
open Filter
namespace Capacity.Paper62

/-- Equation (5.1), including the floor in the parent radius and the
ceiling in the smallest admissible scale. -/
theorem induction_log_scales {α : ℝ} (hα : 0 < α) : ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d < T →
    let R := ⌊Real.sqrt T/10⌋₊
    Real.exp (α*d)/3 ≤ Real.log R ∧ ∀ {δ γ s : ℝ}, 0 < γ → (⌈(R:ℝ)^δ⌉₊:ℝ) ≤ s →
      δ*Real.log R ≤ Real.log s ∧ γ*δ*Real.log R ≤ Real.log (s^γ) := by
  have grow := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hα)
  filter_upwards [grow.eventually_ge_atTop 120] with d big
  intro T hT R
  let e := Real.exp (α*d)
  change 120 ≤ e at big
  have lower : Real.exp e ≤ T := ((baseHorizon_spec α d).1.1.2.trans (Nat.cast_lt.mpr hT)).le
  have root : Real.exp (e/2) ≤ Real.sqrt T := (Real.le_sqrt (Real.exp_pos _).le (Nat.cast_nonneg _)).mpr (by
    rw [← Real.exp_nat_mul,show (2:ℕ)*(e/2)=e by push_cast; ring]; exact lower)
  have factor : 20 ≤ Real.exp (e/6) := by linarith [Real.add_one_le_exp (e/6)]
  have prod := mul_le_mul_of_nonneg_left factor (Real.exp_pos (e/3)).le
  rw [← Real.exp_add,show e/3+e/6=e/2 by ring] at prod
  have floor := Nat.lt_floor_add_one (Real.sqrt T/10)
  change Real.sqrt T/10 < (R:ℝ)+1 at floor
  have size : Real.exp (e/3) ≤ R := by linarith [Real.add_one_le_exp (e/3)]
  have rp := (Real.exp_pos _).trans_le size
  refine ⟨(Real.le_log_iff_exp_le rp).mpr size,?_⟩
  intro δ γ s hp range
  have srange := (Nat.le_ceil ((R:ℝ)^δ)).trans range
  have sp := (Real.rpow_pos_of_pos rp δ).trans_le srange
  have logs := Real.log_le_log (Real.rpow_pos_of_pos rp δ) srange
  rw [Real.log_rpow rp] at logs
  refine ⟨logs,?_⟩
  rw [Real.log_rpow sp]
  linarith only [mul_le_mul_of_nonneg_left logs hp.le]

end Capacity.Paper62
