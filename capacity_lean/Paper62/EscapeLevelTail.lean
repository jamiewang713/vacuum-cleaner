import Paper62.EscapeSelectedDiscoveries
import Paper62.UnbufferedLevelVolume

/-! Simultaneous control of marked count and volume at one probability
level before a spending budget is exceeded. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {D : Set (Space d)} {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem escape_level_tail (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (mark : QueryMark d E)
    (hmk : ∀ n, MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1})
    {Q U : Set (Space d)} (mQ : MeasurableSet Q) (mU : MeasurableSet U)
    (inside : ∀ n s, mark n s ⊆ Q) {m H : ℕ} (hm : 0 < m) (hH : 0 < H/2)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (trial : ∀ n (s : E × QueryHistory d n) w, w ∈ newlyMarked D mark s →
      let g := Fin.snoc s.2 (queryRecord (π.action n s).1 0 (.inl w))
      ENNReal.ofReal p ≤ μ {ω | π.continueFrom s.1 g (cfg ω) H ∈ escapeDiscoveryEvent Q U (n+1) m H})
    (K : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    let T (v : E × Ω) (n : ℕ) := markedTotals D mark n (π.observedPast cfg n v)
    (ν.prod μ) {v | ∃ n, protectedCount (π.queryTrace v.1 (cfg v.2)) n U ≤ K ∧
      16*m*(1+((K/(H/2) : ℕ):ℝ)+u) < p*(1+(T v n).2+(T v n).1)} ≤
      2 * ENNReal.ofReal (Real.exp (-u)) := by
  intro T
  let A := 1+((K/(H/2) : ℕ):ℝ)+u
  let N := ⌈2*A/p⌉₊
  let B := {v : E × Ω | ∃ n, protectedCount (π.queryTrace v.1 (cfg v.2)) n U ≤ K ∧ m*N ≤ (T v n).2}
  let F := {v : E × Ω | ∃ n, u ≤ (1-Real.exp (-1))*(T v n).1 - (T v n).2}
  have hB : (ν.prod μ) B ≤ ENNReal.ofReal (Real.exp (-u)) := by
    apply (π.marked_discovery_budget_tail hp hc hD hb ν mark hmk mQ mU inside hm hH hp₀.le hp₁ trial K N).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hp₀).mp (Nat.le_ceil (2*A/p))
    dsimp [A] at h
    push_cast
    dsimp [N]
    linarith
  have hF : (ν.prod μ) F ≤ ENNReal.ofReal (Real.exp (-u)) := by
    simpa only [F,T,neg_one_mul,← sub_eq_add_neg] using π.marked_play_maximal hp hc hd hD hb ν hmk (-1) u
  apply le_trans (measure_mono (t := B ∪ F) ?_)
  · exact (measure_union_le B F).trans ((add_le_add hB hF).trans_eq (two_mul _).symm)
  · rintro v ⟨n,hs,hl⟩
    by_contra hh
    have hN : (T v n).2 < m*N := lt_of_not_ge fun h => hh (Or.inl ⟨n,hs,h⟩)
    have hV : (1-Real.exp (-1))*(T v n).1 - (T v n).2 < u :=
      lt_of_not_ge fun h => hh (Or.inr ⟨n,h⟩)
    have hV₀ : 0 ≤ (T v n).1 := markedTotals_volume_nonneg ..
    have hhalf : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
    have hhalfV := mul_le_mul_of_nonneg_right hhalf hV₀
    have hv : (T v n).1 ≤ 2*((T v n).2+u) := by linarith
    have hA : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) (K/(H/2))]
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have huA : u ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) (K/(H/2))]
    have hmA : A ≤ m*A := le_mul_of_one_le_left (by linarith) hm'
    have hceil : (N:ℝ) < 2*A/p+1 := Nat.ceil_lt_add_one (by positivity)
    have hNp : p*(N:ℝ) ≤ 2*A+p := by
      have h := (mul_lt_mul_of_pos_right hceil hp₀).le
      rw [add_mul,div_mul_cancel₀ _ hp₀.ne',one_mul] at h
      linarith
    have hn : ((T v n).2:ℝ) ≤ (m:ℝ)*N := by exact_mod_cast hN.le
    have hbN : p*(T v n).2 ≤ 3*(m*A) := calc
      _ ≤ p*((m:ℝ)*N) := mul_le_mul_of_nonneg_left hn hp₀.le
      _ = (m:ℝ)*(p*N) := by ring
      _ ≤ (m:ℝ)*(3*A) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = _ := by ring
    have hvp := mul_le_mul_of_nonneg_left hv hp₀.le
    have hup : p*u ≤ u := mul_le_of_le_one_left (by linarith) hp₁
    change 16*m*A < p*(1+(T v n).2+(T v n).1) at hl
    nlinarith

end Capacity.Paper62.ProtectedPolicy
