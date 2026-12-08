import Paper62.OrdinaryVariance

/-! The finite-time rms on an interval and the two independent fresh pieces. -/
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Classical
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {cfg : Ω → Configuration d}

theorem ordinary_split_rms (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (s p q : ℕ) :
    let V (i : ℕ) := ∫ w, ‖w i‖^2 ∂poissonGreedyLaw μ cfg 0
    |Real.sqrt (V (p+q)) - Real.sqrt (V p+V q)| ≤
      (eLpNorm (intervalJoin cfg s p q) 2 (Measure.infinitePi (fun _ : ℕ => μ))).toReal := by
  intro V
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let X := intervalEndpoint cfg
  let L (f : (ℕ → Ω) → Space d) := (eLpNorm f 2 P).toReal
  have lp (i n : ℕ) : MemLp (X i n) 2 P := by
    have h := intervalEndpoint_Lp hp hc hd i n n le_rfl (q:=2) (by norm_num)
    norm_num only [ENNReal.ofReal_ofNat] at h
    exact ⟨((measurable_pi_apply n).comp (measurable_intervalPath hc i)).aestronglyMeasurable,
      h.trans_lt ENNReal.ofReal_lt_top⟩
  have moment (i n : ℕ) : V n = L (X i n)^2 := by
    have test : Measurable (fun w : Path d => ‖w n‖^2) := (measurable_pi_apply n).norm.pow_const 2
    rw [eLpNorm_two_toReal_sq (lp i n)]
    dsimp only [V]
    rw [← intervalPath_law hp hc hd i,integral_map (measurable_intervalPath hc i).aemeasurable test.aestronglyMeasurable]
    rfl
  have dis : Disjoint (Finset.Ico s (s+p)) (Finset.Ico (s+p) ((s+p)+q)) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_Ico.mp h₁).2.not_ge (Finset.mem_Ico.mp h₂).1
  have add := independent_centered_L2_add (lp s p) (lp (s+p) q) (intervalEndpoint_indep hc _ _ _ _ dis)
    (intervalEndpoint_integrable_centered hp hc hd s p).2
  change L (X s p+X (s+p) q)^2 = L (X s p)^2+L (X (s+p) q)^2 at add
  have eq : X s (p+q) - (X s p+X (s+p) q) = intervalJoin cfg s p q := by
    funext w; simp only [X,intervalJoin,Pi.sub_apply,Pi.add_apply,sub_add_eq_sub_sub]
  rw [moment s (p+q),show V p + V q = L (X s p+X (s+p) q)^2 by
    rw [add,moment s p,moment (s+p) q]]
  rw [Real.sqrt_sq ENNReal.toReal_nonneg,Real.sqrt_sq ENNReal.toReal_nonneg,← eq]
  exact abs_L2_sub_le (lp s (p+q)) ((lp s p).add (lp (s+p) q))

end Capacity.Paper62
