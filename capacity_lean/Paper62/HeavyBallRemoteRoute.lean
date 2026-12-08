import Paper62.LargeRouteTerminal
import Paper62.HeavyBallDyadicReturn
import Paper62.HeavyBallRouteScales

/-! The inward and holding stages after the remote endpoint in Proposition 6.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal
namespace Capacity.Paper62

/-- The separation multiplier is fixed after the inward tube cost. Starting at this
distance, the entire continuation stays outside the six-radius ball with its moving
comparison buffer, including the elapsed time before the cut. -/
theorem heavy_ball_remote_continuation :
    ∃ L M : ℝ, 0<L ∧ 8≤M ∧ ∀ h C : ℝ, 0<h → 0<C → ∀ᶠ d : ℕ in atTop,
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (u x o : Space d) {σ R s : ℝ}, 0<R → σ ∈ Icc 0.1 0.4 → dist u o≤2.7002*R →
      Real.exp (h*d)≤s → M*s≤dist u x → ∀ (q J : ℕ), (q:ℝ)≤s^2 →
      ∀ (T S : ℝ≥0), 0<T → 0<S → R/2≤Real.sqrt d*Real.sqrt T →
      Real.sqrt d*Real.sqrt T≤2*R → Real.sqrt d*Real.sqrt S≤2*R →
      Real.exp (-L*d)/2 ≤ Q.real {f | (∀ t≤T+S, dist (u+σ • f t) o ≤ 2.7003*R) ∧
        (∀ t ∈ Icc T (T+S), dist (u+σ • f t) o ≤ 0.9*R) ∧
        ∀ j≤J, 6*s+C*((q+j:ℕ):ℝ)^(0.48:ℝ) < dist (u+σ • f (j:ℕ)) x} := by
  obtain ⟨L,Lp,inward⟩ := large_route_terminal_tube
  obtain ⟨M,big,remote⟩ := remote_return_below_tube L Lp.le
  refine ⟨L,2*M,Lp,by linarith only [big],?_⟩
  intro h C hp cp
  filter_upwards [heavy_ball_route_tail_cost hp (mul_pos (by norm_num : (0:ℝ)<7) cp) L Lp.le,
    heavy_ball_route_error hp cp,eventually_ge_atTop 52] with d cost error hd
  intro Q hQ u x o σ R s rp band collar size sep q J cap T S tp sp lo hi hold
  let := hQ.gaussian.isProbabilityMeasure
  have pos := (Real.exp_pos _).trans_le size
  have s1 : 1≤s := (Real.one_le_exp (mul_nonneg hp.le (Nat.cast_nonneg _))).trans size
  let A := {f : BrownianTrajectory d | (∀ t≤T+S, dist (u+σ • f t) o ≤ 2.7003*R) ∧
    ∀ t ∈ Icc T (T+S), dist (u+σ • f t) o ≤ 0.9*R}
  let E := {f : BrownianTrajectory d | ∃ t : ℝ≥0, dist (u+σ • f t) x ≤ 4*(7*s/4)}
  let F := {f : BrownianTrajectory d | ∃ j : ℝ≥0, (⟨s,pos.le⟩:ℝ≥0)≤j ∧ (q:ℝ≥0)≤j ∧
    dist (u+σ • f j) x≤(7*C)*(((q:ℝ≥0)+j:ℝ≥0):ℝ)^(0.48:ℝ)}
  have good : Real.exp (-L*d) ≤ Q.real A := inward (by omega) hQ u o rp band collar T S tp sp lo hi hold
  have bad₁ : Q.real E ≤ Real.exp (-L*d)/4 := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (remote (by omega) hQ u x (by positivity : 0<7*s/4) (by linarith only [band.1])
      (by nlinarith only [sep,mul_nonneg (show 0≤M by linarith only [big]) pos.le]))
  have tail := heavy_ball_dyadic_return hQ hd u x band.1 (mul_pos (by norm_num : (0:ℝ)<7) cp) q
    (t:=⟨s,pos.le⟩) (show 0<(⟨s,pos.le⟩:ℝ≥0) from pos)
  have bad₂ : Q.real F ≤ Real.exp (-L*d)/4 := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (tail.trans (ENNReal.ofReal_le_ofReal (cost s size)))
  have sub : A \ (E ∪ F) ⊆ {f : BrownianTrajectory d | (∀ t≤T+S, dist (u+σ • f t) o ≤ 2.7003*R) ∧
      (∀ t ∈ Icc T (T+S), dist (u+σ • f t) o ≤ 0.9*R) ∧
      ∀ j≤J, 6*s+C*((q+j:ℕ):ℝ)^(0.48:ℝ) < dist (u+σ • f (j:ℕ)) x} := by
    rintro f ⟨geom,away⟩
    refine ⟨geom.1,geom.2,?_⟩
    intro j hj
    by_cases near : C*((q+j:ℕ):ℝ)^(0.48:ℝ) ≤ s
    · have far : 4*(7*s/4)<dist (u+σ • f (j:ℕ)) x := lt_of_not_ge fun h => away (Or.inl ⟨j,h⟩)
      linarith only [far,near]
    · have late : s^2 < (j:ℝ) := by
        by_contra! early
        have time : ((q+j:ℕ):ℝ) ≤ 8*s^2 := by push_cast; linarith only [cap,early,sq_nonneg s]
        have bound := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) time
          (by norm_num : (0:ℝ)≤0.48)) cp.le
        exact near (bound.trans ((error s size).trans (by linarith only [pos])))
      have sj := (le_self_pow₀ s1 (by decide : 2≠0)).trans late.le
      have qj := cap.trans late.le
      have far : (7*C)*((q+j:ℕ):ℝ)^(0.48:ℝ) < dist (u+σ • f (j:ℕ)) x := by
        apply lt_of_not_ge
        intro hit
        apply away (Or.inr ?_)
        refine ⟨j,(show (⟨s,pos.le⟩:ℝ≥0)≤(j:ℝ≥0) from sj),Nat.cast_le.mpr (Nat.cast_le.mp qj),?_⟩
        simpa only [NNReal.coe_add,NNReal.coe_natCast,Nat.cast_add] using hit
      linarith only [far,lt_of_not_ge near]
  apply le_trans _ (measureReal_mono (μ:=Q) sub (measure_ne_top Q _))
  linarith only [good,bad₁,bad₂,measureReal_union_le (μ:=Q) E F,
    le_measureReal_sdiff (μ:=Q) (s₁:=A) (s₂:=E ∪ F) (measure_ne_top Q _)]

end Capacity.Paper62
