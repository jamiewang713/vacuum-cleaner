import Paper62.InfiniteSlabCoupling
import Paper62.SlabComparisonLaw
import Paper62.PostbaseSlabLimit
import Paper62.InductionJoinTail

/-! Concatenate the base and post-base couplings and pay for each
join of the original walk on the same infinite proposal stream. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

/-- A finite cutoff asks for the whole slab beginning at or before the cutoff.
With no cutoff the comparison is required on all slabs. -/
def withinObservation (H : Option ℕ) (n : ℕ) : Prop := ∀ s, H = some s → n ≤ s

private theorem horizon_slab_comparison_pasting (H : Option ℕ) {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hc : Measurable cfg)
    (cut : ℕ → ℕ) (strict : StrictMono cut) (start : cut 0 = 0)
    (M : ℕ → Measure ((ℕ → Ω) × BrownianTrajectory d)) [∀ i, IsProbabilityMeasure (M i)]
    (stream : ∀ i, HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) (M i))
    (bm : ∀ i, StandardBrownianMotion (fun t z => z.2 t) (M i)) :
    ∃ Q : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure Q ∧
      HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q ∧ StandardBrownianMotion (fun t z => z.2 t) Q ∧
      ∀ (i n : ℕ), withinObservation H (cut i) → cut i+n ≤ cut (i+1) →
      ∀ (σ : ℝ) (R : ℕ → ℝ),
        Q {z | ∃ j ≤ n, R j < ‖intervalEndpoint cfg (cut i) j z.1-
          σ • (z.2 (cut i+j : ℕ)-z.2 (cut i))‖} =
        M i {z | ∃ j ≤ n, R j < ‖intervalEndpoint cfg (cut i) j z.1-σ • z.2 j‖} := by
  cases H with
  | none =>
    obtain ⟨Q,hQ,w,b,all⟩ := infinite_slab_comparison_pasting hc cut strict start M stream bm
    exact ⟨Q,hQ,w,b,fun i n _ => all i n⟩
  | some S =>
    let laws (i : Fin (S+1)) := M i.val
    let _ (i : Fin (S+1)) : IsProbabilityMeasure (laws i) := inferInstanceAs (IsProbabilityMeasure (M i.val))
    obtain ⟨Q,hQ,w,b,all⟩ := slab_comparison_pasting hc cut strict.monotone start laws
      (fun i => stream i) (fun i => bm i)
    refine ⟨Q,hQ,w,b,?_⟩
    intro i n valid room
    have le : i ≤ S := (strict.id_le i).trans (valid S rfl)
    exact all ⟨i,Nat.lt_succ_of_le le⟩ n (fun _ => room)

theorem horizon_pasted_slab_tails.{u} :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let ε := 1/(1000*((d:ℝ)+B+1))
      let β (m : ℕ) := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)
      (∀ j : ℕ, d^100≤j → poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (∀ T, earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1)))) →
      ∀ a σ : ℝ, a≤1/4 → (∀ k : ℕ, |β (2^k*N)-Real.sqrt d*σ|≤16*((2^k*N:ℕ):ℝ)^(a-1/2)) →
      let E (w : (ℕ → Ω) × BrownianTrajectory d) (j : ℕ) := intervalEndpoint cfg 0 j w.1-σ • w.2 j
      ∀ H : Option ℕ, ∃ Q : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure Q ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q ∧ StandardBrownianMotion (fun t w => w.2 t) Q ∧
        (∀ n : ℕ, 2≤n → n≤N → Q {w | ∃ j ≤ n, 3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6+
            80000*(n:ℝ)^(0.4:ℝ) < ‖E w j‖} ≤ ENNReal.ofReal (7*Real.exp (-(Real.log (2*n))^2))) ∧
        ∀ l : ℕ, let m := 2^l*N
          withinObservation H m → Q {w | ∃ j ≤ m, 80004*(m:ℝ)^(0.46:ℝ) < ‖E w (m+j)-E w m‖} ≤
            ENNReal.ofReal (332*Real.exp (-(Real.log m)^2/32000)) := by
  obtain ⟨H,hH,first⟩ := first_slab_at_limiting_coefficient.{u}
  obtain ⟨U,hU,post⟩ := postbase_slabs_at_limiting_coefficient.{u}
  refine ⟨min H U,lt_min hH hU,?_⟩
  intro h₁ h1 small α A B h pos sep A0 B0 hp gap
  filter_upwards [first h₁ h1 (small.trans (min_le_left ..)) α pos sep,
    post h₁ h1 (small.trans (min_le_right ..)) α A B h pos sep A0 B0 hp gap,
    induction_maximal_join_tail.{u} pos A0 B0 hp gap] with d first post joins
  intro Ω _ μ _ cfg poisson hc N ε β returns windows a σ ha tail E stop
  obtain ⟨M₀,hM₀,stream₀,bm₀,base⟩ := first poisson hc a σ ha (by simpa only [pow_zero,one_mul] using tail 0)
  have later := post poisson hc returns windows a σ ha tail
  choose M hM streamM bmM localTail using later
  let cut (i : ℕ) := dyadicSlabCut i*N
  let laws : ℕ → Measure ((ℕ → Ω) × BrownianTrajectory d) := Nat.rec (motive:=fun _ => _) M₀ (fun l _ => M l)
  have probs (i : ℕ) : IsProbabilityMeasure (laws i) := by cases i with
    | zero => exact hM₀
    | succ l => exact hM l
  have streams (i : ℕ) : HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) (laws i) := by
    cases i with | zero => exact stream₀ | succ l => exact streamM l
  have brownian (i : ℕ) : StandardBrownianMotion (fun t w => w.2 t) (laws i) := by
    cases i with | zero => exact bm₀ | succ l => exact bmM l
  have np : 0<N := by dsimp only [N,baseHorizon]; positivity
  have strict : StrictMono cut := by
    apply strictMono_nat_of_lt_succ
    intro i
    apply Nat.mul_lt_mul_of_pos_right _ np
    rw [← dyadicSlabCut_next]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have zero : cut 0=0 := by simp [cut,dyadicSlabCut]
  have one : cut 1=N := by simp [cut,dyadicSlabCut]
  obtain ⟨Q,hQ,stream,br,all⟩ := @horizon_slab_comparison_pasting stop Ω _ d μ _ cfg hc cut strict zero laws probs streams brownian
  refine ⟨Q,hQ,stream,br,?_,?_⟩
  · intro n n₂ nN
    let r := 3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6+80000*(n:ℝ)^(0.4:ℝ)
    have pass := all 0 n (by simp [withinObservation,zero]) (by simpa only [zero,one,zero_add] using nN) σ (fun _ => r)
    rw [zero] at pass
    have bd := pass.le.trans (base n n₂ nN)
    apply (measure_mono_ae ?_).trans bd
    filter_upwards [br.zero_ae] with w hw
    rintro ⟨j,hj,far⟩
    exact ⟨j,hj,by simpa only [Nat.zero_add,Nat.cast_zero,hw,sub_zero,E] using far⟩
  · intro l m valid
    have mp : 0<m := Nat.mul_pos (Nat.two_pow_pos _) np
    have ci : cut (l+1)=m := rfl
    have next : cut (l+1)+m=cut (l+1+1) := by rw [ci]; change m+m=2^(l+1)*N; dsimp only [m]; ring
    let R := 80002*(m:ℝ)^(0.46:ℝ)
    have pass := all (l+1) m (by rw [ci]; exact valid) next.le σ (fun _ => R)
    rw [ci] at pass
    have inc := pass.le.trans (localTail l)
    let J := {w | ∃ j ≤ m, ((m+m:ℕ):ℝ)^(2*ε) < ‖intervalJoin cfg 0 m j w‖}
    have earlier (j : ℕ) (hj : j ∈ Finset.Ioc (d^100) (min m (m+m-1))) :=
      returns j (Finset.mem_Ioc.mp hj).1.le
    have nm : N ≤ m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have big : N < m+m := by omega
    have tail := joins 0 m m big poisson hc earlier (windows (m+m) (m+m) big le_rfl)
    have join : Q (Prod.fst ⁻¹' J) ≤ 9*ENNReal.ofReal (Real.exp (-(Real.log (m+m:ℕ))^2/20)) :=
      (Measure.le_map_apply stream.aemeasurable _).trans (by rw [stream.map_eq]; exact tail)
    have ma : 2*ε ≤ 0.46 := by
      dsimp [ε]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α:=ℝ) d]
    have bound : ((m+m:ℕ):ℝ)^(2*ε) ≤ 2*(m:ℝ)^(0.46:ℝ) := by
      apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤m+m)) ma).trans
      rw [Nat.cast_add,← two_mul,Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (0.46:ℝ)≤1)
    apply (measure_mono ?_).trans ((measure_union_le ..).trans ((add_le_add join inc).trans ?_))
    · rintro w ⟨j,hj,bad⟩
      by_cases high : ((m+m:ℕ):ℝ)^(2*ε) < ‖intervalJoin cfg 0 m j w.1‖
      · exact Or.inl ⟨j,hj,high⟩
      · refine Or.inr ⟨j,hj,?_⟩
        have eq : E w (m+j)-E w m = intervalJoin cfg 0 m j w.1+
            (intervalEndpoint cfg m j w.1-σ • (w.2 (m+j:ℕ)-w.2 m)) := by
          simp only [E,intervalJoin,zero_add,smul_sub]; abel
        rw [eq] at bad
        dsimp only [R]
        linarith only [bad,norm_add_le (intervalJoin cfg 0 m j w.1) (intervalEndpoint cfg m j w.1-σ • (w.2 (m+j:ℕ)-w.2 m)),le_of_not_gt high,bound]
    · have lo := Real.log_nonneg (by exact_mod_cast mp : (1:ℝ) ≤ m)
      have logs := Real.log_le_log (Nat.cast_pos.mpr mp) (Nat.cast_le.mpr (Nat.le_add_right m m))
      have cost := Real.exp_le_exp.mpr (show -(Real.log (m+m:ℕ))^2/20 ≤ -(Real.log m)^2/32000 by
        linarith only [pow_le_pow_left₀ lo logs 2,sq_nonneg (Real.log m)])
      rw [← ENNReal.ofReal_ofNat (n:=9),← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal; linarith only [cost]

theorem final_pasted_slab_tails.{u} :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      let N := baseHorizon α d
      let ε := 1/(1000*((d:ℝ)+B+1))
      let β (m : ℕ) := Real.sqrt ((∫ Y, ‖Y m‖^2 ∂poissonGreedyLaw μ cfg 0)/m)
      (∀ j : ℕ, d^100≤j → poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      (∀ T, earlierCoreWindows μ cfg N T A (Real.exp (h*d)) ε (ε/(10*(d+1)))) →
      ∀ a σ : ℝ, a≤1/4 → (∀ k : ℕ, |β (2^k*N)-Real.sqrt d*σ|≤16*((2^k*N:ℕ):ℝ)^(a-1/2)) →
      let E (w : (ℕ → Ω) × BrownianTrajectory d) (j : ℕ) := intervalEndpoint cfg 0 j w.1-σ • w.2 j
      ∃ Q : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure Q ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q ∧ StandardBrownianMotion (fun t w => w.2 t) Q ∧
        (∀ n : ℕ, 2≤n → n≤N → Q {w | ∃ j ≤ n, 3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6+
            80000*(n:ℝ)^(0.4:ℝ) < ‖E w j‖} ≤ ENNReal.ofReal (7*Real.exp (-(Real.log (2*n))^2))) ∧
        ∀ l : ℕ, let m := 2^l*N
          Q {w | ∃ j ≤ m, 80004*(m:ℝ)^(0.46:ℝ) < ‖E w (m+j)-E w m‖} ≤
            ENNReal.ofReal (332*Real.exp (-(Real.log m)^2/32000)) := by
  obtain ⟨h₀,hp,run⟩ := horizon_pasted_slab_tails.{u}
  refine ⟨h₀,hp,?_⟩
  intro h₁ h1 small α A B h pos sep A0 B0 hh gap
  filter_upwards [run h₁ h1 small α A B h pos sep A0 B0 hh gap] with d paste
  intro Ω _ μ _ cfg poisson hc N ε β returns windows a σ ha tail E
  obtain ⟨Q,hQ,stream,br,base,step⟩ := paste poisson hc returns windows a σ ha tail none
  exact ⟨Q,hQ,stream,br,base,fun l => step l (by simp [withinObservation])⟩

end Capacity.Paper62
