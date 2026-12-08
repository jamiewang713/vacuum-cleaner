import Paper62.PropositionFiveOne

/-! Maximal joins at every horizon. The small-horizon estimate controls
disagreement itself, while the finite-base estimate keeps the physical radius.
For large horizons the latter is absorbed by the post-base threshold. -/
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

/-- The scale in the finite-base bound is absorbed as soon as
log n ≥ 4q log q, with q the reciprocal of ε. -/
theorem join_scale_absorption {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {B : ℝ} (hB : 0 ≤ B) :
    let q := 1000*((d:ℝ)+B+1)
    4*q*Real.log q ≤ Real.log n →
    26*unitVolumeRadius d * (Real.log (2*(n:ℝ)))^2 ≤ (n:ℝ)^(2*(1/q)) := by
  intro q large
  let x := Real.log n
  let v := x/q
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have q0 : 1000 ≤ q := by dsimp [q]; linarith
  have qp : 0 < q := by linarith
  have dq : (d:ℝ) ≤ q := by dsimp [q]; linarith
  have vlow : 4*Real.log q ≤ v := by
    apply (le_div_iff₀ qp).mpr
    dsimp only [x]; linarith only [large]
  have vp : 1 ≤ v := by linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤q by linarith)]
  have eq : v*q=x := div_mul_cancel₀ _ qp.ne'
  have x1 : 1 ≤ x := by rw [← eq]; exact one_le_mul_of_one_le_of_one_le vp (by linarith)
  have rad := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
  have ad : unitVolumeRadius d ≤ q := by
    apply le_trans _ dq
    nlinarith only [rad,Real.sq_sqrt (Nat.cast_nonneg d),sq_nonneg (Real.sqrt d-1),d1]
  have logupper : Real.log (2*(n:ℝ)) ≤ 2*x := by
    rw [Real.log_mul (by norm_num) np.ne']
    change Real.log 2+x ≤ 2*x
    linarith only [x1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have logpos : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have power : q^4 ≤ Real.exp v := by
    rw [← Real.exp_log (pow_pos qp 4), Real.log_pow]
    exact Real.exp_le_exp.mpr (by norm_num; exact vlow)
  have vexp := Real.pow_div_factorial_le_exp v (by linarith) 2
  norm_num at vexp
  rw [Real.rpow_def_of_pos np,show Real.log n*(2*(1/q))=v+v by dsimp [v,x]; ring,Real.exp_add]
  calc
    _ ≤ 26*q*(2*x)^2 := by gcongr
    _ = 208*(q^3*(v^2/2)) := by rw [← eq]; ring
    _ ≤ q*(q^3*(v^2/2)) := by gcongr; linarith
    _ = q^4*(v^2/2) := by ring
    _ ≤ _ := by gcongr

private theorem short_join_price {d n N : ℕ} (hd : 10000 ≤ d) (hn : 1 ≤ n) (hN : n ≤ N)
    (short : (Real.log n)^2 ≤ d) :
    ENNReal.ofReal (Real.exp (-Real.log (4*N)^8)) +
      (n:ℝ≥0∞)*ENNReal.ofReal ((1+(n:ℝ))*2.1^4*(1.05*Real.sqrt 3/2)^d)
      ≤ 41*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) := by
  let x := Real.log n
  have d0 : (10000:ℝ) ≤ d := by exact_mod_cast hd
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nN : (n:ℝ) ≤ N := by exact_mod_cast hN
  have np : 0 < (n:ℝ) := by linarith
  have xp : 0 ≤ x := Real.log_nonneg n1
  have xu : 100*x ≤ d := by
    change x^2 ≤ d at short
    nlinarith only [short, d0, sq_nonneg (x-50)]
  have sq : Real.sqrt 3 ≤ 1.74 := by
    rw [Real.sqrt_le_iff]; norm_num
  have lens : (1.05*Real.sqrt 3/2)^d ≤ Real.exp (-(8/100:ℝ)*d) := by
    rw [mul_comm (-(8/100:ℝ)) (d:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (-(8/100:ℝ))]) _
  have first : Real.exp (-Real.log (4*N)^8) ≤ Real.exp (-(Real.log n)^2/20) := by
    have big : 1 ≤ Real.log (4*N) := by
      have l := Real.log_le_log (by norm_num : (0:ℝ)<2*2) (show 2*2 ≤ 4*(N:ℝ) by linarith)
      rw [Real.log_mul (by norm_num) (by norm_num)] at l
      linarith [Real.log_two_gt_d9]
    have le := Real.log_le_log np (show (n:ℝ) ≤ 4*N by linarith)
    apply Real.exp_le_exp.mpr
    nlinarith only [pow_le_pow_left₀ (Real.log_nonneg n1) le 2,
      pow_le_pow_right₀ big (by decide : 2 ≤ 8),sq_nonneg (Real.log n)]
  have second : (n:ℝ)*((1+(n:ℝ))*2.1^4*(1.05*Real.sqrt 3/2)^d) ≤
      40*Real.exp (-(Real.log n)^2/20) := by
    calc
      _ ≤ (n:ℝ)*((2*(n:ℝ))*20*Real.exp (-(8/100:ℝ)*d)) := by gcongr <;> norm_num; linarith
      _ = 40*(Real.exp x*Real.exp x*Real.exp (-(8/100:ℝ)*d)) := by dsimp [x]; rw [Real.exp_log np]; ring
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        dsimp only [x] at xu ⊢
        linarith only [xu,short,Nat.cast_nonneg (α:=ℝ) d]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat (n:=41),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [first,second])

/-- At short horizons we can control a single discrepancy of any size. -/
theorem short_maximal_join.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      ∀ s p q : ℕ, let n := p+q
      1 ≤ n → n ≤ baseHorizon α d → (Real.log n)^2 ≤ d →
      (Measure.infinitePi (fun _ : ℕ => μ)) {w | ∃ j ≤ q, intervalJoin cfg s p j w ≠ 0} ≤
        82*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) := by
  obtain ⟨h₀,hp₀,agree⟩ := ordinary_cutoff_agreement_through_base.{u}
  refine ⟨h₀,hp₀,?_⟩
  intro h₁ h1 low α pos sep
  filter_upwards [agree h₁ h1 low α pos sep, eventually_ge_atTop 10000] with d agree hd
  intro Ω _ μ _ cfg hp hc s p q n hn hN short
  have dp : 0 < d := by omega
  let := uniformDirection_probability dp
  let P := cutoffInnovationLaw dp μ
  let a := unitVolumeRadius d
  let N := baseHorizon α d
  let f (w : ℕ → Ω × sphere (0 : Space d) 1) (j : ℕ) := (w j).1
  let Y := sampledCutoffRun a cfg (0,∅)
  let E := {w | ∃ j ≤ N, intervalPath cfg 0 (f w) j ≠ (Y w j).1}
  let F := {w | ∃ i < n, (Y w (i+1)).1 ≠
    (Y w i).1 + freeCutoffIncrement a (cfg (w i).1) (w i).2}
  let tail := ENNReal.ofReal (Real.exp (-(Real.log n)^2/20))
  have hs : SparseCutoffState (d := d) a 1 (0,∅) := by
    obtain ⟨z,_⟩ := nonempty_of_measure_ne_zero (μ := μ.prod (uniformDirection d)) (s := univ) (by simp)
    refine ⟨0,fun _ => cfg z.1,fun _ => z.2,0,rfl,?_⟩
    intro x u hu
    apply (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans
    simp only [Finset.card_range,Nat.zero_add,Nat.cast_one,one_mul]
    exact one_le_pow₀ hu
  have bad : P (E ∪ F) ≤ 41*tail := by
    apply (measure_union_le _ _).trans
    apply le_trans _ (short_join_price hd hn hN short)
    exact add_le_add ((measure_mono (fun _ h => Or.inr h)).trans (agree dp hp hc))
      (cutoffRun_disagreement_through dp hp hc hs n)
  have shift (k : ℕ) : P ((noiseTail k) ⁻¹' (E ∪ F)) ≤ 41*tail :=
    (show MeasurePreserving (noiseTail k) P P from
      ⟨measurable_noiseTail k,noiseTail_law (μ.prod (uniformDirection d)) k⟩).measure_preimage_le _ |>.trans bad
  let J := {w | ∃ j ≤ q, intervalJoin cfg s p j w ≠ 0}
  have hm (k l : ℕ) : Measurable (intervalEndpoint cfg k l) :=
    (measurable_pi_apply l).comp (measurable_intervalPath hc k)
  have hJ : MeasurableSet J := by
    simp only [J,ofPred_exists,ofPred_and]
    refine MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter ?_
    exact (measurableSet_eq_fun (((hm s (p+j)).sub (hm s p)).sub (hm (s+p) j))
      (measurable_const (a := (0 : Space d)))).compl
  have hf : Measurable f := measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j))
  have hmap : P.map f = Measure.infinitePi (fun _ : ℕ => μ) := by
    simpa [P,f,cutoffInnovationLaw] using Measure.infinitePi_map_pi
      (fun _ : ℕ => μ.prod (uniformDirection d)) (f := fun _ => Prod.fst) (fun _ => measurable_fst)
  change (Measure.infinitePi (fun _ : ℕ => μ)) J ≤ _
  rw [← hmap,Measure.map_apply hf hJ]
  have sub : f ⁻¹' J ⊆ (noiseTail s) ⁻¹' (E ∪ F) ∪ (noiseTail (s+p)) ⁻¹' (E ∪ F) := by
    rintro w ⟨j,hj,mismatch⟩
    by_contra outside
    have step (k : ℕ) (ok : noiseTail k w ∉ E ∪ F) (i : ℕ) (hi : i < n) :
        intervalEndpoint cfg k (i+1) (f w) = intervalEndpoint cfg k i (f w) +
          freeCutoffIncrement a (cfg (w (k+i)).1) (w (k+i)).2 := by
      have trans (l : ℕ) (hl : l ≤ n) : intervalEndpoint cfg k l (f w) = (Y (noiseTail k w) l).1 := by
        have he : intervalPath cfg 0 (f (noiseTail k w)) l = (Y (noiseTail k w) l).1 :=
          not_ne_iff.mp (fun h => ok (Or.inl ⟨l,hl.trans hN,h⟩))
        simpa only [intervalEndpoint,intervalPath,f,noiseTail,Nat.zero_add] using he
      rw [trans (i+1) hi,trans i hi.le]
      exact not_ne_iff.mp (fun h => ok (Or.inr ⟨i,hi,h⟩))
    apply mismatch
    clear mismatch
    induction j with
    | zero =>
      have zero : intervalEndpoint cfg (s+p) 0 (f w) = 0 := rfl
      simp only [intervalJoin,Nat.add_zero,sub_self,zero]
    | succ j ih =>
      have eq := ih (by omega)
      unfold intervalJoin at eq ⊢
      rw [← Nat.add_assoc p j 1,step s (fun h => outside (Or.inl h)) _ (by dsimp [n]; omega),
        step (s+p) (fun h => outside (Or.inr h)) _ (by dsimp [n]; omega),Nat.add_assoc s p j]
      calc
        _ = intervalEndpoint cfg s (p+j) (f w) - intervalEndpoint cfg s p (f w) -
              intervalEndpoint cfg (s+p) j (f w) := by abel
        _ = 0 := eq
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add (shift s) (shift (s+p))).trans (le_of_eq (by dsimp [tail]; ring))))

/-- A uniform replacement for the maximal join estimate, under the manuscript's
earlier induction inputs. At short times the two walks agree with high probability.
In the intervening finite-base band the threshold retains its spatial scale. -/
theorem all_horizon_join.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h K : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 → 0 < K →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d < T →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let q := 1000*((d:ℝ)+B+1)
      let ε := 1/q
      let ν := poissonGreedyLaw μ cfg 0
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      (∀ j ∈ Finset.Ioc (d^100) (T-1), ν {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      (∀ s b l : ℕ, let n := b+l
        1 ≤ n → n ≤ T →
        let z := if n ≤ baseHorizon α d ∧ (d:ℝ) < (Real.log n)^2 ∧ Real.log n < 4*q*Real.log q
          then 26*unitVolumeRadius d * (Real.log (2*(n:ℝ)))^2 else (n:ℝ)^(2*ε)
        P {w | ∃ j ≤ l, z < ‖intervalJoin cfg s b j w‖} ≤
          82*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20))) ∧
      (∀ s u : ℕ, u ≤ T → (d:ℝ)^(-K)*Real.exp (α*d) ≤ Real.log u →
        P {w | ∃ j ≤ T-u, 2*((u+j:ℕ):ℝ)^(3*ε) < ‖intervalJoin cfg s u j w‖} ≤
          1000*ENNReal.ofReal (Real.exp (-(Real.log u)^2/20))) := by
  obtain ⟨h₀,h0,post⟩ := proposition_five_one.{u}
  obtain ⟨h₂,h2,base⟩ := base_maximal_join.{u}
  obtain ⟨h₃,h3,early⟩ := short_maximal_join.{u}
  refine ⟨min h₀ (min h₂ h₃),lt_min h0 (lt_min h2 h3),?_⟩
  intro h₁ h1 low α A B h K pos sep hA hB hp gap hK
  have low' := low.trans (min_le_right ..)
  filter_upwards [post h₁ h1 (low.trans (min_le_left ..)) α A B h K pos sep hA hB hp gap hK,
    base h₁ h1 (low'.trans (min_le_left ..)) α pos sep,
    early h₁ h1 (low'.trans (min_le_right ..)) α pos sep,eventually_ge_atTop 1] with d main base early hd
  intro T beyond Ω _ μ _ cfg poisson hc q ε ν P prior windows
  obtain ⟨late,localTail,_⟩ := main T beyond poisson hc prior windows
  refine ⟨?_,localTail⟩
  intro s b l n hn stop z
  by_cases hN : n ≤ baseHorizon α d
  · by_cases small : (Real.log n)^2 ≤ d
    · have zp : 0 ≤ z := by
        simp only [z,not_lt.mpr small,and_false,false_and,if_false]
        positivity
      apply (measure_mono ?_).trans (early poisson hc s b l hn hN small)
      rintro w ⟨j,hj,hit⟩
      exact ⟨j,hj,norm_pos_iff.mp (zp.trans_lt hit)⟩
    have threshold : 26*unitVolumeRadius d * (Real.log (2*(n:ℝ)))^2 ≤ z := by
      dsimp only [z]
      split
      · exact le_rfl
      · next other =>
          apply join_scale_absorption hd hn hB
          exact le_of_not_gt (fun short => other ⟨hN,lt_of_not_ge small,short⟩)
    apply (measure_mono ?_).trans ((base poisson hc s b l hn hN).trans ?_)
    · rintro w ⟨j,hj,hit⟩; exact ⟨j,hj,threshold.trans_lt hit⟩
    · have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have lo := Real.log_nonneg n1
      have le : Real.log n ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by linarith) (by linarith)
      apply mul_le_mul (by norm_num : (5:ℝ≥0∞)≤82) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) bot_le (by norm_num)
      nlinarith only [pow_le_pow_left₀ lo le 2,sq_nonneg (Real.log n)]
  · have eq : z=(n:ℝ)^(2*ε) := by simp [z,hN]
    rw [eq]
    exact (late s b l (lt_of_not_ge hN) stop).1.trans
      (mul_le_mul (by norm_num : (9:ℝ≥0∞) ≤ 82) le_rfl bot_le (by norm_num))

end Capacity.Paper62
