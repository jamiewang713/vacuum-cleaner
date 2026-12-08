import Paper62.HeavyBallSourceTest
import Paper62.HeavyBallSeedTest
import Paper62.HeavyBallComparisonTest
import Paper62.HeavyBallComparisonBudget
import Paper62.PropositionSixOne

/-! Buffered capacity of a fixed stopped history in the large-heavy-ball argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

/-- The lower bound from Proposition 6.1 at every monitored radius. The data of
the stopped play enter through the closed history and its local unit-ball cover.
All three tests are derived for the original walk under the earlier induction hypotheses. -/
theorem heavy_ball_buffered_capacity.{u} :
    ∃ G C a h₀ : ℝ, 0<G ∧ 0<C ∧ 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*((d:ℝ)+1))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ)≤s → 1000*s≤R →
      let ℓ := s^γ
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε δ →
      ∀ (o x : Space d) (F : Set (Space d)), IsClosed F → dist x o≤2.7*R →
      let E := cthickening 1 F ∩ ball x s
      (∀ v ∈ E, ∀ u : ℝ, 1≤u → ∃ K : Finset (Space d), (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ z ∈ K, ball z 1 ∧
        (K.card:ℝ)≤(5000000*Real.sqrt d)^(8*d)*(max s (u+2))^6) →
      ENNReal.ofReal (Real.exp (-G*d))*ENNReal.ofReal (Real.exp (-C*(d:ℝ)^4)*ℓ^(-a))*volume E ≤
        ENNReal.ofReal ((512:ℝ)^d*s^2*ℓ^d)*bufferedEscapeCapacity μ cfg (ball o (4*(R:ℝ))) (ball o (R:ℝ))
          x s F ⌈40*s^2/d⌉₊ (2*⌈(R:ℝ)^2/d⌉₊) := by
  obtain ⟨G,hs,Gp,hsp,source⟩ := heavy_ball_source_test.{u}
  obtain ⟨q₀,C,hi,qp,q1,Cp,hip,seed⟩ := heavy_ball_seed_test.{u}
  obtain ⟨hj,hjp,shared⟩ := heavy_ball_comparison_test.{u}
  let a := Real.log (2/q₀)/Real.log 2
  have ap : 0<a := div_pos (Real.log_pos ((one_lt_div qp).mpr (by linarith only [q1]))) (Real.log_pos (by norm_num))
  refine ⟨G,C,a,min hs (min hi hj),Gp,Cp,ap,lt_min hsp (lt_min hip hjp),?_⟩
  intro h₁ h1 small α A B h pos sep hA hB hpos gap
  have small' := small.trans (min_le_right ..)
  filter_upwards [source h₁ h1 (small.trans (min_le_left ..)) α A B h 4 pos sep hA hB hpos gap (by norm_num),
    seed h₁ h1 (small'.trans (min_le_left ..)) α A B h pos sep hA hB hpos gap,
    shared h₁ h1 (small'.trans (min_le_right ..)) α A B h pos sep hA hB hpos gap,
    heavy_ball_comparison_budget pos hB Gp.le Cp.le ap.le,heavy_ball_buffer_log_scale pos hB,
    entrance_log_scale pos 5 3,induction_log_scales pos,eventually_ge_atTop 8192] with d src enter pair pay scale grow scales hd
  intro n beyond R γ ε δ s band ratio ℓ Ω _ μ _ cfg poisson hc prior windows o x F closed center E packed
  have dr : (8192:ℝ)≤d := by exact_mod_cast hd
  have dp : (0:ℝ)<d := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have gp : 0<γ := by dsimp only [γ]; positivity
  have g1 : γ≤1/5 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dr,hB]
  have ep : 0<ε := by dsimp only [ε]; positivity
  have ge : γ/100=ε := by dsimp only [γ,ε]; field_simp; ring
  have de : γ/(100*(10*((d:ℝ)+1)))=δ := by dsimp only [δ]; rw [← ge]; field_simp
  have r1 : (1:ℝ)≤R := by
    have hR := (scales n beyond).1
    change Real.exp (α*d)/3≤Real.log R at hR
    have rp : 0<R := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Real.log_zero] at hR; linarith [Real.exp_pos (α*d)]
    exact_mod_cast rp
  have s1 : 1≤s := (Real.one_le_rpow r1 (by dsimp only [δ]; positivity)).trans ((Nat.le_ceil _).trans band)
  have sp := zero_lt_one.trans_le s1
  have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
  have ls : ℓ≤s := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 (show γ≤1 by linarith only [g1])
  have big : (d:ℝ)^3≤ℓ := (grow.trans (scale n beyond s (by rwa [de]))).trans (by linarith only [Real.log_le_sub_one_of_pos lp])
  have dim : 8192*(d:ℝ)≤s := by
    nlinarith only [big,ls,mul_le_mul_of_nonneg_right dr dp.le,mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ))]
  have l10 : 10≤ℓ := by nlinarith only [big,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8192) dr 3]
  have square : ℓ^2≤s := by
    dsimp only [ℓ]; rw [← Real.rpow_mul_natCast sp.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 (show γ*(2:ℕ)≤1 by push_cast; linarith only [g1])
  let T := ⌊(1/4096)*s^2/d⌋₊
  let m := ⌈40*s^2/d⌉₊
  let H := 2*⌈(R:ℝ)^2/d⌉₊
  let q := ⌊ℓ^(1/4:ℝ)⌋₊
  let Y := retainedCubeIndices x s ℓ F
  let e (j : ℕ) := ℓ/2+4*(s^2+j)^(3*ε)
  have ts : (T:ℝ)≤s^2 := by
    have h := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity : 0≤(1/4096)*s^2/d))
    change (T:ℝ)*d≤_ at h
    nlinarith only [h,mul_le_mul_of_nonneg_left d1 (Nat.cast_nonneg (α:=ℝ) T),sq_nonneg s]
  have mono : Monotone e := by
    intro i j ij
    have bases : s^2+(i:ℝ)≤s^2+(j:ℝ) := by linarith only [(Nat.cast_le.mpr ij : (i:ℝ)≤j)]
    have pow := Real.rpow_le_rpow (by positivity : 0≤s^2+(i:ℝ)) bases (by positivity : 0≤3*ε)
    dsimp only [e]; linarith only [pow]
  have l1 : 1≤ℓ := by linarith only [l10]
  obtain ⟨q1,_,clocks⟩ := heavy_ball_retained_clocks (d:=d) (by omega) dim ratio (by linarith only [l10]) square
  obtain ⟨foot,anchor,seed⟩ := enter n beyond s band ratio poisson hc prior windows o x F closed center
  let y := bufferedCubeCenter (d:=d) ℓ
  let r (k : GridIndex d) := dist (y k) (foot k)
  have eq (k) (hk : k∈Y) : r k=infDist (y k) F := (seed k hk).2.1
  have radii (k) (hk : k∈Y) : 0.9*ℓ≤r k ∧ r k≤1.1*ℓ := by rw [eq k hk]; exact ((mem_retainedCubeIndices (by omega) x s lp F k).mp hk).2
  obtain ⟨mc,disj,cell⟩ := bufferedCube_geometry (d:=d) (by omega) lp
  let c₀ := (Real.exp (-G*d)).toNNReal
  let p₀ := (Real.exp (-C*(d:ℝ)^4)*ℓ^(-a)).toNNReal
  let loss := (2000*Real.exp (-(Real.log ℓ)^2/500)).toNNReal
  have cost : (loss:ℝ≥0∞)=2000*ENNReal.ofReal (Real.exp (-(Real.log ℓ)^2/500)) := by
    change ENNReal.ofReal (_*_)=_; rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  apply proposition_six_one poisson (by omega) (ball o (4*(R:ℝ))) (ball o (R:ℝ)) F measurableSet_ball x s ℓ l1
    (by nlinarith only [mul_le_mul_of_nonneg_right l10 lp.le,square]) T m H ts (Finset.Icc q T)
    (fun t ht => Finset.mem_Icc.mpr ⟨q1.trans (Finset.mem_Icc.mp ht).1,(Finset.mem_Icc.mp ht).2⟩)
    Y (bufferedCube ℓ) y foot anchor (fun k _ => mc k) (fun i _ j _ ne => disj i j ne) e
    (fun j => by dsimp only [e]; positivity) mono c₀ p₀ loss
    (fun k hk => ⟨((mem_retainedCubeIndices (by omega) x s lp F k).mp hk).1,cell k,(seed k hk).1,(radii k hk).2,(seed k hk).2.2.1⟩)
    (fun k hk f hf => (eq k hk).le.trans (infDist_le_dist_of_mem hf))
  · intro k hk
    exact (clocks _ (radii k hk).1 (radii k hk).2).2.2.2
  · apply (src n beyond s band ratio poisson hc prior windows o x F center packed).trans_eq
    apply setLIntegral_congr_fun (isClosed_cthickening.measurableSet.inter measurableSet_ball)
    intro v _
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg (fun distToF : ℝ => poissonGreedyLaw μ cfg v
      (bufferedLastCut (ball o (4*(R:ℝ))) (ball o (R:ℝ)) (ball x (3*s)) F (bufferedCube ℓ k) ℓ e t T ⌈distToF^2⌉₊ m H))
      (eq k hk).symm
  · intro k hk; exact (seed k hk).2.2.2
  · intro v _ t ht k hk
    have test := pair n beyond s band ratio poisson hc prior windows o x v (capacityGridPoint (anchor k)) F t ht k hk
    rw [cost]
    let comparison (distance : ℝ) :=
      let b := ⌈distance^2⌉₊
      let I := bufferedSeedEntrance (ball o (4*(R:ℝ))) (y k) distance b
      ∃ Q : Measure (Path d × Path d), HasLaw Prod.fst (poissonGreedyLaw μ cfg v) Q ∧
        HasLaw Prod.snd (poissonGreedyLaw μ cfg (capacityGridPoint (anchor k))) Q ∧
        IndepFun (fun w => freezePath t w.1) Prod.snd Q ∧ IndepFun Prod.fst (fun w => freezePath b w.2) Q ∧
        Q {w | w.1 t ∈ bufferedCube ℓ k ∧ w.2 ∈ I ∧ ∃ j≤H-b, e j<dist (w.1 (t+j)) (w.2 (b+j))} ≤
          2000*ENNReal.ofReal (Real.exp (-(Real.log ℓ)^2/500))
    exact (congrArg comparison (eq k hk)).mpr test
  · rw [cost]; exact pay n beyond s (by rwa [de]) x F

end Capacity.Paper62
