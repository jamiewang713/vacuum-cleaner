import Paper62.BrownianRouteSegments
import Paper62.LargeRouteScales

/-! The first two segments for a large monitor with small s/R. The
endpoint is genuinely remote before the independent inward test begins. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

theorem tube_segment_position {σ e b : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (a y c : Space d) (ha : dist a c ≤ b) (hy : dist y c ≤ b) (f : BrownianTrajectory d)
    (tube : f ∈ segmentTube σ T (y-a) e) (t : ℝ≥0) (ht : t ≤ T) : dist (a+σ • f t) c ≤ b+e := by
  let q := (t:ℝ)/T
  have qp : 0 ≤ q := div_nonneg t.coe_nonneg (show (0:ℝ) ≤ T from T.coe_nonneg)
  have qu : q ≤ 1 := (div_le_one (show (0:ℝ)<T from hT)).mpr ht
  have lin : a+σ • f t-c = (σ • f t-q • (y-a))+((1-q) • (a-c)+q • (y-c)) := by
    simp only [smul_sub,sub_smul,one_smul]; abel
  have one : ‖(1-q) • (a-c)‖ ≤ (1-q)*b := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ha (by linarith)
  have two : ‖q • (y-c)‖ ≤ q*b := by
    rw [norm_smul,Real.norm_of_nonneg qp,← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hy qp
  have near := tube t ht
  change ‖σ • f t-q • (y-a)‖ ≤ e at near
  rw [dist_eq_norm,lin]
  exact (norm_add_le _ _).trans (by linarith [norm_add_le ((1-q) • (a-c)) (q • (y-c))])

theorem tube_segment_endpoint {σ e : ℝ} {T : ℝ≥0} (hT : 0 < T) (a y : Space d)
    (f : BrownianTrajectory d) (tube : f ∈ segmentTube σ T (y-a) e) : dist (a+σ • f T) y ≤ e := by
  have endpt := tube T le_rfl
  change ‖σ • f T-((T:ℝ)/T) • (y-a)‖ ≤ e at endpt
  rw [div_self (show (0:ℝ)<T from hT).ne',one_smul] at endpt
  rw [dist_eq_norm,show a+σ • f T-y = σ • f T-(y-a) by abel]; exact endpt

theorem shifted_segment_error (v y : Space d) (σ : ℝ) (f : BrownianTrajectory d) (t a : ℝ≥0) :
    dist (v+σ • f (t+a)) (y+σ • trajectoryAfter t f a) = dist (v+σ • f t) y := by
  change dist (v+σ • f (t+a)) (y+σ • (f (t+a)-f t)) = _
  rw [smul_sub,dist_eq_norm,dist_eq_norm]; congr 1; abel

/-- The observed prefix through q stays in the collar, stays in the
early test ball through T, and ends at distance at least Ms from x. -/
def remoteEntrance (v x o : Space d) (σ R s M : ℝ) (T q : ℕ) : Set (BrownianTrajectory d) :=
  {f | (∀ j ≤ T, dist (v+σ • f (j:ℕ)) x ≤ 1.5*s) ∧
    (∀ j ≤ q, dist (v+σ • f (j:ℕ)) o ≤ 2.7002*R) ∧ M*s ≤ dist (v+σ • f (q:ℕ)) x}

theorem remoteEntrance_past (v x o : Space d) (σ R s M : ℝ) {T q : ℕ} (tq : T ≤ q) :
    MeasurableSet[euclideanBrownianPast (fun t (f : BrownianTrajectory d) => f t) q] (remoteEntrance v x o σ R s M T q) := by
  let := euclideanBrownianPast (fun t (f : BrownianTrajectory d) => f t) (q:ℝ≥0)
  have ev (j : ℕ) (hj : j ≤ q) : Measurable (fun f : BrownianTrajectory d => v+σ • f (j:ℕ)) :=
    measurable_const.add ((euclideanBrownianPast_eval (V := fun t (f : BrownianTrajectory d) => f t) (Nat.cast_le.mpr hj)).const_smul σ)
  simp only [remoteEntrance,ofPred_and,ofPred_forall]
  apply (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
    measurableSet_le ((ev j (hj.trans tq)).dist measurable_const) measurable_const).inter
  exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
    measurableSet_le ((ev j hj).dist measurable_const) measurable_const).inter
    (measurableSet_le measurable_const ((ev q le_rfl).dist measurable_const))

set_option maxHeartbeats 900000 in
theorem large_route_remote_entrance_buffer {M : ℝ} (hM : 8 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ {d N T m H : ℕ} {R s h : ℝ}, LargeRouteScales d N R s h T m H →
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (v x o : Space d) {σ : ℝ}, σ ∈ Icc 0.1 0.4 → dist x o ≤ 2.7*R →
      dist v x ≤ s+3*unitVolumeRadius d+3 → (M+4)*s ≤ R/10000 →
      ENNReal.ofReal (Real.exp (-L*d)) ≤ Q (remoteEntrance v x o σ R s M T (m/2) ∩
        {f | ∀ j≤T, dist (v+σ • f (j:ℕ)) x ≤ 1.25*s}) := by
  obtain ⟨L,hL,pair⟩ := brownian_two_segment_tube (by norm_num : (0:ℝ)<1/100) (show 0 ≤ M+4 by linarith)
  refine ⟨L,hL,?_⟩
  intro d N T m H R s h sc Q hQ v x o σ band center near small
  let q := m/2
  let k := q-T
  have tp : (0:ℝ≥0) < T := Nat.cast_pos.mpr sc.cutoff_pos
  have kp : (0:ℝ≥0) < k := Nat.cast_pos.mpr (Nat.sub_pos_of_lt sc.cutoff_lt_cut)
  have tk : T+k=q := Nat.add_sub_of_le sc.cutoff_lt_cut.le
  have sp := sc.testRadius
  let i : Fin d := ⟨0,sc.dimension⟩
  let y := x+EuclideanSpace.single i ((M+1)*s)
  have yx : dist y x = (M+1)*s := by
    simp [y,dist_eq_norm,Real.norm_of_nonneg (mul_nonneg (by linarith : 0 ≤ M+1) sp.le)]
  have vnear : dist v x ≤ 1.2*s := by linarith [sc.start_slack]
  have reach : ‖y-v‖ ≤ (M+4)*Real.sqrt d*Real.sqrt k := by
    rw [← dist_eq_norm]
    have low := mul_le_mul_of_nonneg_left sc.entrance_lower (by linarith : 0 ≤ M+4)
    change (M+4)*s ≤ (M+4)*(Real.sqrt d*Real.sqrt k) at low
    linarith [dist_triangle y x v,dist_comm x v]
  have zero : ‖(0:Space d)‖ ≤ (M+4)*Real.sqrt d*Real.sqrt T := by
    rw [norm_zero]; exact mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let a := (1/100)*Real.sqrt d*Real.sqrt T
  let b := (1/100)*Real.sqrt d*Real.sqrt k
  have au : a ≤ s/100 := by dsimp [a]; linarith [sc.early_upper]
  have bu : b ≤ s/20 := by change (1/100)*Real.sqrt d*Real.sqrt (m/2-T:ℕ) ≤ s/20; linarith [sc.entrance_upper]
  apply (pair sc.dimension hQ T k tp kp band 0 (y-v) zero reach).trans (measure_mono ?_)
  rintro f ⟨one,two⟩
  simp only [NNReal.coe_natCast] at one two
  change f ∈ segmentTube σ T 0 a at one
  change trajectoryAfter T f ∈ segmentTube σ k (y-v) b at two
  have first (j : ℕ) (hj : j ≤ T) : dist (v+σ • f (j:ℕ)) v ≤ a := by
    have bound := one j (Nat.cast_le.mpr hj)
    simpa only [smul_zero,sub_zero,dist_eq_norm,add_sub_cancel_left] using bound
  have vT := first T le_rfl
  have cap (j : ℕ) (lo : T ≤ j) (hi : j ≤ q) : dist (v+σ • f (j:ℕ)) x ≤ (M+1)*s+b+a := by
    let n := j-T
    have jn : (T:ℝ≥0)+(n:ℝ≥0)=j := by exact_mod_cast (Nat.add_sub_of_le lo)
    have nk : n ≤ k := Nat.sub_le_sub_right hi T
    have self : dist v x ≤ (M+1)*s := by nlinarith [mul_le_mul_of_nonneg_right hM sp.le]
    have bound := tube_segment_position kp v y x self yx.le (trajectoryAfter T f) two n (Nat.cast_le.mpr nk)
    have shift := shifted_segment_error v v σ f T n
    rw [jn] at shift
    linarith [dist_triangle (v+σ • f (j:ℕ)) (v+σ • trajectoryAfter T f n) x]
  have early (j : ℕ) (hj : j≤T) : dist (v+σ • f (j:ℕ)) x ≤ 1.25*s := by
    linarith only [dist_triangle (v+σ • f (j:ℕ)) v x,first j hj,au,vnear,sp]
  refine ⟨⟨fun j hj => by linarith only [early j hj,sp],?_,?_⟩,early⟩
  · intro j hj
    by_cases lo : T ≤ j
    · linarith [cap j lo hj,dist_triangle (v+σ • f (j:ℕ)) x o,sc.radius]
    · have mpos := mul_le_mul_of_nonneg_right hM sp.le
      linarith [dist_triangle (v+σ • f (j:ℕ)) v x,dist_triangle (v+σ • f (j:ℕ)) x o,first j (le_of_not_ge lo),sc.radius]
  · have endpt := tube_segment_endpoint kp v y (trajectoryAfter T f) two
    have shift := shifted_segment_error v v σ f T k
    rw [show (T:ℝ≥0)+(k:ℝ≥0)=q by exact_mod_cast tk] at shift
    change M*s ≤ dist (v+σ • f (q:ℕ)) x
    linarith [dist_triangle (v+σ • f (q:ℕ)) (v+σ • trajectoryAfter T f k) y,
      dist_triangle y (v+σ • f (q:ℕ)) x,dist_comm y (v+σ • f (q:ℕ))]

theorem large_route_remote_entrance {M : ℝ} (hM : 8 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ {d N T m H : ℕ} {R s h : ℝ}, LargeRouteScales d N R s h T m H →
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (v x o : Space d) {σ : ℝ}, σ ∈ Icc 0.1 0.4 → dist x o ≤ 2.7*R →
      dist v x ≤ s+3*unitVolumeRadius d+3 → (M+4)*s ≤ R/10000 →
      ENNReal.ofReal (Real.exp (-L*d)) ≤ Q (remoteEntrance v x o σ R s M T (m/2)) := by
  obtain ⟨L,hL,entrance⟩ := large_route_remote_entrance_buffer hM
  refine ⟨L,hL,?_⟩
  intro d N T m H R s h sc Q hQ v x o σ band center near small
  exact (entrance sc hQ v x o band center near small).trans (measure_mono inter_subset_left)

end Capacity.Paper62
