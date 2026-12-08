import Paper62.EntranceTerminalTest
import Paper62.EntranceDoublingStep

/-! The final transfer from the Brownian test to the entrance event on the original proposal stream. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal
namespace Capacity.Paper62

theorem frozen_walk_prefix_indep {d n : ℕ} {Ω X Y : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {M : Measure X} {L : X → ℕ → Ω} {R : X → Y}
    {cfg : Ω → Configuration d} (hc : Measurable cfg) (z : Space d)
    (ind : IndepFun (fun w => fun j : Fin n => L w j.val) R M) :
    IndepFun (fun w => freezePath n (fun j => z+intervalEndpoint cfg 0 j (L w))) R M := by
  let fill (p : Fin n → Ω) (j : ℕ) := if h : j<n then p ⟨j,h⟩ else Classical.ofNonempty
  have mf : Measurable fill := by
    apply measurable_pi_lambda; intro j; by_cases hj : j<n
    · simpa only [fill,dif_pos hj] using (measurable_pi_apply (X:=fun _ : Fin n => Ω) ⟨j,hj⟩)
    · simpa only [fill,dif_neg hj] using (measurable_const : Measurable fun _ : Fin n → Ω => Classical.ofNonempty)
  let V (p : Fin n → Ω) := freezePath n (fun j => z+intervalEndpoint cfg 0 j (fill p))
  have mV : Measurable V := (measurable_freezePath n).comp (measurable_pi_lambda _ fun j =>
    measurable_const.add (((measurable_pi_apply j).comp (measurable_intervalPath hc 0)).comp mf))
  have id : V ∘ (fun w => fun j : Fin n => L w j.val) =
      fun w => freezePath n (fun j => z+intervalEndpoint cfg 0 j (L w)) := by
    funext w i
    apply congrArg (z+·)
    apply intervalEndpoint_congr
    intro k hk
    simp only [zero_add,fill,dif_pos (hk.trans_le (min_le_right ..))]
  simpa only [id,Function.id_comp] using ind.comp mV measurable_id

/-- The terminal probability loss is charged once outside the entire successful prefix, with no
conditioning assumption on the comparison error. The endpoint and all search balls use the
original continued walk. -/
theorem entrance_terminal_step {κ : ℝ} (width : 0<κ) :
    ∃ C : ℝ, 0<C ∧ ∀ {d n T : ℕ}, 0<d → 0<n → 0<T → ∀ {Ω : Type*} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}, Measurable cfg →
      ∀ (e z : Space d) (D : Set (Space d)) (s K a : ℝ), ‖e‖=1 → 100≤a → 1≤K*Real.sqrt d →
      100*(K*Real.sqrt d)^2*a ≤ s → s ≤ 2*Real.sqrt T → κ*Real.sqrt T/d ≤ a/16 →
      dist z (s • e)<s+1 → ball (s • e) (3*s+4) ⊆ D ∩ (cthickening 5 Dᶜ)ᶜ →
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      let Z := fun w j => z+intervalEndpoint cfg 0 j w
      ∀ {M : Measure ((ℕ → Ω) × BrownianTrajectory d)} [IsProbabilityMeasure M] {σ : ℝ}, σ ∈ Icc 0.1 0.4 →
        HasLaw Prod.fst P M → StandardBrownianMotion (fun t w => w.2 t) M →
        IndepFun (fun w => fun j : Fin n => w.1 j.val) Prod.snd M → ∀ err : ℝ,
        M.real {w | ∃ j ≤ T, a/16 < dist (Z w.1 (n+j)-Z w.1 n) (σ • w.2 j)} ≤ err →
        Real.exp (-C*(d:ℝ)^4)*P.real (Z ⁻¹' entranceDepthAt e s K a n)-err ≤
          P.real (Z ⁻¹' bufferedSeedEntrance D (s • e) s (n+T)) := by
  obtain ⟨C,cp,test⟩ := entrance_terminal_test width
  refine ⟨C,cp,?_⟩
  intro d n T hd hn hT Ω _ μ _ cfg hc e z D s K a unit large scale room time narrow start ambient P Z M _ σ band stream br ind err tail
  have := nonempty_of_isProbabilityMeasure μ
  let X := fun w : (ℕ → Ω) × BrownianTrajectory d => freezePath n (Z w.1)
  let A := entranceDepthAt e s K a n
  let y := s • e
  let v (Y : Path d) := y-Y n
  have mZ : Measurable Z := measurable_pi_lambda _ fun j =>
    measurable_const.add ((measurable_pi_apply j).comp (measurable_intervalPath hc 0))
  have mX : Measurable X := (measurable_freezePath n).comp (mZ.comp measurable_fst)
  have mA := measurableSet_entranceDepthAt e s K a n
  have mv : Measurable v := measurable_const.sub (measurable_pi_apply n)
  have reach (Y : Path d) (hY : Y ∈ A) : ‖v Y‖ ≤ 2*Real.sqrt T := by
    have h := hY.1 n hn le_rfl
    change ‖y-Y n‖ ≤ _
    rw [← dist_eq_norm,dist_comm]
    linarith only [h,time]
  have frozen (w : (ℕ → Ω) × BrownianTrajectory d) (j : ℕ) (hj : j≤n) : X w j=Z w.1 j := by simp [X,freezePath,min_eq_left hj]
  have past : X ⁻¹' A = Prod.fst ⁻¹' (Z ⁻¹' A) := by
    ext w
    change X w ∈ entranceDepthAt e s K a n ↔ Z w.1 ∈ entranceDepthAt e s K a n
    simp only [entranceDepthAt,mem_ofPred_eq,frozen w n le_rfl]
    apply and_congr_left; intro _
    apply forall_congr'; intro j; apply forall_congr'; intro _; apply forall_congr'; intro hj; rw [frozen w j hj]
  have testMass := test hd mX measurable_snd br (frozen_walk_prefix_indep (L:=Prod.fst) hc z ind) mA v mv T hT reach band
  let G := {w : (ℕ → Ω) × BrownianTrajectory d | X w ∈ A ∧ ∀ j : ℕ, j≤T →
    ‖σ • w.2 j-((j:ℝ)/T) • v (X w)‖ ≤ κ*Real.sqrt T/d}
  have mass : Real.exp (-C*(d:ℝ)^4)*P.real (Z ⁻¹' A) ≤ M.real G := by
    have h := ENNReal.toReal_mono (measure_ne_top M G) testMass
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,past] at h
    have eq : M (Prod.fst ⁻¹' (Z ⁻¹' A))=P (Z ⁻¹' A) := stream.measure_eq (mA.preimage mZ)
    rwa [eq] at h
  have ap : 0<a := by linarith only [large]
  have sr : a ≤ s := by
    have k2 := one_le_pow₀ scale (n:=2)
    linarith only [mul_le_mul_of_nonneg_right k2 ap.le,room,ap]
  let bad := {w : (ℕ → Ω) × BrownianTrajectory d | ∃ j ≤ T, a/16 < dist (Z w.1 (n+j)-Z w.1 n) (σ • w.2 j)}
  let E := bufferedSeedEntrance D y s (n+T)
  have incl : G ⊆ (Prod.fst ⁻¹' (Z ⁻¹' E)) ∪ bad := by
    rintro w ⟨hX,good⟩
    by_cases failed : w ∈ bad
    · exact Or.inr failed
    apply Or.inl
    have hY : Z w.1 ∈ A := by
      have h : w ∈ X ⁻¹' A := hX
      rwa [past] at h
    let x := Z w.1 n
    have deep : dist x y ≤ s-a/4 := by
      have h := (entrance_doubling_landing unit ap scale room hY.2.1 hY.2.2 (v:=0) (b:=0)
        (by rw [inner_zero_right,add_zero]; constructor <;> linarith only [hY.2.1.1,hY.2.1.2,ap])
        (by rw [norm_zero]; linarith only [mul_le_mul_of_nonneg_right scale ap.le,ap])
        (by rw [dist_self]; positivity)).1
      simpa using h
    have land (j : ℕ) (hj : j≤T) :
        Z w.1 (n+j) ∈ ball y (s-6) ∧ (j=T → Z w.1 (n+j) ∈ ball y (s/3)) := by
      let u := (j:ℝ)/T
      have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
      have unitTime : u ∈ Icc (0:ℝ) 1 := ⟨by dsimp only [u]; positivity,(div_le_one tp).mpr (by exact_mod_cast hj)⟩
      have near := good j hj
      change ‖σ • w.2 j-u • (y-X w n)‖ ≤ _ at near
      rw [frozen w n le_rfl] at near
      have paid : dist (Z w.1 (n+j)-x) (σ • w.2 j) ≤ a/16 := le_of_not_gt fun far => failed ⟨j,hj,far⟩
      have tri := dist_triangle (Z w.1 (n+j)-x) (σ • w.2 j) (u • (y-x))
      have move : dist (Z w.1 (n+j)) ((1-u) • x+u • y) ≤ a/8 := by
        rw [dist_eq_norm,show Z w.1 (n+j)-((1-u) • x+u • y) = (Z w.1 (n+j)-x)-u • (y-x) by module,← dist_eq_norm]
        change ‖σ • w.2 j-u • (y-x)‖ ≤ _ at near
        rw [← dist_eq_norm] at near
        linarith only [tri,paid,near,narrow]
      have done := entrance_terminal_landing large sr deep unitTime move
      exact ⟨done.1,fun h => done.2 (by simp [u,h,tp.ne'])⟩
    apply bufferedSeedEntrance_of_landings (by simpa [Z,intervalEndpoint,intervalPath,Demon.samplePath,Demon.commonStepRun,Demon.initialObservation] using start) _ ((land T le_rfl).2 rfl) ambient
    intro j hj
    by_cases early : j+1≤n
    · exact hY.1 (j+1) (by omega) early
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n≤j+1 by omega)
      rw [hk]; exact (land k (by omega)).1
  have price := (measureReal_mono (μ:=M) incl (measure_ne_top M _)).trans (measureReal_union_le _ _)
  have after : M.real (Prod.fst ⁻¹' (Z ⁻¹' E)) = P.real (Z ⁻¹' E) :=
    congrArg ENNReal.toReal (stream.measure_eq ((measurableSet_bufferedSeedEntrance D y s (n+T)).preimage mZ))
  rw [after] at price
  linarith only [mass,price,tail]

end Capacity.Paper62

