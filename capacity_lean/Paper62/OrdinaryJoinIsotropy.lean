import Paper62.BlockExitCoupling
import Capacity.DemonSampledTranslation

/-! Simultaneous rotation of the full interval and both pieces of an ordinary join. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem rotate_ordinary_step (T : Space d ≃ₗᵢ[ℝ] Space d) (n : ℕ)
    (o o' : Unit × Demon.Record d) (q : Configuration d)
    (hi : q.1.Infinite) (ht : InjOn (dist (0 : Space d)) q.1)
    (hx : o'.2.2 n = T (o.2.2 n)) (hh : Demon.history o'.2 n = T '' Demon.history o.2 n) :
    let π := Demon.stay (univ : Set (Space d)) Unit
    let A := Demon.commonStep π n (o,q)
    let B := Demon.commonStep π n (o',isometryConfiguration T q)
    B.2.2 (n+1) = T (A.2.2 (n+1)) ∧ Demon.history B.2 (n+1) = T '' Demon.history A.2 (n+1) := by
  intro π A B
  let u := o.2.2 n
  let Q := translateConfiguration u q
  have hQ : (translateConfiguration (o'.2.2 n) (isometryConfiguration T q)).1 = T '' Q.1 := by
    change (fun y => o'.2.2 n + y) '' (T '' q.1) = T '' ((fun y => u+y) '' q.1)
    rw [hx,image_image,image_image]
    simp only [map_add,u]
  have ties : InjOn (dist u) Q.1 := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ eq
    have hdist (v : Space d) : dist u (u+v) = dist 0 v := by rw [dist_eq_norm,dist_eq_norm]; simp
    exact congrArg (u+·) (ht hy hz ((hdist y).symm.trans (eq.trans (hdist z))))
  have inf : Q.1.Infinite := hi.image (show Function.Injective (fun y : Space d => u+y) from
    fun _ _ eq => add_left_cancel eq).injOn
  let S := Q.1 \ closure (Demon.history o.2 n)
  have exterior : (translateConfiguration (o'.2.2 n) (isometryConfiguration T q)).1 \
      closure (Demon.history o'.2 n) = T '' S := by
    have cl : T '' closure (Demon.history o.2 n) = closure (T '' Demon.history o.2 n) :=
      T.toHomeomorph.image_closure _
    rw [hQ,hh,← cl]
    exact (image_sdiff T.injective _ _).symm
  have hn : B.2.2 (n+1) = T (A.2.2 (n+1)) := by
    simp only [A,B,Demon.commonStep,Demon.resampledStep_endpoint,Demon.next_exterior,π,Demon.center_stay]
    rw [exterior,hx]
    simpa only [Finset.image_empty] using nearestUnvisited_linearIsometry
      (Q.2.mono (sdiff_subset (t:=closure (Demon.history o.2 n)))) (Q.2.infinite_sdiff_bounded inf (Demon.history_bounded o.2 n).closure)
      u (ties.mono sdiff_subset) T ∅
  refine ⟨hn,?_⟩
  dsimp only [A,B,Demon.commonStep] at hn ⊢
  rw [Demon.resampledStep_history,Demon.resampledStep_history,hh,hn]
  have ball_eq (v : Space d) (r : ℝ) : T '' ball v r = ball (T v) r := T.toIsometryEquiv.image_ball _ _
  simp only [π,Demon.center_stay,hx,image_union,image_singleton,T.dist_map,ball_eq]

private theorem rotate_ordinary_interval (T : Space d ≃ₗᵢ[ℝ] Space d) (Q : ℕ → Configuration d)
    (hi : ∀ j, (Q j).1.Infinite) (ht : ∀ j, InjOn (dist (0 : Space d)) (Q j).1) (s m : ℕ) :
    intervalEndpoint id s m (fun j => isometryConfiguration T (Q j)) = T (intervalEndpoint id s m Q) := by
  let run (F : ℕ → Configuration d) := Demon.commonStepRun (Demon.stay univ Unit) 0
    (Demon.initialObservation () (0:Space d)) (fun j => F (s+j))
  let rot (j : ℕ) := isometryConfiguration T (Q j)
  have state (j : ℕ) : (run rot j).2.2 j = T ((run Q j).2.2 j) ∧
      Demon.history (run rot j).2 j = T '' Demon.history (run Q j).2 j := by
    induction j with
    | zero => simp [run,Demon.commonStepRun,Demon.initialObservation,Demon.history]
    | succ k ih =>
      simpa only [run,Demon.commonStepRun,Nat.zero_add,rot] using
        rotate_ordinary_step T k (run Q k) (run rot k) (Q (s+k)) (hi _) (ht _) ih.1 ih.2
  simpa only [intervalEndpoint,intervalPath,Demon.samplePath,Nat.zero_add,id_eq,run,rot] using (state m).1

/-- A common rotation acts on the join, even though its three endpoints use
overlapping innovations. Radial ties have probability zero for every proposal. -/
theorem ordinary_join_isotropic {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) (s a b : ℕ) :
    OrthogonallyInvariant ((Measure.infinitePi (fun _ : ℕ => μ)).map (intervalJoin cfg s a b)) := by
  intro T
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let F (w : ℕ → Ω) (j : ℕ) := cfg (w j)
  let G (w : ℕ → Ω) (j : ℕ) := isometryConfiguration T (F w j)
  have mF : Measurable F := measurable_pi_lambda _ fun j => hc.comp (measurable_pi_apply j)
  have mG : Measurable G := measurable_pi_lambda _ fun j =>
    (measurable_isometryConfiguration T).comp (hc.comp (measurable_pi_apply j))
  have cfgEq : μ.map (isometryConfiguration T ∘ cfg) = μ.map cfg := by
    ext1 E hE
    rw [Measure.map_apply ((measurable_isometryConfiguration T).comp hc) hE,Measure.map_apply hc hE]
    exact (hp.linearIsometry T).configuration_event_probability_eq hp hE
  have law : P.map G = P.map F := by
    change (Measure.infinitePi _).map (fun w j => (isometryConfiguration T ∘ cfg) (w j)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => (measurable_isometryConfiguration T).comp hc)]
    change _ = (Measure.infinitePi _).map (fun w j => cfg (w j))
    rw [Measure.infinitePi_map_pi _ (fun _ => hc),cfgEq]
  let J := intervalJoin (id : Configuration d → Configuration d) s a b
  have mE (u m : ℕ) : Measurable (intervalEndpoint (id : Configuration d → _) u m) :=
    (measurable_pi_apply m).comp (measurable_intervalPath measurable_id u)
  have mJ : Measurable J := ((mE s (a+b)).sub (mE s a)).sub (mE (s+a) b)
  have clean : ∀ᵐ w ∂P, ∀ j, (F w j).1.Infinite ∧ InjOn (dist (0:Space d)) (F w j).1 := by
    apply ae_all_iff.mpr
    intro j
    have one : ∀ᵐ z ∂μ, (cfg z).1.Infinite ∧ InjOn (dist (0:Space d)) (cfg z).1 := by
      filter_upwards [hp.ae_infinite hd,hp.radial_injective_ae hd (0:Space d)] with z inf inj
      exact ⟨inf,inj 0 (mem_insert _ _)⟩
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).quasiMeasurePreserving.ae one
  have orbit : J ∘ G =ᵐ[P] T ∘ J ∘ F := by
    filter_upwards [clean] with w hw
    have eq := rotate_ordinary_interval T (F w) (fun j => (hw j).1) (fun j => (hw j).2)
    simp only [Function.comp_apply,J,intervalJoin,G,eq,map_sub]
  change (P.map (J ∘ F)).map T = P.map (J ∘ F)
  rw [Measure.map_map T.continuous.measurable (mJ.comp mF)]
  exact (Measure.map_congr orbit.symm).trans ((Measure.map_map mJ mG).symm.trans
    (law ▸ Measure.map_map mJ mF))

/-- Radial truncation at any radius preserves centering of the actual join. -/
theorem truncated_ordinary_join_centered {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) (s a b : ℕ) (R : ℝ) :
    (∫ w, truncateVector R (intervalJoin cfg s a b w) ∂Measure.infinitePi (fun _ : ℕ => μ)) = 0 := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let J := intervalJoin cfg s a b
  have mE (u m : ℕ) := (measurable_pi_apply m).comp (measurable_intervalPath hc u)
  have mJ : Measurable J := ((mE s (a+b)).sub (mE s a)).sub (mE (s+a) b)
  have mX := (measurable_truncateVector R).comp mJ
  have iso : OrthogonallyInvariant ((P.map J).map (truncateVector R)) := by
    intro T
    rw [Measure.map_map T.continuous.measurable (measurable_truncateVector R)]
    rw [show T ∘ truncateVector R = truncateVector R ∘ T from funext fun y => (truncateVector_isometry R T y).symm,
      ← Measure.map_map (measurable_truncateVector R) T.continuous.measurable,ordinary_join_isotropic hp hc hd s a b T]
  have mean := isotropic_mean_zero _ iso
  rw [Measure.map_map (measurable_truncateVector R) mJ] at mean
  exact (integral_map (μ:=P) mX.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm.trans mean

end Capacity.Paper62
