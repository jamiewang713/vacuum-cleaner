import Paper62.SlabPasting

/-! The joint marginal of a fresh slab and its Brownian increments after pasting. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

/-- One law realizes every specified slab coupling on its assigned interval.
The bound can be read at any shorter horizon and at any deterministic barrier. -/
theorem slab_comparison_pasting {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hc : Measurable cfg)
    (cut : ℕ → ℕ) (mono : Monotone cut) (start : cut 0 = 0)
    (M : Fin (K+1) → Measure ((ℕ → Ω) × BrownianTrajectory d)) [∀ i, IsProbabilityMeasure (M i)]
    (stream : ∀ i, HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) (M i))
    (bm : ∀ i, StandardBrownianMotion (fun t z => z.2 t) (M i)) :
    ∃ Q : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure Q ∧
      HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q ∧ StandardBrownianMotion (fun t z => z.2 t) Q ∧
      ∀ (i : Fin (K+1)) (n : ℕ), (i.val < K → cut i+n ≤ cut (i.val+1)) →
      ∀ (σ : ℝ) (R : ℕ → ℝ),
        Q {z | ∃ j ≤ n, R j < ‖intervalEndpoint cfg (cut i) j z.1-
          σ • (z.2 (cut i+j : ℕ)-z.2 (cut i))‖} =
        M i {z | ∃ j ≤ n, R j < ‖intervalEndpoint cfg (cut i) j z.1-σ • z.2 j‖} := by
  let Z := (ℕ → Ω) × BrownianTrajectory d
  let A := Measure.pi M
  let X := selectedSlabStream (d:=d) (Ω:=Ω) (slabOwner K cut)
  let t (i : ℕ) := (cut i : ℝ≥0)
  have mt : Monotone t := fun _ _ h => Nat.cast_le.mpr (mono h)
  let F := pastedSlabBrownian (Ω:=Ω) (d:=d) (K:=K) t
  have hX : MeasurePreserving X A _ := selected_slab_stream_law μ M stream _
  have hF : StandardBrownianMotion (fun s z => F z s) A := pasted_slab_brownian_law M bm t mt (by simp [t,start])
  let π (z : Fin (K+1) → Z) := (X z,F z)
  have mπ : Measurable π := hX.measurable.prodMk (measurable_trajectory hF.measurable)
  let Q := A.map π
  have path : HasLaw (Prod.snd : Z → _) (A.map F) Q := ⟨measurable_snd.aemeasurable,Measure.map_map measurable_snd mπ⟩
  refine ⟨Q,Measure.isProbabilityMeasure_map mπ.aemeasurable,
    ⟨measurable_fst.aemeasurable,(Measure.map_map measurable_fst mπ).trans hX.map_eq⟩,
    (standardBrownian_trajectory_law hF (fun z => (F z).continuous)).pullback measurable_snd path,?_⟩
  intro i n stop σ R
  let Y (j : ℕ) (z : Z) := intervalEndpoint cfg (cut i) j z.1
  have mY (j) : Measurable (Y j) := ((measurable_pi_apply j).comp (measurable_intervalPath hc _)).comp measurable_fst
  let G (z : Z) (j : ℕ) := z.2 (cut i+j : ℕ)-z.2 (cut i)
  let bad (B : Z → ℕ → Space d) := {z | ∃ j ≤ n, R j < ‖Y j z-σ • B z j‖}
  have meas (B : Z → ℕ → Space d) (mB : ∀ j, Measurable (fun z => B z j)) : MeasurableSet (bad B) := by
    have eq : bad B = ⋃ j : ℕ, ⋃ (_ : j ≤ n), {z | R j < ‖Y j z-σ • B z j‖} := by ext; simp [bad]
    rw [eq]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const ((mY j).sub ((mB j).const_smul σ)).norm
  let B (z : Z) (j : ℕ) := z.2 j
  have ev := measurePreserving_eval M i
  change A.map π (bad G) = M i (bad B)
  rw [Measure.map_apply mπ (meas G (fun j => ((measurable_trajectory_eval (cut i+j : ℕ)).sub
    (measurable_trajectory_eval (cut i))).comp measurable_snd)),
    ← ev.map_eq,Measure.map_apply ev.measurable (meas B (fun j => (measurable_trajectory_eval j).comp measurable_snd))]
  apply measure_congr
  filter_upwards [ev.quasiMeasurePreserving.ae (bm i).zero_ae] with z hz
  change (z i).2 0 = 0 at hz
  apply propext
  change (∃ j ≤ n, R j < ‖Y j (π z)-σ • G (π z) j‖) ↔ ∃ j ≤ n, R j < ‖Y j (z i)-σ • B (z i) j‖
  apply exists_congr; intro j; apply and_congr_right; intro hj
  have len (hi : i.val < K) := (Nat.add_le_add_left hj (cut i)).trans (stop hi)
  have ends : Y j (π z) = Y j (z i) := pasted_slab_endpoint cfg mono i j len z
  have inc := pasted_slab_increment mt i (r:=(j:ℝ≥0)) (fun hi => by dsimp only [t]; exact_mod_cast len hi) z
  have eq : G (π z) j = B (z i) j := by
    change F z (cut i+j : ℕ)-F z (cut i) = (z i).2 j
    rw [Nat.cast_add]; simpa only [hz,sub_zero] using inc
  rw [ends,eq]

end Capacity.Paper62
