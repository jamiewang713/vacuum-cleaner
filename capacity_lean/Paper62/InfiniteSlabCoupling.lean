import Paper62.InfiniteSlabBrownian

/-! One joint law for all slabs, with the exact marginal error probabilities
on every partial slab. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

private theorem exists_later_cut (cut : ℕ → ℕ) (strict : StrictMono cut) (j : ℕ) :
    ∃ i, j < cut (i+1) := ⟨j,(Nat.lt_succ_self j).trans_le (strict.id_le _)⟩

def infiniteSlabOwner (cut : ℕ → ℕ) (strict : StrictMono cut) (j : ℕ) : ℕ :=
  Nat.find (exists_later_cut cut strict j)

theorem infiniteSlabOwner_at (cut : ℕ → ℕ) (strict : StrictMono cut) (i : ℕ)
    {j : ℕ} (left : cut i ≤ j) (right : j < cut (i+1)) : infiniteSlabOwner cut strict j = i := by
  have h := exists_later_cut cut strict j
  change Nat.find h = i
  apply le_antisymm (Nat.find_min' h right)
  by_contra! earlier
  exact ((strict.monotone (Nat.succ_le_of_lt earlier)).trans left).not_gt (Nat.find_spec h)

/-- One law realizes every specified slab coupling on its assigned interval.
The bound can be read at any shorter horizon and at any deterministic barrier. -/
theorem infinite_slab_comparison_pasting {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hc : Measurable cfg)
    (cut : ℕ → ℕ) (strict : StrictMono cut) (start : cut 0 = 0)
    (M : ℕ → Measure ((ℕ → Ω) × BrownianTrajectory d)) [∀ i, IsProbabilityMeasure (M i)]
    (stream : ∀ i, HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) (M i))
    (bm : ∀ i, StandardBrownianMotion (fun t z => z.2 t) (M i)) :
    ∃ Q : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure Q ∧
      HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q ∧ StandardBrownianMotion (fun t z => z.2 t) Q ∧
      ∀ (i n : ℕ), cut i+n ≤ cut (i+1) →
      ∀ (σ : ℝ) (R : ℕ → ℝ),
        Q {z | ∃ j ≤ n, R j < ‖intervalEndpoint cfg (cut i) j z.1-
          σ • (z.2 (cut i+j : ℕ)-z.2 (cut i))‖} =
        M i {z | ∃ j ≤ n, R j < ‖intervalEndpoint cfg (cut i) j z.1-σ • z.2 j‖} := by
  let Z := (ℕ → Ω) × BrownianTrajectory d
  let A := Measure.infinitePi M
  let X := selectedSlabStream (d:=d) (Ω:=Ω) (infiniteSlabOwner cut strict)
  let F (z : ℕ → Z) := infiniteSlabPath cut strict (fun i => (z i).2)
  have hX : MeasurePreserving X A _ := infinite_slab_stream_law μ M stream _
  have hF : StandardBrownianMotion (fun s z => F z s) A := infinite_slab_brownian_law M bm cut strict start
  let π (z : ℕ → Z) := (X z,F z)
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
  have ev := measurePreserving_eval_infinitePi M i
  change A.map π (bad G) = M i (bad B)
  rw [Measure.map_apply mπ (meas G (fun j => ((measurable_trajectory_eval (cut i+j : ℕ)).sub
    (measurable_trajectory_eval (cut i))).comp measurable_snd)),
    ← ev.map_eq,Measure.map_apply ev.measurable (meas B (fun j => (measurable_trajectory_eval j).comp measurable_snd))]
  apply measure_congr
  have starts : ∀ᵐ z ∂A, ∀ k : ℕ, (z k).2 0=0 := ae_all_iff.mpr fun k =>
    (measurePreserving_eval_infinitePi M k).quasiMeasurePreserving.ae (bm k).zero_ae
  filter_upwards [starts] with z hz
  apply propext
  change (∃ j ≤ n, R j < ‖Y j (π z)-σ • G (π z) j‖) ↔ ∃ j ≤ n, R j < ‖Y j (z i)-σ • B (z i) j‖
  apply exists_congr; intro j; apply and_congr_right; intro hj
  have len := (Nat.add_le_add_left hj (cut i)).trans stop
  have ends : Y j (π z) = Y j (z i) := by
    apply intervalEndpoint_congr
    intro l hl
    change (z (infiniteSlabOwner cut strict (cut i+l))).1 _ = _
    rw [infiniteSlabOwner_at cut strict i (Nat.le_add_right ..) ((Nat.add_lt_add_left hl _).trans_le len)]
  have eq : G (π z) j = B (z i) j := infinite_slab_increment strict z hz i j len
  rw [ends,eq]

end Capacity.Paper62
