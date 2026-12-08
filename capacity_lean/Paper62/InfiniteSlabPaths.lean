import Paper62.SlabComparisonLaw

/-! The independent slab product in Section 8 and the locally finite
concatenation of its continuous Brownian coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace Capacity.Paper62

theorem infinite_slab_stream_law {Ω I : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : I → Measure ((ℕ → Ω) × BrownianTrajectory d))
    [∀ i, IsProbabilityMeasure (M i)]
    (stream : ∀ i, HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) (M i)) (pick : ℕ → I) :
    MeasurePreserving (selectedSlabStream (d := d) (Ω := Ω) pick)
      (Measure.infinitePi M) (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  have first : MeasurePreserving (fun (z : I → (ℕ → Ω) × BrownianTrajectory d) i => (z i).1)
      (Measure.infinitePi M) (Measure.infinitePi fun _ : I => ν) := by
    refine ⟨measurable_pi_lambda _ (fun i => measurable_fst.comp (measurable_pi_apply i)),?_⟩
    rw [Measure.infinitePi_map_pi M (fun _ => measurable_fst)]
    exact congrArg Measure.infinitePi (funext fun i => (stream i).map_eq)
  let e := (MeasurableEquiv.curry I ℕ Ω).symm
  have flatten : MeasurePreserving e (Measure.infinitePi fun _ : I => ν)
      (Measure.infinitePi fun _ : I × ℕ => μ) :=
    ⟨e.measurable,Measure.infinitePi_map_curry_symm (fun (_ : I) (_ : ℕ) => μ)⟩
  let idx (j : ℕ) := (pick j,j)
  have select : MeasurePreserving (fun (v : I × ℕ → Ω) j => v (idx j))
      (Measure.infinitePi fun _ : I × ℕ => μ) ν :=
    ⟨measurable_pi_lambda _ (fun j => measurable_pi_apply (idx j)),
      Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => congrArg Prod.snd h : Function.Injective idx)⟩
  exact select.comp (flatten.comp first)

private def slabSegment {d : ℕ} (cut : ℕ → ℕ) (b : ℕ → BrownianTrajectory d) (i : ℕ) (t : ℝ≥0) : Space d :=
  b i (min (t - (cut i : ℝ≥0)) ((cut (i+1):ℝ≥0)-cut i))-b i 0

private theorem slabSegment_zero {d : ℕ} (cut : ℕ → ℕ) (b : ℕ → BrownianTrajectory d)
    {i : ℕ} {t : ℝ≥0} (before : t ≤ cut i) : slabSegment cut b i t = 0 := by
  simp [slabSegment,tsub_eq_zero_of_le before]

private theorem slabSum_stable {d : ℕ} {cut : ℕ → ℕ} (mono : Monotone cut)
    (b : ℕ → BrownianTrajectory d) {j k : ℕ} {t : ℝ≥0}
    (left : t ≤ cut j) (right : t ≤ cut k) :
    (∑ i ∈ Finset.range j, slabSegment cut b i t) = ∑ i ∈ Finset.range k, slabSegment cut b i t := by
  have stable (j k : ℕ) (le : j ≤ k) (bound : t ≤ cut j) :
      (∑ i ∈ Finset.range j, slabSegment cut b i t) = ∑ i ∈ Finset.range k, slabSegment cut b i t := by
    apply Finset.sum_subset (Finset.range_mono le)
    intro i _ outside
    exact slabSegment_zero cut b (bound.trans (Nat.cast_le.mpr (mono (by simpa using outside))))
  rcases le_total j k with h | h
  · exact stable j k h left
  · exact (stable k j h right).symm

private theorem before_ceil_cut {cut : ℕ → ℕ} (strict : StrictMono cut) (t : ℝ≥0) :
    t ≤ cut ⌈t⌉₊ := (Nat.le_ceil t).trans (Nat.cast_le.mpr (strict.id_le _))

/-- Each compact time interval uses a finite sum. Subtracting each starting
value defines a continuous path for every sample of the slab product. -/
def infiniteSlabPath {d : ℕ} (cut : ℕ → ℕ) (strict : StrictMono cut)
    (b : ℕ → BrownianTrajectory d) : BrownianTrajectory d where
  toFun t := ∑ i ∈ Finset.range ⌈t⌉₊, slabSegment cut b i t
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let k := ⌈t⌉₊+1
    have bound : t < cut k := (before_ceil_cut strict t).trans_lt (Nat.cast_lt.mpr (strict (Nat.lt_succ_self _)))
    have cont : Continuous (fun s => ∑ i ∈ Finset.range k, slabSegment cut b i s) := by
      apply continuous_finsetSum _; intro i _
      exact ((b i).continuous.comp (by fun_prop)).sub continuous_const
    apply cont.continuousAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds bound] with s hs
    exact slabSum_stable strict.monotone b (before_ceil_cut strict s) hs.le

theorem measurable_infinite_slab_path_eval {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (cut : ℕ → ℕ) (strict : StrictMono cut) (t : ℝ≥0) :
    Measurable (fun z : ℕ → (ℕ → Ω) × BrownianTrajectory d =>
      infiniteSlabPath cut strict (fun i => (z i).2) t) := by
  change Measurable (fun z : ℕ → (ℕ → Ω) × BrownianTrajectory d => ∑ i ∈ Finset.range ⌈t⌉₊, slabSegment cut (fun j => (z j).2) i t)
  apply Finset.measurable_fun_sum
  intro i _
  exact (((measurable_trajectory_eval _).comp measurable_snd).comp (measurable_pi_apply i)).sub
    (((measurable_trajectory_eval 0).comp measurable_snd).comp (measurable_pi_apply i))

theorem infinite_slab_path_on_prefix {d : ℕ} {cut : ℕ → ℕ} (strict : StrictMono cut)
    (b : ℕ → BrownianTrajectory d) (zero : ∀ i, b i 0 = 0)
    {K : ℕ} {t : ℝ≥0} (before : t ≤ cut K) :
    infiniteSlabPath cut strict b t =
      ∑ i : Fin (K+1), b i (Draft928.brownianPastingClock928 K (fun j => (cut j:ℝ≥0)) i t) := by
  change (∑ i ∈ Finset.range ⌈t⌉₊, slabSegment cut b i t) = _
  rw [slabSum_stable strict.monotone b (before_ceil_cut strict t) before,Fin.sum_univ_castSucc]
  simp only [Draft928.brownianPastingClock928,Fin.val_castSucc,Fin.val_last,lt_self_iff_false,
    if_false,tsub_eq_zero_of_le before,zero,add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [slabSegment,i.isLt,zero]

end Capacity.Paper62
