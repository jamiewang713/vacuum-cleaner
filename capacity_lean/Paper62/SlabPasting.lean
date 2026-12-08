import Paper62.BlockEmbedding
import Capacity.Section4BrownianPasting928
import Mathlib.Probability.Independence.InfinitePi

/-! Pasting the proposal and Brownian coordinates of independent slab
couplings on the same sample. The last Brownian path runs indefinitely. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Capacity.Paper62

def selectedSlabStream {Ω I : Type*} {d : ℕ} (pick : ℕ → I)
    (z : I → (ℕ → Ω) × BrownianTrajectory d) (j : ℕ) : Ω := (z (pick j)).1 j

/-- Each time may use the proposal from a different independently sampled
slab. The resulting infinite stream has exactly its original product law. -/
theorem selected_slab_stream_law {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : I → Measure ((ℕ → Ω) × BrownianTrajectory d))
    (hM : ∀ i, HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) (M i)) (pick : ℕ → I) :
    MeasurePreserving (selectedSlabStream (d := d) (Ω := Ω) pick)
      (Measure.pi M) (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  have h₁ := measurePreserving_pi M (fun _ => ν)
    (f := fun _ => Prod.fst) (fun i => ⟨measurable_fst,(hM i).map_eq⟩)
  let e := (MeasurableEquiv.curry I ℕ Ω).symm
  have h₂ : MeasurePreserving e (Measure.pi fun _ : I => ν) (Measure.infinitePi fun _ : I × ℕ => μ) := by
    refine ⟨e.measurable,?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm (fun (_ : I) (_ : ℕ) => μ)
  let idx (j : ℕ) : I × ℕ := (pick j,j)
  have hinj : Function.Injective idx := fun x y h => congrArg Prod.snd h
  have h₃ : MeasurePreserving (fun (v : I × ℕ → Ω) j => v (idx j))
      (Measure.infinitePi fun _ : I × ℕ => μ) ν :=
    ⟨measurable_pi_lambda _ (fun j => measurable_pi_apply (idx j)),Measure.map_infinitePi_infinitePi_of_inj hinj⟩
  exact h₃.comp (h₂.comp h₁)

def pastedSlabBrownian {Ω : Type*} {K d : ℕ} (cut : ℕ → ℝ≥0)
    (z : Fin (K+1) → (ℕ → Ω) × BrownianTrajectory d) : BrownianTrajectory d :=
  ⟨fun t => ∑ i, (z i).2 (Draft928.brownianPastingClock928 K cut i t),
    continuous_finsetSum _ (fun i _ => (z i).2.continuous.comp (Draft928.brownianPastingClock928_continuous K cut i))⟩

theorem pasted_slab_brownian_law {Ω : Type*} [MeasurableSpace Ω] {K d : ℕ}
    (M : Fin (K+1) → Measure ((ℕ → Ω) × BrownianTrajectory d)) [∀ i, IsProbabilityMeasure (M i)]
    (hB : ∀ i, StandardBrownianMotion (fun t z => z.2 t) (M i))
    (cut : ℕ → ℝ≥0) (hc : Monotone cut) (h₀ : cut 0 = 0) :
    StandardBrownianMotion (fun t z => pastedSlabBrownian cut z t) (Measure.pi M) := by
  let B (i : Fin (K+1)) (t : ℝ≥0) (z : Fin (K+1) → (ℕ → Ω) × BrownianTrajectory d) := (z i).2 t
  have hb (i) : StandardBrownianMotion (B i) (Measure.pi M) :=
    (hB i).pullback (measurable_pi_apply i) (measurePreserving_eval M i).hasLaw
  have hind : iIndepFun (fun i z => fun t => B i t z) (Measure.pi M) :=
    iIndepFun_pi (X := fun _ (z : (ℕ → Ω) × BrownianTrajectory d) t => z.2 t)
      (fun _ => (measurable_pi_lambda _ (fun t => (measurable_trajectory_eval t).comp measurable_snd)).aemeasurable)
  exact Draft928.standardBrownianMotion_finite_pasting928 hb hind cut hc h₀

/-- The slab that supplies the innovation at a global integer time. -/
def slabOwner (K : ℕ) (cut : ℕ → ℕ) (j : ℕ) : Fin (K+1) := by
  classical
  exact if h : ∃ i : Fin K, j ∈ Ico (cut i) (cut (i.val+1)) then h.choose.castSucc else Fin.last K

theorem slabOwner_at {K : ℕ} {cut : ℕ → ℕ} (hc : Monotone cut) (i : Fin (K+1))
    {j : ℕ} (hlo : cut i ≤ j) (hhi : i.val < K → j < cut (i.val+1)) : slabOwner K cut j = i := by
  classical
  unfold slabOwner
  split_ifs with h
  · let a := h.choose
    have ha : cut a ≤ j ∧ j < cut (a.val+1) := h.choose_spec
    apply Fin.ext
    change a.val = i.val
    rcases lt_trichotomy a.val i.val with lt | eq | gt
    · exact False.elim ((not_lt_of_ge (hlo.trans' (hc (Nat.succ_le_of_lt lt)))) ha.2)
    · exact eq
    · have hi := hhi (gt.trans a.isLt)
      exact False.elim ((not_lt_of_ge ((hc (Nat.succ_le_of_lt gt)).trans ha.1)) hi)
  · apply Fin.ext
    by_contra hne
    have hi : i.val < K := by change K ≠ i.val at hne; have := i.isLt; omega
    exact h ⟨⟨i.val,hi⟩,hlo,hhi hi⟩

/-- Fresh paths in a slab depend only on its own selected coordinates,
including when the partial run consumes the last proposal in the slab. -/
theorem pasted_slab_endpoint {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (cfg : Ω → Configuration d)
    {cut : ℕ → ℕ} (hc : Monotone cut) (i : Fin (K+1)) (r : ℕ)
    (hr : i.val < K → cut i+r ≤ cut (i.val+1)) (z : Fin (K+1) → (ℕ → Ω) × BrownianTrajectory d) :
    intervalEndpoint cfg (cut i) r (selectedSlabStream (slabOwner K cut) z) =
      intervalEndpoint cfg (cut i) r (z i).1 := by
  apply intervalEndpoint_congr
  intro j hj
  have he := slabOwner_at hc i (j := cut i+j) (Nat.le_add_right ..)
    (fun hi => (Nat.add_lt_add_left hj _).trans_le (hr hi))
  simp only [selectedSlabStream,he]

private theorem clock_at_slab_offset {K : ℕ} {cut : ℕ → ℝ≥0} (hc : Monotone cut)
    (i j : Fin (K+1)) {r : ℝ≥0} (hr : i.val < K → cut i+r ≤ cut (i.val+1)) :
    Draft928.brownianPastingClock928 K cut j (cut i+r) =
      if j < i then cut (j.val+1)-cut j else if j = i then r else 0 := by
  unfold Draft928.brownianPastingClock928
  rcases lt_trichotomy j i with h | rfl | h
  · have hji : j.val+1 ≤ i.val := h
    have hj : j.val < K := by have := i.isLt; omega
    rw [if_pos hj,if_pos h,min_eq_right]
    exact tsub_le_tsub_right ((hc hji).trans (le_add_of_nonneg_right zero_le)) _
  · simp only [lt_self_iff_false,if_false,if_true,add_tsub_cancel_left]
    split_ifs with hi
    · exact min_eq_left ((le_tsub_iff_left (hc (Nat.le_succ _))).mpr (hr hi))
    · have he : j.val = K := by have := j.isLt; omega
      rw [← congrArg cut he,add_tsub_cancel_left]
  · have hij : i.val+1 ≤ j.val := h
    have hi : i.val < K := by have := j.isLt; omega
    have ht := (hr hi).trans (hc hij)
    rw [if_neg h.not_gt,if_neg h.ne']
    split_ifs with hj
    · simp [tsub_eq_zero_of_le ht]
    · have he : j.val = K := by have := j.isLt; omega
      rw [← congrArg cut he]
      exact tsub_eq_zero_of_le ht

/-- On its assigned time interval the pasted path accumulates exactly
the displacement of that slab. This includes boundaries and repeated cuts. -/
theorem pasted_slab_increment {Ω : Type*} {d K : ℕ} {cut : ℕ → ℝ≥0} (hc : Monotone cut)
    (i : Fin (K+1)) {r : ℝ≥0} (hr : i.val < K → cut i+r ≤ cut (i.val+1))
    (z : Fin (K+1) → (ℕ → Ω) × BrownianTrajectory d) :
    pastedSlabBrownian cut z (cut i+r)-pastedSlabBrownian cut z (cut i) =
      (z i).2 r-(z i).2 0 := by
  have hzero : i.val < K → cut i+0 ≤ cut (i.val+1) := fun _ => by simpa using hc (Nat.le_succ i.val)
  have h₀ (j : Fin (K+1)) := clock_at_slab_offset hc i j hzero
  simp only [add_zero] at h₀
  change (∑ j, (z j).2 _) - (∑ j, (z j).2 _) = _
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [clock_at_slab_offset hc i i hr,h₀ i]
  · intro j _ hji
    rw [clock_at_slab_offset hc i j hr,h₀ j,if_neg hji,if_neg hji]
    split_ifs <;> simp
  · simp

end Capacity.Paper62
