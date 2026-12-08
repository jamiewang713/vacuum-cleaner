import Paper62.ProtectedProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.Monotone
import Mathlib.Order.Interval.Set.Union

/-! Passing from the finite partition to the one-query integral inequality
in Proposition 3.1. The winning-radius measures are atomless. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Capacity.Paper62

private def mesh (L : ℝ) (n k : ℕ) := (k : ℝ)*(L/((n:ℝ)+1))

private theorem mesh_end (L : ℝ) (n : ℕ) : mesh L n (n+1) = L := by
  simp [mesh]
  field_simp

private theorem mesh_mono {L : ℝ} (hL : 0 ≤ L) (n : ℕ) : Monotone (mesh L n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

private theorem right_sum_limit (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) (hmono : AntitoneOn f (Icc 0 L))
    (hf : ∀ x ∈ Icc 0 L, 0 ≤ f x) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n+1),
      μ.real (Ioc (mesh L n k) (mesh L n (k+1)))*f (mesh L n (k+1))) atTop
      (𝓝 (∫ x in Ioc 0 L, f x ∂μ)) := by
  classical
  let cell (n k : ℕ) := Ioc (mesh L n k) (mesh L n (k+1))
  let step (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range (n+1),
    (cell n k).indicator (fun _ => f (mesh L n (k+1))) x
  have hzero (n) : mesh L n 0 = 0 := by simp [mesh]
  have hm := mesh_mono hL.le
  have hsub {n k : ℕ} (hk : k ∈ Finset.range (n+1)) : cell n k ⊆ Ioc 0 L := by
    exact Ioc_subset_Ioc ((hzero n).symm.le.trans (hm n (Nat.zero_le k)))
      ((hm n (Finset.mem_range.mp hk)).trans (mesh_end L n).le)
  have hright {n k : ℕ} (hk : k ∈ Finset.range (n+1)) : mesh L n (k+1) ∈ Icc 0 L := by
    exact ⟨(hzero n).symm.le.trans (hm n (Nat.zero_le _)),
      (hm n (Finset.mem_range.mp hk)).trans (mesh_end L n).le⟩
  have hcell {x : ℝ} (hx : x ∈ Ioc 0 L) (n : ℕ) : ∃ k ∈ Finset.range (n+1), x ∈ cell n k := by
    have hu := Ioc_subset_biUnion_Ioc (n+1) (mesh L n)
    rw [hzero,mesh_end] at hu
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hu hx)
    exact ⟨k,hk,hxk⟩
  have heq {n k : ℕ} {x : ℝ} (hk : k ∈ Finset.range (n+1)) (hx : x ∈ cell n k) :
      step n x = f (mesh L n (k+1)) := by
    apply (Finset.sum_eq_single_of_mem k hk ?_).trans (indicator_of_mem hx _)
    intro j _ hj
    apply indicator_of_notMem
    intro h
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · exact (not_lt_of_ge (h.2.trans (hm n hlt)) hx.1)
    · exact (not_lt_of_ge (hx.2.trans (hm n hlt)) h.1)
  have hoff {x : ℝ} (hx : x ∉ Ioc 0 L) (n : ℕ) : step n x = 0 :=
    Finset.sum_eq_zero fun _ hk => indicator_of_notMem (fun h => hx (hsub hk h)) _
  have hint (n k : ℕ) : Integrable ((cell n k).indicator (fun _ => f (mesh L n (k+1)))) μ :=
    (integrable_const _).indicator measurableSet_Ioc
  have hsum (n) : (∫ x, step n x ∂μ) = ∑ k ∈ Finset.range (n+1),
      μ.real (cell n k)*f (mesh L n (k+1)) := by
    rw [show (fun x => step n x) = _ from rfl,integral_finsetSum _ (fun k _ => hint n k)]
    simp only [cell,integral_indicator_const _ measurableSet_Ioc,smul_eq_mul]
  have hbad := hmono.countable_not_continuousWithinAt.measure_zero μ
  have hcont : ∀ᵐ x ∂μ, x ∈ Icc 0 L → ContinuousWithinAt f (Icc 0 L) x := by
    simpa only [ae_iff,Classical.not_imp] using hbad
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => step n x) atTop (𝓝 ((Ioc 0 L).indicator f x)) := by
    filter_upwards [hcont] with x hx
    by_cases h : x ∈ Ioc 0 L
    · choose k hk hc using hcell h
      rw [indicator_of_mem h]
      simp_rw [fun n => heq (hk n) (hc n)]
      apply (hx ⟨h.1.le,h.2⟩).tendsto.comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,Eventually.of_forall fun n => hright (hk n)⟩
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hscale := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
      apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa only [mul_zero,mul_one_div] using hscale)
      intro n
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hc n).2)]
      have hl := (hc n).1
      change mesh L n (k n) < x at hl
      simp only [mesh,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hl ⊢
      linarith
    · simp only [indicator_of_notMem h,hoff h,tendsto_const_nhds]
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖step n x‖ ≤ f 0 := Eventually.of_forall fun x => by
    have hz : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,hL.le⟩
    by_cases h : x ∈ Ioc 0 L
    · obtain ⟨k,hk,hc⟩ := hcell h n
      rw [heq hk hc,Real.norm_eq_abs,abs_of_nonneg (hf _ (hright hk))]
      exact hmono hz (hright hk) (hright hk).1
    · simpa only [hoff h,norm_zero] using hf 0 hz
  have hh := tendsto_integral_of_dominated_convergence (F := step) (fun _ : ℝ => f 0)
    (fun n => (integrable_finsetSum _ fun k _ => hint n k).aestronglyMeasurable)
    (integrable_const _) hbound hlim
  simpa only [hsum,integral_indicator measurableSet_Ioc] using hh

/-- The one-query integral inequality on page 9. Given the local Bellman
inequalities on radius intervals, the terminal no-hit term and all
interior-winner terms fit within the initial product of values. -/
theorem protected_query_product_integral {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ℝ → ℝ) (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] [∀ i, NullSingletonClass (ν i)]
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ i ∈ S, ∀ x ∈ Icc 0 L, 0 ≤ F i x)
    (h : ∀ i ∈ S, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ L →
      F i b + (ν i).real (Ioc a b) ≤ F i a) :
    (∏ i ∈ S, F i L) + ∑ i ∈ S, ∫ x in Ioc 0 L, ∏ j ∈ S.erase i, F j x ∂ν i ≤ ∏ i ∈ S, F i 0 := by
  rcases eq_or_lt_of_le hL with he | hL
  · subst L
    simp
  have hanti (i : ι) (hi : i ∈ S) : AntitoneOn (F i) (Icc 0 L) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hab
    · rfl
    · exact (le_add_of_nonneg_right measureReal_nonneg).trans (h i hi a b ha.1 hab hb.2)
  let G (i : ι) (x : ℝ) := ∏ j ∈ S.erase i, F j x
  have hpos (i : ι) (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ G i x :=
    Finset.prod_nonneg fun j hj => hF j (Finset.mem_of_mem_erase hj) x hx
  have hG (i : ι) : AntitoneOn (G i) (Icc 0 L) := fun a ha b hb hab =>
    Finset.prod_le_prod (fun j hj => hF j (Finset.mem_of_mem_erase hj) _ hb)
      (fun j hj => hanti j (Finset.mem_of_mem_erase hj) ha hb hab)
  have hlim := tendsto_finsetSum S fun i _ => right_sum_limit (ν i) hL (G i) (hG i) (hpos i)
  apply le_of_tendsto (hlim.const_add (∏ i ∈ S, F i L))
  refine Eventually.of_forall fun n => ?_
  have hm := mesh_mono hL.le n
  have hzero : mesh L n 0 = 0 := by simp [mesh]
  have hmem (k : ℕ) (hk : k ≤ n+1) : mesh L n k ∈ Icc 0 L := by
    exact ⟨hzero.symm.le.trans (hm (Nat.zero_le _)),(hm hk).trans (mesh_end L n).le⟩
  have hs : StrictMono (mesh L n) := fun _ _ hab => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)
  have hp := protected_product_partition S (fun k i => F i (mesh L n k))
    (fun k i => (ν i).real (Ioc (mesh L n k) (mesh L n (k+1)))) (n+1)
    (fun k hk i hi => hF i hi _ (hmem k hk)) (fun _ _ _ _ => measureReal_nonneg)
    (fun k hk i hi => h i hi _ _ (hmem k hk.le).1 (hs (Nat.lt_succ_self _)) (hmem _ hk).2)
  rw [Finset.sum_comm,mesh_end,hzero] at hp
  exact hp

/-- The finite-witness reduction at the end of Proposition 3.1.
For finitely many regions, all their witnesses occur by one common
finite horizon. Any uniform finite-horizon product bound passes to the
event of eventually witnessing each local event. -/
theorem protected_product_finite_witnesses {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (A : ι → ℕ → Set Ω) (hA : ∀ i, Monotone (A i))
    (p : ι → ENNReal) (h : ∀ n, μ (⋂ i, A i n) ≤ ∏ i, p i) :
    μ (⋂ i, ⋃ n, A i n) ≤ ∏ i, p i := by
  rw [← iUnion_iInter_of_monotone hA]
  have hm : Monotone (fun n => ⋂ i, A i n) := fun m n hmn =>
    iInter_mono fun i => hA i hmn
  exact le_of_tendsto (tendsto_measure_iUnion_atTop hm) (Eventually.of_forall h)

end Capacity.Paper62
