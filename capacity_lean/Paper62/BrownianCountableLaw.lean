import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! A common probability space for the Brownian Gaussian marginals at
countably many prescribed times. This supplies the discrete input for the
construction of a continuous Brownian source. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal NNReal

namespace Capacity.Paper62

private abbrev Prefix (n : ℕ) := Finset.Iic n → ℝ

private def truncatePrefix (n : ℕ) : Prefix (n+1) → Prefix n :=
  frestrictLe₂ (π := fun _ : ℕ => ℝ) (Nat.le_succ n)

private def lastEntry (n : ℕ) (x : Prefix (n+1)) := x ⟨n+1,mem_Iic.mpr le_rfl⟩

private def appendEntry (n : ℕ) (z : Prefix n × ℝ) (i : Finset.Iic (n+1)) : ℝ :=
  if h : i.val ≤ n then z.1 ⟨i,mem_Iic.mpr h⟩ else z.2

private theorem append_truncated (n : ℕ) (x : Prefix (n+1)) :
    appendEntry n (truncatePrefix n x,lastEntry n x) = x := by
  funext i
  unfold appendEntry
  split_ifs with h
  · rfl
  · have hi : i.val = n+1 := by have := mem_Iic.mp i.property; omega
    exact congrArg x (Subtype.ext hi.symm)

private theorem countable_prefix_law (ν : (n : ℕ) → Measure (Prefix n)) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, (ν (n+1)).map (truncatePrefix n) = ν n) :
    ∃ Q : Measure (ℕ → ℝ), IsProbabilityMeasure Q ∧ ∀ n, Q.map (frestrictLe n) = ν n := by
  let κ (n : ℕ) := condDistrib (lastEntry n) (truncatePrefix n) (ν (n+1))
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)
  let μ₀ := (ν 0).map e
  let : IsProbabilityMeasure μ₀ := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  let Q := Kernel.trajMeasure (X := fun _ : ℕ => ℝ) μ₀ κ
  refine ⟨Q,inferInstance,?_⟩
  intro n
  induction n with
  | zero =>
    change (Kernel.trajMeasure (X := fun _ : ℕ => ℝ) μ₀ κ).map (frestrictLe 0) = ν 0
    rw [Kernel.trajMeasure,Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe,Kernel.partialTraj_self]
    rw [Measure.id_comp]
    change ((ν 0).map e).map e.symm = ν 0
    exact e.map_symm_map
  | succ n ih =>
    have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => ℝ) (μ₀ := μ₀) (κ := κ) (a := n)
    change Q.map (frestrictLe n) ⊗ₘ κ n = Q.map (fun x => (frestrictLe n x,x (n+1))) at h
    rw [ih,← hν n] at h
    have hl : Measurable (lastEntry n) := measurable_pi_apply _
    rw [show κ n = condDistrib (lastEntry n) (truncatePrefix n) (ν (n+1)) from rfl,
      compProd_map_condDistrib hl.aemeasurable] at h
    have mA : Measurable (appendEntry n) := measurable_pi_lambda _ (fun i => by
      unfold appendEntry
      split_ifs <;> first | exact (measurable_pi_apply _).comp measurable_fst | exact measurable_snd)
    have mt : Measurable (truncatePrefix n) := measurable_frestrictLe₂ _
    have he := congrArg (Measure.map (appendEntry n)) h
    rw [Measure.map_map mA (mt.prodMk hl),Measure.map_map mA ((measurable_frestrictLe n).prodMk (measurable_pi_apply _))] at he
    have hleft : appendEntry n ∘ (fun x => (truncatePrefix n x,lastEntry n x)) = id := funext (append_truncated n)
    have hright : appendEntry n ∘ (fun x : ℕ → ℝ => (frestrictLe n x,x (n+1))) = frestrictLe (n+1) :=
      funext (fun x => append_truncated n (frestrictLe (n+1) x))
    rwa [hleft,Measure.map_id,hright,eq_comm] at he

/-- The time array may be unordered or repeat times. For every finite
prefix its law is the coordinate projection of Mathlib's centered Gaussian
with covariance min(s,t). No Brownian witness is required. -/
theorem brownian_countable_observations (t : ℕ → ℝ≥0) :
    let T (n : ℕ) := (Finset.Iic n).image t
    let read (n : ℕ) (v : T n → ℝ) (i : Finset.Iic n) := v ⟨t i,Finset.mem_image_of_mem _ i.2⟩
    ∃ Q : Measure (ℕ → ℝ), IsProbabilityMeasure Q ∧ ∀ n, Q.map (frestrictLe n) =
      (BrownianReal.projectiveFamily (T n)).map (read n) := by
  intro T read
  let ν (n : ℕ) := (BrownianReal.projectiveFamily (T n)).map (read n)
  have mR (n) : Measurable (read n) := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  let _ (n : ℕ) : IsProbabilityMeasure (ν n) := Measure.isProbabilityMeasure_map (mR n).aemeasurable
  apply countable_prefix_law ν
  intro n
  have hsub : T n ⊆ T (n+1) := Finset.image_subset_image (Finset.Iic_subset_Iic.mpr (Nat.le_succ _))
  have hrest := (BrownianReal.measurePreserving_restrict_projectiveFamily hsub).map_eq
  change ((BrownianReal.projectiveFamily (T (n+1))).map (read (n+1))).map (truncatePrefix n) =
    (BrownianReal.projectiveFamily (T n)).map (read n)
  rw [Measure.map_map (show Measurable (truncatePrefix n) from measurable_frestrictLe₂ _) (mR _),
    ← hrest,Measure.map_map (mR _) (Finset.measurable_restrict₂ _)]
  rfl

/-- A jointly Gaussian realization for every countable time array, with
the exact Brownian one-point and increment distributions on that space. -/
theorem countable_brownian_gaussian_process (t : ℕ → ℝ≥0) :
    ∃ Q : Measure (ℕ → ℝ), IsProbabilityMeasure Q ∧ IsGaussianProcess (fun i x => x i) Q ∧
      (∀ i : ℕ, HasLaw (fun x => x i) (gaussianReal 0 (t i)) Q) ∧
      ∀ i j : ℕ, HasLaw (fun x => x i-x j) (gaussianReal 0 (nndist (t i) (t j))) Q := by
  obtain ⟨Q,hQ,hprefix⟩ := brownian_countable_observations t
  let T (n : ℕ) := (Finset.Iic n).image t
  let time (n : ℕ) (i : Finset.Iic n) : T n := ⟨t i,Finset.mem_image_of_mem _ i.2⟩
  let read (n : ℕ) (v : T n → ℝ) (i : Finset.Iic n) := v (time n i)
  have mR (n) : Measurable (read n) := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have law {S : Type} [MeasurableSpace S] (n : ℕ) (f : Prefix n → S) (mf : Measurable f) :
      Q.map (f ∘ frestrictLe n) = (BrownianReal.projectiveFamily (T n)).map (f ∘ read n) := by
    rw [← Measure.map_map mf (measurable_frestrictLe n),hprefix n]
    exact Measure.map_map mf (mR n)
  refine ⟨Q,hQ,⟨fun I => ?_⟩,fun i => ?_,fun i j => ?_⟩
  · let n := I.sup id
    let k (i : I) : Finset.Iic n := ⟨i,mem_Iic.mpr (le_sup (f := id) i.2)⟩
    let f (v : Prefix n) (i : I) := v (k i)
    let L : (T n → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi
      (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T n => ℝ) (time n (k i)))
    have he : Q.map (fun x : ℕ → ℝ => I.restrict x) = (BrownianReal.projectiveFamily (T n)).map L :=
      law n f (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    exact ⟨he ▸ isGaussian_map L⟩
  · let k : Finset.Iic i := ⟨i,mem_Iic.mpr le_rfl⟩
    exact ⟨(measurable_pi_apply i).aemeasurable,(law i (fun v => v k) (measurable_pi_apply k)).trans
      (BrownianReal.measurePreserving_eval_projectiveFamily (time i k)).map_eq⟩
  · let n := max i j
    let k : Finset.Iic n := ⟨i,mem_Iic.mpr (le_max_left ..)⟩
    let l : Finset.Iic n := ⟨j,mem_Iic.mpr (le_max_right ..)⟩
    exact ⟨((measurable_pi_apply i).sub (measurable_pi_apply j)).aemeasurable,
      (law n (fun v => v k-v l) ((measurable_pi_apply k).sub (measurable_pi_apply l))).trans
        (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily (T n) (time n k) (time n l)).map_eq⟩

end Capacity.Paper62
