import Capacity.BrownianMotionData
import Capacity.BrownianCouplingTransfer
import Capacity.Section4BrownianProfile928
import Mathlib.Probability.Independence.Basic

/-! Independent block couplings for the time profile in Once, Lemma 4.7.

The finite product below constructs a common probability space from the
separate finite-horizon couplings, which may be chosen with one target
diffusivity using `Section4BrownianAssembly928`.  Both cleaner paths and
Brownian paths in distinct blocks are independent.  Each block's original
failure probability is preserved exactly.

This file does not assert that the Brownian blocks have been pasted into
one Brownian motion, or that their cleaner concatenation has been coupled
to the original cleaner with a time profile.  Those are subsequent steps.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal NNReal

namespace Capacity.Draft928

/-- Independent fresh cleaner blocks, each accompanied by a standard
Brownian path, on a single probability space. -/
structure IndependentBrownianBlockCoupling928 {d : ℕ}
    (law : Parameters.FreshLaw d) (K : ℕ) where
  Ω : Type
  [measurableSpace : MeasurableSpace Ω]
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  W : Ω → Fin K → Path d
  measurable_W : Measurable W
  actual_law : HasLaw W (Measure.pi (fun _ : Fin K => law 0)) μ
  B : Fin K → ℝ≥0 → Ω → Space d
  brownian : ∀ i, StandardBrownianMotion (B i) μ
  independent : iIndepFun (fun i ω => (W ω i, fun t => B i t ω)) μ

attribute [instance] IndependentBrownianBlockCoupling928.measurableSpace

def IndependentBrownianBlockCoupling928.blockBad {d K : ℕ}
    {law : Parameters.FreshLaw d} (p : IndependentBrownianBlockCoupling928 law K)
    (σ : ℝ) (i : Fin K) (H : ℕ) (error : ℕ → ℝ) : Set p.Ω :=
  {ω | ∃ s ≤ H, error s < dist (p.W ω i s) (σ • p.B i s ω)}

def brownianProfileProductMeasure928 {d K : ℕ} {law : Parameters.FreshLaw d}
    (q : Fin K → BrownianCleanerCoupling.{0} law 0) :
    Measure ((i : Fin K) → (q i).Ω) :=
  Measure.pi (fun i => (q i).μ)

instance brownianProfileProductMeasure928_probability {d K : ℕ}
    {law : Parameters.FreshLaw d} (q : Fin K → BrownianCleanerCoupling.{0} law 0) :
    IsProbabilityMeasure (brownianProfileProductMeasure928 q) := by
  let : ∀ i, IsProbabilityMeasure (q i).μ := fun i => (q i).probability
  unfold brownianProfileProductMeasure928
  infer_instance

theorem brownianProfileProduct_eval_law928 {d K : ℕ}
    {law : Parameters.FreshLaw d} (q : Fin K → BrownianCleanerCoupling.{0} law 0)
    (i : Fin K) :
    HasLaw (fun ω : (j : Fin K) → (q j).Ω => ω i) (q i).μ
      (brownianProfileProductMeasure928 q) := by
  let : ∀ j, IsProbabilityMeasure (q j).μ := fun j => (q j).probability
  exact (measurePreserving_eval (fun j => (q j).μ) i).hasLaw

/-- The full cleaner path marginal is the iid product law, regardless of
the different horizons used to construct the individual couplings. -/
theorem brownianProfileProduct_cleaner_law928 {d K : ℕ}
    {law : Parameters.FreshLaw d} (q : Fin K → BrownianCleanerCoupling.{0} law 0)
    (hW : ∀ i, Measurable (q i).W) :
    HasLaw (fun ω : (j : Fin K) → (q j).Ω => fun i => (q i).W (ω i))
      (Measure.pi (fun _ : Fin K => law 0)) (brownianProfileProductMeasure928 q) := by
  let : ∀ j, IsProbabilityMeasure (q j).μ := fun j => (q j).probability
  have hi : iIndepFun (fun i (ω : (j : Fin K) → (q j).Ω) => (q i).W (ω i))
      (brownianProfileProductMeasure928 q) :=
    iIndepFun_pi (fun i => (hW i).aemeasurable)
  exact hi.hasLaw_pi (fun i => (q i).actual_law.fun_comp
    (brownianProfileProduct_eval_law928 q i))

/-- Independence concerns each entire cleaner/Brownian pair, not just
the cleaner endpoints or Brownian values at the block boundaries. -/
theorem brownianProfileProduct_pair_independent928 {d K : ℕ}
    {law : Parameters.FreshLaw d} (q : Fin K → BrownianCleanerCoupling.{0} law 0)
    (hW : ∀ i, Measurable (q i).W) :
    iIndepFun (fun i (ω : (j : Fin K) → (q j).Ω) =>
      ((q i).W (ω i), fun t => (q i).B t (ω i)))
        (brownianProfileProductMeasure928 q) := by
  let : ∀ j, IsProbabilityMeasure (q j).μ := fun j => (q j).probability
  exact iIndepFun_pi (fun i => ((hW i).prodMk
    (measurable_pi_lambda _ (q i).brownian_measurable)).aemeasurable)

theorem brownianProfileProduct_brownian928 {d K : ℕ}
    {law : Parameters.FreshLaw d} (q : Fin K → BrownianCleanerCoupling.{0} law 0)
    (i : Fin K) :
    StandardBrownianMotion (fun t (ω : (j : Fin K) → (q j).Ω) => (q i).B t (ω i))
      (brownianProfileProductMeasure928 q) := by
  have hB : StandardBrownianMotion (q i).B (q i).μ :=
    { measurable := (q i).brownian_measurable
      gaussian := (q i).gaussian
      mean := (q i).mean
      covariance := (q i).covariance
      continuous_paths := (q i).continuous_paths }
  exact hB.pullback (measurable_pi_apply i) (brownianProfileProduct_eval_law928 q i)

/-- The constructed finite product of the separate block couplings. -/
def independentBrownianBlocks928 {d K : ℕ} {law : Parameters.FreshLaw d}
    (q : Fin K → BrownianCleanerCoupling.{0} law 0)
    (hW : ∀ i, Measurable (q i).W) : IndependentBrownianBlockCoupling928 law K where
  Ω := (i : Fin K) → (q i).Ω
  μ := brownianProfileProductMeasure928 q
  probability := inferInstance
  W := fun ω i => (q i).W (ω i)
  measurable_W := measurable_pi_lambda _ (fun i => (hW i).comp (measurable_pi_apply i))
  actual_law := brownianProfileProduct_cleaner_law928 q hW
  B := fun i t ω => (q i).B t (ω i)
  brownian := brownianProfileProduct_brownian928 q
  independent := brownianProfileProduct_pair_independent928 q hW

/-- Each discrepancy event keeps exactly its original probability when
the common diffusivity is used on the product space. -/
theorem independentBrownianBlocks928_blockBad_measure {d K : ℕ}
    {law : Parameters.FreshLaw d} (q : Fin K → BrownianCleanerCoupling.{0} law 0)
    (hW : ∀ i, Measurable (q i).W) {σ : ℝ} (hσ : ∀ i, (q i).σ = σ)
    (i : Fin K) (H : ℕ) (error : ℕ → ℝ) :
    (independentBrownianBlocks928 q hW).μ
      ((independentBrownianBlocks928 q hW).blockBad σ i H error) =
        (q i).μ ((q i).bad H error) := by
  have hpre : (independentBrownianBlocks928 q hW).blockBad σ i H error =
      (fun ω : (j : Fin K) → (q j).Ω => ω i) ⁻¹' (q i).bad H error := by
    ext ω
    change (∃ s ≤ H, error s < dist ((q i).W (ω i) s) (σ • (q i).B s (ω i))) ↔
      ∃ s ≤ H, error s < dist ((q i).W (ω i) s) (0 + (q i).σ • (q i).B s (ω i))
    simp only [hσ i, zero_add]
  rw [hpre]
  exact (brownianProfileProduct_eval_law928 q i).measure_eq
    ((q i).measurableSet_bad (hW i) H error)

/-- A single finite union of the transported block failures. -/
theorem independentBrownianBlocks928_failure_union_le {d K : ℕ}
    {law : Parameters.FreshLaw d} (q : Fin K → BrownianCleanerCoupling.{0} law 0)
    (hW : ∀ i, Measurable (q i).W) {σ : ℝ} (hσ : ∀ i, (q i).σ = σ)
    (H : Fin K → ℕ) (error : Fin K → ℕ → ℝ) (δ : Fin K → ℝ≥0∞)
    (hfail : ∀ i, (q i).μ ((q i).bad (H i) (error i)) ≤ δ i) :
    (independentBrownianBlocks928 q hW).μ
      (⋃ i, (independentBrownianBlocks928 q hW).blockBad σ i (H i) (error i)) ≤
        ∑ i, δ i := by
  apply (measure_iUnion_fintype_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [independentBrownianBlocks928_blockBad_measure q hW hσ]
  exact hfail i

/-- Separate finite-horizon witnesses suffice to construct independent
block pairs with a prescribed common diffusivity.  There is no assumed
coupling carrying the whole time profile. -/
theorem exists_independentBrownianBlocks928 {d K : ℕ}
    {law : Parameters.FreshLaw d} (σ : ℝ)
    (H : Fin K → ℕ) (error : Fin K → ℕ → ℝ) (δ : Fin K → ℝ≥0∞)
    (hblocks : ∀ i : Fin K, ∃ q : BrownianCleanerCoupling.{0} law 0,
      q.σ = σ ∧ Measurable q.W ∧ q.μ (q.bad (H i) (error i)) ≤ δ i) :
    ∃ p : IndependentBrownianBlockCoupling928 law K,
      (∀ i, p.μ (p.blockBad σ i (H i) (error i)) ≤ δ i) ∧
      p.μ (⋃ i, p.blockBad σ i (H i) (error i)) ≤ ∑ i, δ i := by
  choose q hσ hW hfail using hblocks
  refine ⟨independentBrownianBlocks928 q hW, ?_,
    independentBrownianBlocks928_failure_union_le q hW hσ H error δ hfail⟩
  intro i
  rw [independentBrownianBlocks928_blockBad_measure q hW hσ]
  exact hfail i

end Capacity.Draft928
