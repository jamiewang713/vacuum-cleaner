import Paper62.BufferedLastCutEvents
import Paper62.RetainedCellVolume

/-! Proposition 6.1 for any deterministic set of tested last-exit times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal Classical
namespace Capacity.Paper62

theorem proposition_six_one {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (D U A : Set (Space d)) (mU : MeasurableSet U) (x : Space d) (r ℓ : ℝ) (scale : 1 ≤ ℓ)
    (separation : 1.7*r+2*ℓ ≤ 2*r) (tstar m H : ℕ) (time : (tstar:ℝ) ≤ r^2)
    (T : Finset ℕ) (tested : T ⊆ Finset.Icc 1 tstar)
    (Y : Finset ι) (cell : ι → Set (Space d)) (center foot : ι → Space d) (anchor : ι → GridIndex d)
    (mc : ∀ y ∈ Y, MeasurableSet (cell y)) (disjoint : (Y : Set ι).PairwiseDisjoint cell)
    (e : ℕ → ℝ) (ep : ∀ j, 0 < e j) (mono : Monotone e)
    (c₀ p₀ δ : ℝ≥0)
    (retained : ∀ y ∈ Y, center y ∈ ball x (1.7*r) ∧ cell y ⊆ ball (center y) (ℓ/100) ∧
      foot y ∈ A ∧ dist (center y) (foot y) ≤ 1.1*ℓ ∧ dist (capacityGridPoint (anchor y)) (foot y) ≤ 1/4)
    (nearest : ∀ y ∈ Y, ∀ a ∈ A, dist (center y) (foot y) ≤ dist (center y) a) :
    let E := cthickening 1 A ∩ ball x r
    let s y := dist (center y) (foot y)
    let b y := ⌈(s y)^2⌉₊
    let G t y := bufferedLastCut D U (ball x (3*r)) A (cell y) ℓ e t tstar (b y) m H
    let I y := bufferedSeedEntrance D (center y) (s y) (b y)
    let z y := capacityGridPoint (anchor y)
    (∀ y ∈ Y, b y < m ∧ b y < H/2) →
    (c₀:ℝ≥0∞)*volume E ≤ ∫⁻ v in E, ∑ t ∈ T, ∑ y ∈ Y, poissonGreedyLaw μ cfg v (G t y) →
    (∀ y ∈ Y, (p₀:ℝ≥0∞) ≤ poissonGreedyLaw μ cfg (z y) (I y)) →
    (∀ v ∈ E, ∀ t ∈ T, ∀ y ∈ Y, ∃ P : Measure (Path d × Path d),
      HasLaw Prod.fst (poissonGreedyLaw μ cfg v) P ∧ HasLaw Prod.snd (poissonGreedyLaw μ cfg (z y)) P ∧
      IndepFun (fun w => freezePath t w.1) Prod.snd P ∧ IndepFun Prod.fst (fun w => freezePath (b y) w.2) P ∧
      P {w | w.1 t ∈ cell y ∧ w.2 ∈ I y ∧ ∃ j ≤ H-b y, e j < dist (w.1 (t+j)) (w.2 (b y+j))} ≤ δ) →
    (tstar:ℝ≥0∞)*Y.card*δ ≤ ((c₀:ℝ≥0∞)*p₀)/2 →
    (c₀:ℝ≥0∞)*p₀*volume E ≤ ENNReal.ofReal ((512:ℝ)^d*r^2*ℓ^d)*bufferedEscapeCapacity μ cfg D U x r A m H := by
  intro E s b G I z clocks mass entrance coupling budget
  obtain ⟨eligible,grouped⟩ := retained_cell_volume hd Y cell center foot anchor x A scale separation mc disjoint retained
  have pointwise (v : Space d) (hv : v ∈ E) (t : ℕ) (ht : t ∈ T) (y : ι) (hy : y ∈ Y) :
      (p₀:ℝ≥0∞)*poissonGreedyLaw μ cfg v (G t y) ≤ poissonGreedyLaw μ cfg v {w | w t ∈ cell y}*
        bufferedEscapeProbability μ cfg D U (ball x (3*r)) A m H (z y)+δ := by
    obtain ⟨P,hV,hZ,left,right,failure⟩ := coupling v hv t ht y hy
    have tip : IndepFun (fun w : Path d × Path d => w.1 t) Prod.snd P := by
      simpa [Function.comp_def,freezePath] using left.comp (measurable_pi_apply t) measurable_id
    apply buffered_cut_probability (G:=G t y) (I:=I y) hV hZ tip right mU (mc y hy)
      (measurableSet_bufferedLastCut _ _ _ _ (mc y hy) ..) (measurableSet_bufferedSeedEntrance ..)
      (frozen_seed_entrance D (center y) (s y) (b y)) (entrance y hy) failure
    have pos : ∀ᵐ w ∂P, ∀ k, 0 < dist (w.1 k) (w.1 (k+1)) :=
      ae_of_ae_map hV.aemeasurable (hV.map_eq ▸ ordinary_steps_positive hp hd v)
    filter_upwards [pos] with w positive
    intro route seed good
    refine ⟨route.1,buffered_cut_geometry w.1 w.2 t (b y) m H (clocks y hy).1 (clocks y hy).2 e ep mono
      (nearest y hy) seed.2 (fun j hj => le_of_not_gt fun err => good ⟨route.1,seed,j,hj,err⟩) positive ?_⟩
    intro j jp jH
    obtain ⟨far,domain,avoid,spend⟩ := route.2.2.2 j jp jH
    exact ⟨far,fun _ h => domain h,avoid,spend⟩
  have mE : MeasurableSet E := isClosed_cthickening.measurableSet.inter measurableSet_ball
  have integral := buffered_cut_integration hp mE D U A x r m H T Y cell mc anchor eligible _ grouped G
    (fun t _ y hy => measurableSet_bufferedLastCut _ _ _ _ (mc y hy) ..) ENNReal.coe_ne_top pointwise
  have card : T.card ≤ tstar := (Finset.card_le_card tested).trans_eq (by simp)
  let cost := (T.card:ℝ≥0∞)*ENNReal.ofReal (128*(2*ℓ)^d)*bufferedEscapeCapacity μ cfg D U x r A m H
  let half := ((c₀:ℝ≥0∞)*p₀)/2
  have finite : half*volume E ≠ ∞ := ENNReal.mul_ne_top (by dsimp [half]; finiteness)
    (isBounded_ball.subset (inter_subset_right (s:=cthickening 1 A))).measure_lt_top.ne
  have exc : (T.card:ℝ≥0∞)*Y.card*δ*volume E ≤ half*volume E := by
    apply mul_le_mul_left _ _
    exact (mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr card) _) _).trans budget
  have all : (c₀:ℝ≥0∞)*p₀*volume E ≤ cost+half*volume E := by
    rw [mul_comm (c₀:ℝ≥0∞),mul_assoc]
    exact (mul_le_mul_right mass _).trans (integral.trans (add_le_add le_rfl exc))
  have halves : half+half=(c₀:ℝ≥0∞)*p₀ := ENNReal.add_halves _
  rw [← halves,add_mul] at all
  have one : half*volume E ≤ cost := ENNReal.le_of_add_le_add_right finite all
  have twice : (c₀:ℝ≥0∞)*p₀*volume E ≤ 2*cost := by rw [← halves,add_mul,two_mul]; exact add_le_add one one
  apply twice.trans
  change 2*((T.card:ℝ≥0∞)*ENNReal.ofReal (128*(2*ℓ)^d)*_) ≤ _
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_left _ _
  rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have cap : (T.card:ℝ) ≤ r^2 := (Nat.cast_le.mpr card).trans time
  have pref : (256:ℝ) ≤ 256^d := (by norm_num : (256:ℝ)=256^1).le.trans
    (pow_le_pow_right₀ (by norm_num) (show 1 ≤ d from hd))
  have coeff : 256*(2:ℝ)^d ≤ 512^d := by
    rw [show (512:ℝ)=256*2 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right pref (by positivity)
  rw [mul_pow]
  have rad : 0 ≤ ℓ^d := pow_nonneg (by linarith) _
  nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_right coeff (sq_nonneg r)) (le_refl (ℓ^d)) rad (by positivity),
    mul_le_mul_of_nonneg_right cap (show 0 ≤ 256*(2:ℝ)^d*ℓ^d by positivity)]

end Capacity.Paper62
