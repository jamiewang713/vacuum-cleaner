import Paper62.FourDirections
import Paper62.IsotropicResampling

/-! Selecting four long independent blocks in the argument for (2.5). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal BigOperators Function

namespace Capacity.Paper62

private abbrev Dir (d : ℕ) := sphere (0 : Space d) 1

/-- After fixing all lengths, the directions outside any four selected indices
can be integrated as an independent translation of the test ball. -/
theorem direction_sum_with_four_long {d : ℕ} (hd : 4 ≤ d) {ι : Type*} [Fintype ι]
    (ρ : ι → ℝ) (t : Finset ι) (ht : t.card = 4) {u s : ℝ} (hu : 0 < u)
    (hρ : ∀ i ∈ t, u ≤ ρ i) (hs : 0 ≤ s) (x : Space d) :
    (Measure.pi fun _ : ι => uniformDirection d)
      {θ | (∑ i, ρ i • (θ i).1) ∈ ball x s} ≤ ENNReal.ofReal ((4*s/u)^d) := by
  classical
  let μ := uniformDirection d
  let : IsProbabilityMeasure μ := uniformDirection_probability (by omega)
  let sel := fun i : ι => i ∈ t
  let dec : DecidablePred sel := Classical.decPred _
  let : DecidablePred sel := dec
  let : Fintype (Subtype sel) := @Subtype.fintype ι sel dec _
  let : Fintype {i // ¬sel i} := @Subtype.fintype ι (fun i => ¬sel i)
    (fun i => @instDecidableNot (sel i) (dec i)) _
  let Q := Measure.pi fun _ : Subtype sel => μ
  let Q' := Measure.pi fun _ : {i // ¬sel i} => μ
  let X := fun θ : Subtype sel → Dir d => ∑ i : Subtype sel, ρ i • (θ i).1
  let Y := fun θ : {i // ¬sel i} → Dir d => ∑ i : {i // ¬sel i}, ρ i • (θ i).1
  let E := {p : (Subtype sel → Dir d) × ({i // ¬sel i} → Dir d) | X p.1 + Y p.2 ∈ ball x s}
  have hE : MeasurableSet E := measurableSet_ball.preimage (by dsimp [X,Y]; fun_prop)
  have hh := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) sel
  have heq : {θ : ι → Dir d | (∑ i, ρ i • (θ i).1) ∈ ball x s} =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Dir d) sel) ⁻¹' E := by
    ext θ
    exact iff_of_eq (congrArg (· ∈ ball x s)
      (Fintype.sum_subtype_add_sum_subtype sel (fun i => ρ i • (θ i).1)).symm)
  rw [heq, hh.measure_preimage hE.nullMeasurableSet, Measure.prod_apply_symm hE]
  let e : Fin 4 ≃ Subtype sel := (Fintype.equivFinOfCardEq (by
    exact (Fintype.card_congr (Equiv.refl t : Subtype sel ≃ t)).trans ((Fintype.card_coe t).trans ht))).symm
  have h_ind : iIndepFun (fun (i : Subtype sel) (θ : Subtype sel → Dir d) => θ i) Q :=
    iIndepFun_pi (μ := fun _ : Subtype sel => μ) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  calc
    _ ≤ ∫⁻ _ : {i // ¬sel i} → Dir d, ENNReal.ofReal ((4*s/u)^d) ∂Q' := by
      apply lintegral_mono
      intro η
      have h := four_direction_smallBall hd Q (fun i θ => θ (e i))
        (fun i => measurable_pi_apply _) (h_ind.precomp e.injective)
        (fun i => (measurePreserving_eval (fun _ : Subtype sel => μ) (e i)).map_eq)
        (fun i => ρ (e i)) hu (fun i => hρ _ (e i).property) hs (x-Y η)
      change Q ((fun θ => (θ,η)) ⁻¹' E) ≤ _
      apply (measure_mono ?_).trans h
      intro θ hθ
      have he := e.sum_comp (fun i : Subtype sel => ρ i • (θ i).1)
      change (∑ i, ρ (e i) • (θ (e i)).1) ∈ ball (x-Y η) s
      rw [he, mem_ball, dist_eq_norm]
      change dist (X θ + Y η) x < s at hθ
      rw [dist_eq_norm] at hθ
      change ‖X θ - (x-Y η)‖ < s
      rwa [show X θ - (x-Y η) = X θ + Y η - x by abel]
    _ = _ := by simp [Q']

/-- For independent isotropic block endpoints, the only additional failure
event is that fewer than four radii reach the specified threshold. -/
theorem independent_isotropic_block_sum {d : ℕ} (hd : 4 ≤ d) {ι : Type*} [Fintype ι]
    (ν : ι → Measure (Space d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, OrthogonallyInvariant (ν i)) {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (x : Space d) :
    (Measure.pi ν) {z | (∑ i, z i) ∈ ball x s} ≤
      (Measure.pi ν) {z | ¬ ∃ t : Finset ι, t.card = 4 ∧ ∀ i : t, u ≤ ‖z i‖} +
        ENNReal.ofReal ((4*s/u)^d) := by
  classical
  let μ := uniformDirection d
  let : IsProbabilityMeasure μ := uniformDirection_probability (by omega)
  let Q := Measure.pi fun _ : ι => μ
  let R := Measure.pi ν
  let B := {z : ι → Space d | ¬ ∃ t : Finset ι, t.card = 4 ∧ ∀ i : t, u ≤ ‖z i‖}
  have hB : MeasurableSet B := by
    apply MeasurableSet.compl (s := {z : ι → Space d | ∃ t : Finset ι, t.card = 4 ∧ ∀ i : t, u ≤ ‖z i‖})
    simp_rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro t
    by_cases ht : t.card = 4
    · simp only [ht, true_and, ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const ((measurable_pi_apply _).norm)
    · simp [ht]
  let A := {z : ι → Space d | (∑ i, z i) ∈ ball x s}
  have hA : MeasurableSet A := measurableSet_ball.preimage (by fun_prop)
  let F := fun (p : (ι → Space d) × (ι → Dir d)) i => ‖p.1 i‖ • (p.2 i).1
  have hpres : MeasurePreserving F (R.prod Q) R := by
    have hp (i : ι) : MeasurePreserving (fun p : Space d × Dir d => ‖p.1‖ • p.2.1)
        ((ν i).prod μ) (ν i) := ⟨by fun_prop, isotropic_resample_direction (by omega) (hν i)⟩
    have hpi := measurePreserving_pi (f := fun _ (p : Space d × Dir d) => ‖p.1‖ • p.2.1)
      (fun i => (ν i).prod μ) ν hp
    have hsplit := measurePreserving_arrowProdEquivProdArrow (Space d) (Dir d) ι ν (fun _ => μ)
    have hinv := MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow (Space d) (Dir d) ι) hsplit
    have h := hpi.comp hinv
    exact h
  change R A ≤ R B + _
  rw [← hpres.measure_preimage hA.nullMeasurableSet, Measure.prod_apply (hA.preimage hpres.measurable)]
  let c := ENNReal.ofReal ((4*s/u)^d)
  calc
    _ ≤ ∫⁻ z, (B.indicator (fun _ => (1 : ℝ≥0∞)) z + c) ∂R := by
      apply lintegral_mono
      intro z
      dsimp only
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
        exact prob_le_one.trans (le_self_add ..)
      · rw [indicator_of_notMem hz, zero_add]
        obtain ⟨t,ht,hz'⟩ := not_not.mp hz
        exact direction_sum_with_four_long hd (fun i => ‖z i‖) t ht hu
          (fun i hi => hz' ⟨i,hi⟩) hs x
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator hB), lintegral_indicator_const hB]
      simp [R, c]

/-- Four disjoint groups suffice for the short-radius exception. Each group
that contains only short endpoints pays the product of its marginal bounds. -/
theorem fewer_than_four_long_blocks {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : ι → Measure (Space d)) [∀ i, IsProbabilityMeasure (ν i)] (u : ℝ)
    (G : Fin 4 → Finset ι) (hG : Pairwise (Disjoint on G))
    (q : ℝ≥0∞) (hq : ∀ i, ν i {z | ‖z‖ < u} ≤ q) :
    (Measure.pi ν) {z | ¬ ∃ t : Finset ι, t.card = 4 ∧ ∀ i : t, u ≤ ‖z i‖} ≤
      ∑ j, q^(G j).card := by
  classical
  let A := fun j => ((G j : Finset ι) : Set ι).pi (fun _ => {z : Space d | ‖z‖ < u})
  have hsub : {z : ι → Space d | ¬ ∃ t : Finset ι, t.card = 4 ∧ ∀ i : t, u ≤ ‖z i‖} ⊆
      ⋃ j, A j := by
    intro z hz
    by_contra hn
    have hchoose (j : Fin 4) : ∃ i ∈ G j, u ≤ ‖z i‖ := by
      by_contra! hshort
      exact hn (mem_iUnion.mpr ⟨j, hshort⟩)
    choose f hmem hlong using hchoose
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hG hne) (hmem i) (hij ▸ hmem j)
    apply hz
    refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injective _ hinj], ?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact hlong j
  apply ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _)).trans
  apply Finset.sum_le_sum
  intro j _
  dsimp only [A]
  rw [Measure.pi_pi_finset, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun i _ => hq i

end Capacity.Paper62
