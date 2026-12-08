import Paper62.BrownianMarkedExit

/-! Independent successive marked exits on one Brownian trajectory in Section 2.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Capacity.Paper62

/-- Run the successive first exits on the original path. Each recursive
call starts at the previous exit and subtracts its position. -/
def successiveSphereExits {d : ℕ} : (k : ℕ) → (Fin k → ℝ) → BrownianTrajectory d →
    (Fin k → SphereExitRecord d) × BrownianTrajectory d
  | 0, _, f => (Fin.elim0,f)
  | k+1, r, f =>
    let first := sphereExitStep (r 0) f
    let rest := successiveSphereExits k (fun i => r i.succ) first.2
    (Fin.cons first.1 rest.1,rest.2)

private theorem split_head {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (k : ℕ) : MeasurePreserving (fun x : Fin (k+1) → A => (x 0,fun i : Fin k => x i.succ))
      (Measure.pi fun _ => ν) (ν.prod (Measure.pi fun _ : Fin k => ν)) := by
  have tail (x : Fin (k+1) → A) : Fin.removeNth (α := fun _ => A) 0 x = (fun i : Fin k => x i.succ) := by
    funext i
    simp [Fin.removeNth]
  simpa only [MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Equiv.coe_fn_symm_mk,tail] using
    measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) 0

private theorem cons_head {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (k : ℕ) : MeasurePreserving (fun z : A × (Fin k → A) => Fin.cons z.1 z.2)
      (ν.prod (Measure.pi fun _ : Fin k => ν)) (Measure.pi fun _ : Fin (k+1) => ν) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) 0).symm
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_zero'] using h

private theorem keep_middle {A M S D : Type*} [MeasurableSpace A] [MeasurableSpace M]
    [MeasurableSpace S] [MeasurableSpace D] {ν : Measure A} {η : Measure M} {Q : Measure S}
    (ρ : Measure D) [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {F : A × S → M × S} (h : MeasurePreserving F (ν.prod Q) (η.prod Q)) :
    MeasurePreserving (fun z : (A × D) × S =>
      let y := F (z.1.1,z.2)
      (y.1,(z.1.2,y.2))) ((ν.prod ρ).prod Q) (η.prod (ρ.prod Q)) := by
  have a := measurePreserving_prodAssoc ν ρ Q
  have b := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := ρ) (ν := Q))
  have c := (measurePreserving_prodAssoc ν Q ρ).symm
  have e := h.prod (MeasurePreserving.id ρ)
  have g := measurePreserving_prodAssoc η Q ρ
  have j := (MeasurePreserving.id η).prod (Measure.measurePreserving_swap (μ := Q) (ν := ρ))
  exact j.comp (g.comp (e.comp (c.comp (b.comp a))))

/-- With radii drawn independently of a single Brownian path and of one
another, the exit records are iid. The path after the last exit is fresh
and independent of their entire vector. -/
theorem successive_sphere_exit_law {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (hd : 0 < d)
    {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    (R : A → ℝ) (mR : Measurable R) (hR : ∀ a, 0 ≤ R a) (k : ℕ) :
    let η := (ν.prod Q).map (fun z => sphereExitRecord (R z.1) z.2)
    MeasurePreserving (fun z : (Fin k → A) × BrownianTrajectory d =>
      successiveSphereExits k (fun i => R (z.1 i)) z.2)
      ((Measure.pi (fun _ : Fin k => ν)).prod Q) ((Measure.pi (fun _ : Fin k => η)).prod Q) := by
  intro η
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  let step (z : A × BrownianTrajectory d) := sphereExitStep (R z.1) z.2
  have ms : Measurable step := measurable_sphereExitStep.comp ((mR.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurePreserving step (ν.prod Q) (η.prod Q) := ⟨ms,independent_radius_exit_restart hQ hd R mR hR⟩
  let : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map ms.fst.aemeasurable
  induction k with
  | zero =>
    have h0 : MeasurePreserving (fun _ : Fin 0 → A => (Fin.elim0 : Fin 0 → SphereExitRecord d))
        (Measure.pi fun _ => ν) (Measure.pi fun _ => η) := by
      refine ⟨measurable_const,?_⟩
      rw [Measure.pi_of_empty (fun _ : Fin 0 => η) Fin.elim0,Measure.map_const]
      simp
    exact h0.prod (MeasurePreserving.id Q)
  | succ k ih =>
    let v := Measure.pi (fun _ : Fin k => ν)
    let m := Measure.pi (fun _ : Fin k => η)
    have h1 := (split_head ν k).prod (MeasurePreserving.id Q)
    have h2 := keep_middle v hs
    have h3 := (MeasurePreserving.id η).prod ih
    have h4 := (measurePreserving_prodAssoc η m Q).symm
    have h5 := (cons_head η k).prod (MeasurePreserving.id Q)
    exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Sum the first j entries, with each component omitted once the vector ends. -/
def exitPrefixSum {k : ℕ} {E : Type*} [AddCommMonoid E] (v : Fin k → E) (j : ℕ) :=
  ∑ i, if i.val < j then v i else 0

private theorem prefix_succ {k : ℕ} {E : Type*} [AddCommMonoid E] (v : Fin (k+1) → E) (j : ℕ) :
    exitPrefixSum v (j+1) = v 0 + exitPrefixSum (fun i => v i.succ) j := by
  simp only [exitPrefixSum,Fin.sum_univ_succ,Fin.val_zero,Nat.zero_lt_succ,if_true,
    Fin.val_succ,Nat.succ_lt_succ_iff]

/-- On the original trajectory every prefix sum of displacements equals the
normalized Brownian position at the accumulated holding time. -/
theorem successive_exit_prefix_position {d : ℕ} (k : ℕ) (r : Fin k → ℝ)
    (f : BrownianTrajectory d) (h₀ : f 0 = 0) (j : ℕ) :
    let m := (successiveSphereExits k r f).1
    exitPrefixSum (fun i => (m i).2.2) j =
      (Real.sqrt d)⁻¹ • f (exitPrefixSum (fun i => (m i).2.1) j) := by
  induction k generalizing f j with
  | zero => simp [exitPrefixSum,h₀]
  | succ k ih =>
    cases j with
    | zero => simp [exitPrefixSum,h₀]
    | succ j =>
      let t := sphereExitTime (r 0) f
      let g := trajectoryAfter t f
      have hg : g 0 = 0 := by simp [g,trajectoryAfter]
      have h := ih (fun i => r i.succ) g hg j
      dsimp only at h ⊢
      rw [prefix_succ,prefix_succ]
      simp only [successiveSphereExits,Fin.cons_zero,Fin.cons_succ]
      rw [show (sphereExitStep (r 0) f).2 = g from rfl]
      rw [h]
      change (Real.sqrt d)⁻¹ • f t + (Real.sqrt d)⁻¹ • (f (t+_) - f t) = (Real.sqrt d)⁻¹ • f (t+_)
      rw [← smul_add]
      abel_nf

end Capacity.Paper62
