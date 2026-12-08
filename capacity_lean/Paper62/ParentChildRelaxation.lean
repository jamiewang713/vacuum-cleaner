import Paper62.PropositionSixThree

/-! Transfer from good child windows to relaxed landings on the parent clock in Section 7. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

/-- A doubled-core landing has the same mass in the projected child and the parent
for every test radius up to the child radius, including the full unit buffer. -/
theorem parent_child_core_mass {D : Set (Space d)} (b w : Space d) {r s : ℝ}
    (hr : 1≤r) (hw : w∈ball b (2*r)) (hs : s≤r) (inside : ball b (4*r)⊆D)
    (tr : ℕ → ProtectedQuery d) (n : ℕ) :
    protectedMass (ball b (4*r)) (fun i => (tr i).project (ball b (4*r))) n (ball w s) =
      protectedMass D tr n (ball w s) := by
  have incl : ball w s ⊆ ball b (4*r) := fun x hx => mem_ball.mpr (by
    linarith only [dist_triangle x w b,mem_ball.mp hx,mem_ball.mp hw,hs,hr])
  have buffer : ∀ x∈ball w s, closedBall x 1⊆ball b (4*r) := by
    intro x hx y hy
    apply mem_ball.mpr
    linarith only [dist_triangle y x b,dist_triangle x w b,mem_closedBall.mp hy,mem_ball.mp hx,mem_ball.mp hw,hs,hr]
  rw [projected_mass_with_clearance _ _ tr n incl (fun x hx => (buffer x hx).trans subset_closure),
    ← projected_mass_with_clearance D _ tr n (incl.trans inside)
      (fun x hx => (buffer x hx).trans (inside.trans subset_closure))]
  unfold protectedMass
  rw [project_protectedCount,inter_eq_left.mpr (incl.trans inside)]
  rfl

/-- The parent relaxation test at one completed query, with the landing
and the full interval of radii both taken on the parent trace. -/
def parentRelaxedLanding (o : Space d) (R s₀ : ℝ) (tr : ℕ → ProtectedQuery d) (n : ℕ) : Prop :=
  ∃ w, (tr n).discovery=some w ∧ ∀ s∈Icc s₀ R,
    protectedMass (ball o (4*R)) tr (n+1) (ball w s)≤ENNReal.ofReal (s^6)

theorem child_window_parent_landings {o b : Space d} {R r s₀ δ : ℝ} {tr : ℕ → ProtectedQuery d}
    {u L : ℕ} (hr : 1≤r) (ratio : 1000*r≤R) (central : b∈ball o (1.2*R))
    (start : (tr u).center∈ball b r)
    (unspent : ∀ k<u+L, protectedCount tr k (ball b r)<⌈r^2*(Real.log r)^3⌉₊)
    (parent : ∀ k<u+L, protectedCount tr k (ball o R)<⌈R^2*(Real.log R)^3⌉₊)
    (child : (fun i => (tr i).project (ball b (4*r)))∉failedCoreWindow b r s₀ δ L)
    (good : tr∉failedLargeBall o R r) :
    min L ⌈0.9*(L:ℝ)+1⌉₊ ≤ ((Finset.range L).filter fun j => parentRelaxedLanding o R s₀ tr (u+j) ∧
      ∃ w∈ball b (2*r), (tr (u+j)).discovery=some w).card := by
  let D := ball b (4*r)
  let q := fun i => (tr i).project D
  have sub : D⊆ball o (4*R) := fun x hx => mem_ball.mpr (by
    linarith only [dist_triangle x b o,mem_ball.mp hx,mem_ball.mp central,hr,ratio])
  have win : relaxationWindow b r s₀ δ q u L := by
    by_contra fail
    apply child ⟨u,start,?_,fail⟩
    intro k hk
    rw [project_protectedCount,inter_eq_left.mpr (ball_subset_ball (by linarith only [hr] : r≤4*r))]
    exact unspent k hk
  apply win.2.trans (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨range,w,hit,small⟩ := Finset.mem_filter.mp hj
  have hj := Finset.mem_range.mp range
  obtain ⟨v,hv,found,_⟩ := win.1 j hj
  have eq := Option.some.inj (found.symm.trans hit)
  subst v
  have actual : (tr (u+j)).discovery=some w := by
    change ((tr (u+j)).discovery.bind (fun x => if x∈D then some x else none))=some w at hit
    cases ht : (tr (u+j)).discovery with
    | none => simp [ht] at hit
    | some x =>
      rw [ht,Option.bind_some] at hit
      split at hit <;> simp_all
  refine Finset.mem_filter.mpr ⟨range,⟨w,actual,?_⟩,w,hv,actual⟩
  intro s hs
  by_cases sr : s≤r
  · rw [← parent_child_core_mass b w hr hv sr sub]
    exact small s ⟨hs.1,sr⟩
  · exact le_of_not_gt fun bad => good ⟨u+j+1,(fun k hk => parent k (by omega)),w,
      mem_closedBall.mpr (by linarith only [dist_triangle w b o,mem_ball.mp hv,mem_ball.mp central,hr,ratio]),
      s,⟨le_of_not_ge sr,hs.2⟩,bad⟩

theorem child_window_parent_quota {o b : Space d} {R r s₀ δ : ℝ} {tr : ℕ → ProtectedQuery d}
    {u L : ℕ} (hr : 1≤r) (ratio : 1000*r≤R) (central : b∈ball o (1.2*R))
    (start : (tr u).center∈ball b r)
    (unspent : ∀ k<u+L, protectedCount tr k (ball b r)<⌈r^2*(Real.log r)^3⌉₊)
    (parent : ∀ k<u+L, protectedCount tr k (ball o R)<⌈R^2*(Real.log R)^3⌉₊)
    (child : (fun i => (tr i).project (ball b (4*r)))∉failedCoreWindow b r s₀ δ L)
    (good : tr∉failedLargeBall o R r) :
    min L ⌈0.9*(L:ℝ)+1⌉₊ ≤ ((Finset.range L).filter fun j => parentRelaxedLanding o R s₀ tr (u+j)).card := by
  apply (child_window_parent_landings hr ratio central start unspent parent child good).trans (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨range,relax,_⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨range,relax⟩

end Capacity.Paper62

