import Paper62.EscapeHistory
import Capacity.PoissonNullSets
import Capacity.PoissonTranslation
import Capacity.PoissonNoTies

/-! Coupling the fresh escape test to a protected controller after a
discovery. All subsequent searches use a single fresh Poisson cloud
restricted by the recorded past. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62
namespace ProtectedPolicy

variable {d n : ℕ} {E : Type*} [MeasurableSpace E] {D : Set (Space d)}

def continueFrom (π : ProtectedPolicy d D E) (e : E) (h : QueryHistory d n) (q : Configuration d) :
    (k : ℕ) → QueryHistory d (n+k)
  | 0 => h
  | k+1 => let g := π.continueFrom e h q k; Fin.snoc g (π.observe (n+k) e g q)

theorem measurable_continueFrom (π : ProtectedPolicy d D E) (hD : MeasurableSet D)
    (n k : ℕ) : Measurable (fun p : (E × QueryHistory d n) × Configuration d => π.continueFrom p.1.1 p.1.2 p.2 k) := by
  induction k with
  | zero => exact measurable_fst.snd
  | succ k ih =>
    let X := (E × QueryHistory d n) × Configuration d
    let g (p : X) := π.continueFrom p.1.1 p.1.2 p.2 k
    let F (p : X) := ((p.1.1,g p),p.2)
    have mf : Measurable F := (measurable_fst.fst.prodMk ih).prodMk measurable_snd
    have mo := (π.measurable_observe hD (n+k)).comp mf
    exact measurable_snoc_history (h := g) ih mo

theorem continueFrom_history (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n k : ℕ) :
    π.continueFrom e (π.history e q n) q k = π.history e q (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [continueFrom,ih,history,Nat.add_succ]; rfl

private theorem fresh_inside_query (π : ProtectedPolicy d D E) {k : ℕ} (e : E) (q : Configuration d)
    (w : Space d) (hi : q.1.Infinite) (ht : ∀ u ∈ insert w q.1, InjOn (dist u) q.1)
    (g : QueryHistory d (n+k)) (h : QueryHistory d n) :
    let v := greedyPath q.1 w
    let a := π.action (n+k) (e,g)
    let V := (walkState q.1 w k).2
    a.1 = v k → v k ∈ D → ball (v k) (dist (v k) (v (k+1))) ⊆ D →
    v (k+1) ∈ unseenRegion D h →
    (∀ y ∈ q.1, y ∈ unseenRegion D g ↔ y ∈ unseenRegion D h ∧ y ∉ V) →
    π.observe (n+k) e g q = queryRecord (v k) 0 (.inl (v (k+1))) ∧
    ∀ y ∈ q.1, y ∈ unseenRegion D (Fin.snoc g (π.observe (n+k) e g q)) ↔
      y ∈ unseenRegion D h ∧ y ∉ (walkState q.1 w (k+1)).2 := by
  intro v a V ha hc hball hel hregion
  have hspec := greedyPath_step_spec q.2 hi w k
  have hcand : v (k+1) ∈ q.1 := hspec.1
  have hmin {y : Space d} (hy : y ∈ q.1) (hyv : y ∉ V) : dist (v k) (v (k+1)) ≤ dist (v k) y := hspec.2.2 y ⟨hy,hyv⟩
  have hc' : v k ∈ insert w q.1 := by
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (greedyPath_step_spec q.2 hi w k).1
  have hrad : dist (v k) (v (k+1)) ≤ a.2 := by
    obtain ⟨b,hb,hl⟩ := π.exterior_cutoff (n+k) (e,g) (ha ▸ hc)
    by_contra! hlt
    apply hb (hball (mem_ball.mpr ?_))
    rw [dist_comm,← ha,hl]
    simpa only [ha] using hlt
  have win : protectedSearch (unseenRegion D g) a.1 a.2 q = .inl (v (k+1)) := by
    apply protectedSearch_eq_of_choice
    refine ⟨⟨⟨hcand,(hregion _ hcand).mpr ⟨hel,hspec.2.1⟩,?_⟩,by simp⟩,?_⟩
    · simpa only [mem_closedBall,ha,dist_comm (v (k+1))] using hrad
    · intro y hy
      obtain ⟨⟨hyq,hyg,_⟩,_⟩ := hy
      rw [ha]
      exact ⟨hmin hyq ((hregion _ hyq).mp hyg).2,fun he => (ht _ hc' hcand hyq he) ▸ le_rfl⟩
  have ho : π.observe (n+k) e g q = queryRecord (v k) 0 (.inl (v (k+1))) := by
    change queryRecord a.1 a.2 (protectedSearch _ _ _ _) = _
    rw [win,ha]
    rfl
  refine ⟨ho,fun y hy => ?_⟩
  rw [unseenRegion_snoc,ho,visited_succ]
  change (y ∈ unseenRegion D g ∧ ¬ dist y (v k) ≤ dist (v k) (v (k+1))) ↔
    y ∈ unseenRegion D h ∧ y ∉ insert (v (k+1)) V
  rw [hregion y hy,dist_comm y,Finset.mem_insert]
  constructor
  · rintro ⟨⟨hyh,hyv⟩,hyb⟩
    exact ⟨hyh,fun h' => h'.elim (fun he => hyb (he ▸ le_rfl)) hyv⟩
  · rintro ⟨hyh,hyv⟩
    have hnot := fun h' => hyv (Or.inr h')
    exact ⟨⟨hyh,hnot⟩,fun hle => hyv (Or.inl (ht _ hc' hy hcand (hle.antisymm (hmin hy hnot))))⟩

/-- Whenever all the fresh landings are eligible and all fresh search
balls stay inside D, the protected policy makes exactly those discoveries,
whatever admissible cutoffs it chooses. -/
theorem continueFrom_follows_fresh (π : ProtectedPolicy d D E) (e : E) (h : QueryHistory d n)
    (q : Configuration d) (w : Space d) (hi : q.1.Infinite) (hstart : w ∉ q.1)
    (ht : ∀ u ∈ insert w q.1, InjOn (dist u) q.1) (hc : (π.action n (e,h)).1 = w) (hw : w ∈ D) (H : ℕ)
    (hel : ∀ k < H, greedyPath q.1 w (k+1) ∈ unseenRegion D h)
    (hb : ∀ k < H, stepBall q.1 w k ⊆ D) :
    ∀ i : Fin H, (π.continueFrom e h q H (Fin.natAdd n i)).discovery = some (greedyPath q.1 w (i+1)) := by
  let v := greedyPath q.1 w
  let g (k : ℕ) := π.continueFrom e h q k
  have inv (k : ℕ) (hk : k ≤ H) :
      (π.action (n+k) (e,g k)).1 = v k ∧
      (∀ y ∈ q.1, y ∈ unseenRegion D (g k) ↔ y ∈ unseenRegion D h ∧ y ∉ (walkState q.1 w k).2) ∧
      ∀ i : Fin k, (g k (Fin.natAdd n i)).discovery = some (v (i+1)) := by
    induction k with
    | zero =>
      refine ⟨hc,fun y hy => ?_,fun i => i.elim0⟩
      have hne : y ≠ w := fun he => hstart (he ▸ hy)
      simp [g,continueFrom,walkState,hne]
    | succ k ih =>
      obtain ⟨hact,hr,hrec⟩ := ih (Nat.le_of_succ_le hk)
      have hvd : v k ∈ D := by
        cases k with
        | zero => exact hw
        | succ k => exact (hel k (by omega)).1
      obtain ⟨hobs,hn⟩ := fresh_inside_query π e q w hi ht (g k) h hact hvd (hb k hk) (hel k hk) hr
      have last : g (k+1) (Fin.last (n+k)) = queryRecord (v k) 0 (.inl (v (k+1))) := by
        exact (Fin.snoc_last (α := fun _ : Fin (n+k+1) => ProtectedQuery d) ..).trans hobs
      have hnext := π.next_center (n+k) (e,g (k+1))
      change (g (k+1) (Fin.last (n+k))).NextCenter D _ at hnext
      rw [last] at hnext
      refine ⟨hnext,hn,fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact congrArg ProtectedQuery.discovery last
      · exact (congrArg ProtectedQuery.discovery (Fin.snoc_castSucc
          (α := fun _ : Fin (n+k+1) => ProtectedQuery d) (π.observe (n+k) e (g k) q) (g k) (Fin.natAdd n j))).trans (hrec j)
  exact (inv H le_rfl).2.2

end ProtectedPolicy
end Capacity.Paper62
