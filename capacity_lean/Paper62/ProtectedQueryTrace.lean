import Capacity.Definitions

/-! The realized geometric observations in Section 3. Projection keeps
the completed-query clock, including queries that miss the child. -/

noncomputable section
open Set Metric
open scoped NNReal ENNReal

namespace Capacity.Paper62

/-- One completed query records its stopping radius even when it has
no interior discovery. -/
structure ProtectedQuery (d : ℕ) where
  center : Space d
  radius : ℝ≥0
  discovery : Option (Space d)

namespace ProtectedQuery
variable {d : ℕ}

/-- A discovery lies on the stopping sphere. From an interior center
an exterior outcome must have a feasible exterior cutoff. -/
def Feasible (D : Set (Space d)) (q : ProtectedQuery d) : Prop :=
  match q.discovery with
  | some w => w ∈ D ∧ dist q.center w = q.radius
  | none => q.center ∈ D → ∃ w ∉ D, dist q.center w = q.radius

def NextCenter (D : Set (Space d)) (q : ProtectedQuery d) (c : Space d) : Prop :=
  match q.discovery with
  | some w => c = w
  | none => c ∉ D

def project (D : Set (Space d)) (q : ProtectedQuery d) : ProtectedQuery d := by
  classical
  exact { q with discovery := q.discovery.bind (fun w => if w ∈ D then some w else none) }

theorem project_feasible {D U : Set (Space d)} (hU : U ⊆ D) {q : ProtectedQuery d}
    (hq : q.Feasible D) : (q.project U).Feasible U := by
  classical
  cases q with
  | mk c r w =>
    cases w with
    | none =>
      intro hc
      obtain ⟨w,hw,hr⟩ := hq (hU hc)
      exact ⟨w,fun h => hw (hU h),hr⟩
    | some w =>
      by_cases hw : w ∈ U
      · simpa [project,Feasible,hw] using (show w ∈ U ∧ dist c w = r from ⟨hw,hq.2⟩)
      · simp only [project,Feasible,Option.bind_some,if_neg hw]
        exact fun _ => ⟨w,hw,hq.2⟩

theorem project_nextCenter {D U : Set (Space d)} (hU : U ⊆ D) {q : ProtectedQuery d}
    {c : Space d} (hc : q.NextCenter D c) : (q.project U).NextCenter U c := by
  classical
  cases q with
  | mk _ _ w =>
    cases w with
    | none => exact fun h => hc (hU h)
    | some w =>
      change c = w at hc
      subst c
      by_cases hw : w ∈ U <;> simp [NextCenter,project,hw]

/-- Tested closed ball clipped to the closure of the protected region,
also defined partway through a query. -/
def sweep (D : Set (Space d)) (q : ProtectedQuery d) (r : ℝ≥0) : Set (Space d) :=
  closure D ∩ closedBall q.center (min r q.radius)

theorem project_sweep {D U : Set (Space d)} (hU : U ⊆ D) (q : ProtectedQuery d) (r : ℝ≥0) :
    (q.project U).sweep U r = closure U ∩ q.sweep D r := by
  ext w
  exact ⟨fun h => ⟨h.1,closure_mono hU h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

end ProtectedQuery

/-- History after exactly n completed queries, including unsuccessful ones. -/
def protectedHistory {d : ℕ} (D : Set (Space d)) (q : ℕ → ProtectedQuery d) (n : ℕ) :=
  ⋃ k ∈ Finset.range n, (q k).sweep D (q k).radius

/-- Multiplicity count of interior discoveries in A, including the latest
completed query. The initial center is absent from this count. -/
def protectedCount {d : ℕ} (q : ℕ → ProtectedQuery d) (n : ℕ) (A : Set (Space d)) : ℕ := by
  classical
  exact ((Finset.range n).filter fun k => ∃ w ∈ A, (q k).discovery = some w).card

/-- The mass tested for relaxation in Section 3, in physical coordinates. -/
def protectedMass {d : ℕ} (D : Set (Space d)) (q : ℕ → ProtectedQuery d) (n : ℕ)
    (A : Set (Space d)) : ℝ≥0∞ :=
  MeasureTheory.volume (Metric.cthickening 1 (protectedHistory D q n) ∩ A) + protectedCount q n A

theorem project_protectedCount {d : ℕ} (U : Set (Space d)) (q : ℕ → ProtectedQuery d)
    (n : ℕ) (A : Set (Space d)) :
    protectedCount (fun k => (q k).project U) n A = protectedCount q n (A ∩ U) := by
  classical
  unfold protectedCount
  congr 1
  apply Finset.filter_congr
  intro k _
  cases hw : (q k).discovery with
  | none => simp [ProtectedQuery.project,hw]
  | some w =>
    by_cases h : w ∈ U <;> simp [ProtectedQuery.project,hw,h]

/-- The same n completed queries determine the child's entire tested set. -/
theorem project_protectedHistory {d : ℕ} {D U : Set (Space d)} (hU : U ⊆ D)
    (q : ℕ → ProtectedQuery d) (n : ℕ) :
    protectedHistory U (fun k => (q k).project U) n = closure U ∩ protectedHistory D q n := by
  ext w
  constructor
  · intro hw
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp hw
    rw [ProtectedQuery.project_sweep hU] at h
    exact ⟨h.1,mem_iUnion₂.mpr ⟨k,hk,h.2⟩⟩
  · rintro ⟨hw,h⟩
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp h
    apply mem_iUnion₂.mpr ⟨k,hk,?_⟩
    rw [ProtectedQuery.project_sweep hU]
    exact ⟨hw,h⟩

end Capacity.Paper62
