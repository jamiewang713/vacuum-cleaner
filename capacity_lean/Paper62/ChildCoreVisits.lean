import Paper62.EscapeLevelBounds

/-! Each visit to a child core by a positive-time parent center uses a distinct
original atom. The initial center contributes at most one additional visit. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical
namespace Capacity.Paper62.ProtectedPolicy
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem discovery_fresh (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) {w : Space d} (hit : (π.queryTrace e q n).discovery=some w) :
    w∈q.1 ∧ ∀ i<n, w∉closedBall (π.queryTrace e q i).center (π.queryTrace e q i).radius := by
  let h := π.history e q n
  let a := π.action n (e,h)
  change (queryRecord a.1 a.2 (protectedSearch (unseenRegion D h) a.1 a.2 q)).discovery=some w at hit
  cases he : protectedSearch (unseenRegion D h) a.1 a.2 q with
  | inr y => simp [he,queryRecord] at hit
  | inl y =>
    have eq : y=w := by simpa only [he,queryRecord,Option.some.injEq] using hit
    subst y
    have spec := (protectedSearch_hit_spec he).1.1
    exact ⟨spec.1,fun i hi => by simpa only [h,π.history_apply_trace] using spec.2.1.2 ⟨i,hi⟩⟩

theorem hit_of_next_center_mem (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ)
    (inside : (π.queryTrace e q (n+1)).center∈D) :
    (π.queryTrace e q n).discovery=some (π.queryTrace e q (n+1)).center := by
  have next := π.next_center n (e,π.history e q (n+1))
  change (π.history e q (n+1) (Fin.last n)).NextCenter D (π.action (n+1) (e,π.history e q (n+1))).1 at next
  rw [π.history_apply_trace,← π.queryTrace_center] at next
  change (π.queryTrace e q n).NextCenter D (π.queryTrace e q (n+1)).center at next
  cases he : (π.queryTrace e q n).discovery with
  | none => exact False.elim ((show (π.queryTrace e q (n+1)).center∉D by simpa only [ProtectedQuery.NextCenter,he] using next) inside)
  | some w => exact congrArg some (show (π.queryTrace e q (n+1)).center=w by simpa only [ProtectedQuery.NextCenter,he] using next).symm

theorem finite_core_visit_count (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (B : PoissonWindow d) (inside : B.1⊆D) (I : Finset ℕ) :
    (I.filter fun n => (π.queryTrace e q n).center∈B.1).card≤configurationCount B q+1 := by
  let tr := π.queryTrace e q
  let W (n : ℕ) := (tr n).center
  let J := I.filter fun n => n≠0 ∧ W n∈B.1
  have hit (i : ℕ) (hi : i+1∈J) : (tr i).discovery=some (W (i+1)) :=
    π.hit_of_next_center_mem e q i (inside (Finset.mem_filter.mp hi).2.2)
  have unique (i j : ℕ) (lt : i<j) (hi : i+1∈J) (hj : j+1∈J) : W (i+1)≠W (j+1) := by
    have fresh := (π.discovery_fresh e q j (hit j hj)).2 i lt
    have feasible := π.observe_feasible i e (π.history e q i) q
    change (tr i).Feasible D at feasible
    simp only [ProtectedQuery.Feasible,hit i hi] at feasible
    intro eq
    apply fresh
    change dist (W (j+1)) (W i)≤(tr i).radius
    rw [← eq,dist_comm]
    exact feasible.2.le
  have inject : (J : Set ℕ).InjOn W := by
    intro i hi j hj eq
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_filter.mp hi).2.1
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_filter.mp hj).2.1
    rcases lt_trichotomy a b with lt|same|gt
    · exact (unique a b lt hi hj eq).elim
    · rw [same]
    · exact (unique b a gt hj hi eq.symm).elim
  have sub : (↑(J.image W) : Set (Space d))⊆q.1 ∩ B.1 := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_filter.mp hi).2.1
    exact ⟨(π.discovery_fresh e q a (hit a hi)).1,(Finset.mem_filter.mp hi).2.2⟩
  have card := Set.ncard_le_ncard sub (configuration_window_finite q B)
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn inject] at card
  have cover : (I.filter fun n => W n∈B.1)⊆insert 0 J := by
    intro n hn
    by_cases zero : n=0
    · simp only [zero,Finset.mem_insert_self]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,zero,(Finset.mem_filter.mp hn).2⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_insert_le ..).trans (Nat.add_le_add_right card 1))

end Capacity.Paper62.ProtectedPolicy

