import Paper62.ParentChildRelaxation
import Paper62.ChildCoreVisits

/-! Distinct starting visits and the parent-relaxed trial candidates they
supply before the child and parent cutoffs on page 25. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

/-- A good spent child supplies at least K minus L distinct starts. Each has a
parent-relaxed landing in its doubled core in its next L completed queries. -/
theorem spent_child_starts {E : Type*} [MeasurableSpace E] {o b : Space d} {R r s₀ δ : ℝ}
    (π : ProtectedPolicy d (ball o (4*R)) E) (e : E) (cfg : Configuration d) {L stop : ℕ}
    (hr : 1≤r) (ratio : 1000*r≤R) (central : b∈ball o (1.2*R)) (length : 0<L) :
    let tr := π.queryTrace e cfg
    let K := ⌈r^2*(Real.log r)^3⌉₊
    (∀ k<stop, protectedCount tr k (ball o R)<⌈R^2*(Real.log R)^3⌉₊) →
    tr∉failedLargeBall o R r → (fun i => (tr i).project (ball b (4*r)))∉failedCoreWindow b r s₀ δ L →
    (∃ t<stop, K≤protectedCount tr t (ball b r)) →
    ∃ S : Finset ℕ, K≤S.card+L ∧ ∀ u∈S, (tr u).center∈ball b r ∧ u+L≤stop ∧
      ∃ t∈Finset.Ioc u (u+L), parentRelaxedLanding o R s₀ tr (t-1) ∧
        ∃ w∈ball b (2*r), (tr (t-1)).discovery=some w := by
  intro tr K parent heavy good spent
  let count (t : ℕ) := protectedCount tr t (ball b r)
  have existsHit : ∃ t, K≤count t := by obtain ⟨t,_,hit⟩ := spent; exact ⟨t,hit⟩
  let n := Nat.find existsHit
  have reached : K≤count n := Nat.find_spec existsHit
  obtain ⟨last,hstop,lastHit⟩ := spent
  have ns : n<stop := (Nat.find_min' existsHit lastHit).trans_lt hstop
  have increment (v l : ℕ) : count (v+l)≤count v+l := by
    induction l with
    | zero => simp
    | succ l ih => exact (ProtectedPolicy.protectedCount_succ_le tr (ball b r) (v+l)).trans (Nat.add_le_add_right ih 1)
  let I := (Finset.range (n-L)).filter fun j => ∃ w∈ball b r, (tr j).discovery=some w
  let S := I.map (addRightEmbedding 1)
  refine ⟨S,?_,?_⟩
  · have card : S.card=count (n-L) := Finset.card_map _
    rw [card]
    have add := increment (n-L) (min n L)
    rw [show n-L+min n L=n by omega] at add
    omega
  · intro u hu
    obtain ⟨j,hj,heq⟩ := Finset.mem_map.mp hu
    change j+1=u at heq
    subst u
    obtain ⟨range,w,inCore,hit⟩ := Finset.mem_filter.mp hj
    have small := Finset.mem_range.mp range
    have next := π.next_center j (e,π.history e cfg (j+1))
    change (π.history e cfg (j+1) (Fin.last j)).NextCenter _ (π.action (j+1) _).1 at next
    rw [π.history_apply_trace,← π.queryTrace_center] at next
    change (tr j).NextCenter _ (tr (j+1)).center at next
    have eq : (tr (j+1)).center=w := by simpa only [ProtectedQuery.NextCenter,hit] using next
    have start : (tr (j+1)).center∈ball b r := eq.symm ▸ inCore
    have unspent t (ht : t<j+1+L) : count t<K := lt_of_not_ge (Nat.find_min existsHit (show t<n by omega))
    have quota := child_window_parent_landings hr ratio central start unspent
      (fun t ht => parent t (by omega)) good heavy
    have enough : 0<min L ⌈0.9*(L:ℝ)+1⌉₊ := lt_min length (Nat.ceil_pos.mpr (by positivity))
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (enough.trans_le quota)
    obtain ⟨ir,relaxed,landed⟩ := Finset.mem_filter.mp hi
    have il := Finset.mem_range.mp ir
    exact ⟨start,by omega,j+1+i+1,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,by simpa using relaxed,by simpa using landed⟩

end Capacity.Paper62

