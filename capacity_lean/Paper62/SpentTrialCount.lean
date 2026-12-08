import Paper62.SpentChildStarts
import Paper62.EscapeSelectionBudget

/-! Charging the distinct good-child starts to the actual forward greedy
selection of trial origins. Times are zero-based query indices. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical
namespace Capacity.Paper62
variable {d : ℕ} {ι : Type*}

def childTrialOrigin (G : Finset ι) (b : ι → Space d) (o : Space d) (R r s₀ : ℝ)
    (tr : ℕ → ProtectedQuery d) (n : ℕ) : Prop :=
  parentRelaxedLanding o R s₀ tr n ∧ ∃ i∈G, ∃ w∈ball (b i) (2*r), (tr n).discovery=some w

theorem spent_child_trial_count {E : Type*} [MeasurableSpace E] {o : Space d} {R r s₀ δ : ℝ}
    (G : Finset ι) (b : ι → Space d) (π : ProtectedPolicy d (ball o (4*R)) E) (e : E) (cfg : Configuration d)
    {m L stop : ℕ} (gap : 0<m) (length : 0<L) (hr : 1≤r) (ratio : 1000*r≤R)
    (central : ∀ i∈G, b i∈ball o (1.2*R)) (disj : (G : Set ι).PairwiseDisjoint (fun i => ball (b i) r)) :
    let tr := π.queryTrace e cfg
    let K := ⌈r^2*(Real.log r)^3⌉₊
    (∀ j<stop, protectedCount tr j (ball o R)<⌈R^2*(Real.log R)^3⌉₊) → tr∉failedLargeBall o R r →
    (∀ i∈G, (fun j => (tr j).project (ball (b i) (4*r)))∉failedCoreWindow (b i) r s₀ δ L ∧
      ∃ t<stop, K≤protectedCount tr t (ball (b i) r)) →
    G.card*(K-L)≤(keptOpportunities (childTrialOrigin G b o R r s₀ tr) m stop).card*(m+L) := by
  intro tr K parent heavy children
  let active := childTrialOrigin G b o R r s₀ tr
  let kept := keptOpportunities active m stop
  have spec := (keptOpportunities_spec active gap stop).2.2
  have starts (i : ↥G) := spent_child_starts π e cfg hr ratio (central i i.2) length parent heavy
    (children i i.2).1 (children i i.2).2
  let S (i : ↥G) := (starts i).choose
  have facts (i : ↥G) := (starts i).choose_spec
  have exclusive : ((Finset.univ : Finset ↥G) : Set ↥G).PairwiseDisjoint S := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro u hi hj
    exact Set.disjoint_left.mp (disj i.2 j.2 (fun eq => ne (Subtype.ext eq))) ((facts i).2 u hi).1 ((facts j).2 u hj).1
  let J := Finset.univ.biUnion S
  have low : G.card*(K-L)≤J.card := by
    rw [show J.card=∑ i, (S i).card from Finset.card_biUnion exclusive]
    have bound (i : ↥G) : K-L≤(S i).card := by have h : K≤(S i).card+L := (facts i).1; omega
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i))
  let A (t : ℕ) := Finset.Ico (t-L) (t+m)
  have contain : J⊆kept.biUnion A := by
    intro u hu
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨_,stop',t,ht,relax,w,core,hit⟩ := (facts i).2 u hi
    obtain ⟨gt,le⟩ := Finset.mem_Ioc.mp ht
    have ha : active (t-1) := ⟨relax,i,i.2,w,core,hit⟩
    obtain ⟨j,chosen,before,after⟩ := spec (t-1) (by omega) ha
    exact Finset.mem_biUnion.mpr ⟨j,chosen,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have size (t : ℕ) : (A t).card≤m+L := by simp only [A,Nat.card_Ico]; omega
  change G.card*(K-L)≤kept.card*(m+L)
  exact low.trans ((Finset.card_le_card contain).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (s:=kept) (fun t _ => size t)).trans_eq (by simp))))

end Capacity.Paper62

