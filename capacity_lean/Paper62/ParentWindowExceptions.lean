import Paper62.ParentWindowAssembly
import Paper62.ChildColorCount

/-! Deterministic reduction of a failed parent window to the large-ball,
bad-child, separated-spent-child and atom-count exceptions. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {ι : Type*}

def badChildFamily (G : Finset ι) (b : ι → Space d) (r s₀ δ : ℝ) (L k : ℕ) (tr : ℕ → ProtectedQuery d) : Prop :=
  ∃ S∈G.powersetCard k, (S : Set ι).PairwiseDisjoint (fun i => ball (b i) (4*r)) ∧
    ∀ i∈S, (fun j => (tr j).project (ball (b i) (4*r)))∈failedCoreWindow (b i) r s₀ δ L

def separatedSpentChildren (G : Finset ι) (b : ι → Space d) (o : Space d) (R r s₀ δ : ℝ)
    (L k : ℕ) (tr : ℕ → ProtectedQuery d) : Prop :=
  ∃ stop, (∀ j<stop, protectedCount tr j (ball o R)<⌈R^2*(Real.log R)^3⌉₊) ∧
    ∃ S∈G.powersetCard k, (S : Set ι).Pairwise (fun i j => r*(Real.log R)^2≤dist (b i) (b j)) ∧
      ∀ i∈S, (fun j => (tr j).project (ball (b i) (4*r)))∉failedCoreWindow (b i) r s₀ δ L ∧
        ∃ j<stop, ⌈r^2*(Real.log r)^3⌉₊≤protectedCount tr j (ball (b i) r)

theorem parent_windows_of_mesh_exceptions {E χ η : Type*} [MeasurableSpace E] [Fintype χ] [Fintype η]
    {o : Space d} {R s₀ δ : ℝ} {N L k M : ℕ} (G : Finset ι) (b : ι → Space d) (c : ι → χ) (s : ι → η)
    (π : ProtectedPolicy d (ball o (4*R)) E) (e : E) (cfg : Configuration d) :
    let r : ℝ := ⌈R^δ⌉₊
    let tr := π.queryTrace e cfg
    1≤r → 1000*r≤R → (∀ i∈G, b i∈ball o (1.2*R)) →
    (∀ x∈closedBall o (R+4*r*N), ∃ i∈G, x∈ball (b i) r) →
    (∀ i∈G, ∀ j∈G, i≠j → c i=c j → Disjoint (ball (b i) (4*r)) (ball (b j) (4*r))) →
    (∀ i∈G, ∀ j∈G, i≠j → s i=s j → r*(Real.log R)^2≤dist (b i) (b j)) →
    (∀ i∈G, configurationCount (childCoreWindow (b i) r) cfg≤M) →
    confinedParentWindows o R r N tr → tr∉failedLargeBall o R r →
    ¬badChildFamily G b r s₀ δ L k tr → ¬separatedSpentChildren G b o R r s₀ δ L k tr →
    10≤L → ((Fintype.card χ+Fintype.card η)*k*(M+1)+L+1)*(L+1)≤N →
    tr∉failedCoreWindow o R s₀ δ N := by
  intro r tr hr ratio central cover dis sep atoms conf heavy noBad noSpent long budget
  rintro ⟨u,start,spend,fail⟩
  apply fail
  refine parent_window_of_exceptional_visits (G.image b) hr ratio ?_ ?_ conf heavy start spend long ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact central i hi
  · intro x hx
    obtain ⟨i,hi,close⟩ := cover x hx
    exact ⟨b i,Finset.mem_image_of_mem b hi,close⟩
  · let bad (i : ι) := (fun j => (tr j).project (ball (b i) (4*r)))∈failedCoreWindow (b i) r s₀ δ L
    let spent (i : ι) := ∃ j<u+N, ⌈r^2*(Real.log r)^3⌉₊≤protectedCount tr j (ball (b i) r)
    let marked (i : ι) := ¬bad i ∧ spent i
    let : DecidablePred marked := fun i => Classical.propDecidable (marked i)
    let F := (G.filter bad) ∪ (G.filter marked)
    have first : (G.filter bad).card≤Fintype.card χ*k := by
      apply colored_child_count G c k bad
      intro S hS all col
      have sub := (Finset.mem_powersetCard.mp hS).1
      exact noBad ⟨S,hS,(fun i hi j hj ne => dis i (sub hi) j (sub hj) ne (col i hi j hj)),all⟩
    have second : (G.filter marked).card≤Fintype.card η*k := by
      apply colored_child_count G s k marked
      intro S hS all col
      have sub := (Finset.mem_powersetCard.mp hS).1
      exact noSpent ⟨u+N,spend,S,hS,(fun i hi j hj ne => sep i (sub hi) j (sub hj) ne (col i hi j hj)),all⟩
    have cards : F.card≤(Fintype.card χ+Fintype.card η)*k := by
      rw [Nat.add_mul]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add first second)
    have sub : F⊆G := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
    have visits := π.visits_to_marked_children e cfg b r F (fun i hi x hx => mem_ball.mpr (by
      linarith only [dist_triangle x (b i) o,mem_ball.mp hx,mem_ball.mp (central i (sub hi)),ratio,hr]))
      M u N (fun i hi => atoms i (sub hi))
    have inc : (Finset.range N).filter (fun j => ∃ x∈G.image b, (tr (u+j)).center∈ball x r ∧
        exceptionalChild x r s₀ δ L (u+N) tr) ⊆
        (Finset.range N).filter (fun j => ∃ i∈F, (tr (u+j)).center∈ball (b i) r) := by
      intro j hj
      obtain ⟨rj,x,hx,core,marked⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨rj,i,?_,core⟩
      by_cases h : bad i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h,marked.resolve_left h⟩)
    have num := (Finset.card_le_card inc).trans (visits.trans (Nat.mul_le_mul_right (M+1) cards))
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right num L) 1)).trans budget

end Capacity.Paper62

