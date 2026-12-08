import Paper62.CutoffAgreement

/-! First disagreement between two walks driven by the same relative stream. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem fresh_cutoff_translate {d : ℕ} (a : ℝ) (x : Space d) (q : ℕ → Configuration d)
    (θ : ℕ → sphere (0 : Space d) 1) (n : ℕ) :
    let Z := cutoffRun a (0,∅) q θ n
    cutoffRun a (x,∅) q θ n = (x+Z.1, (x+·) '' Z.2) := by
  induction n with
  | zero => simp [cutoffRun]
  | succ n ih =>
    let s := cutoffRun a (0,∅) q θ n
    change cutoffStep a (cutoffRun a (x,∅) q θ n) _ _ = _
    rw [ih]
    have hK : cutoffCandidates a (x+s.1) ((x+·) '' s.2) (q n) = cutoffCandidates a s.1 s.2 (q n) := by
      apply Subtype.ext
      ext z
      change (_ ∧ _ ∧ (x+s.1)+z ∉ (x+·) '' s.2) ↔ _ ∧ _ ∧ s.1+z ∉ s.2
      simp [add_assoc]
    have hball (r : ℝ) : (x+·) '' ball s.1 r = ball (x+s.1) r := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        simpa [mem_ball] using hz
      · intro hy
        refine ⟨-x+y, ?_, by abel_nf⟩
        have he : dist (-x+y) s.1 = dist y (x+s.1) := by
          rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
        exact he.trans_lt hy
    change cutoffStep a (x+s.1,(x+·) '' s.2) _ _ =
      (x+(cutoffStep a s _ _).1, (x+·) '' (cutoffStep a s _ _).2)
    by_cases h : (cutoffCandidates a s.1 s.2 (q n)).1.Nonempty <;>
      simp only [cutoffStep, hK, h, if_true, if_false, image_union, hball, image_empty, add_assoc]

private theorem compare_cutoff_query {d : ℕ} (a : ℝ) (x : Space d) {P F G : Set (Space d)}
    (hsub : G ⊆ F) (hold : F ⊆ G ∪ P) (q : Configuration d) (θ : sphere (0 : Space d) 1)
    (hno : a • θ.1 ∉ q.1) :
    let U := cutoffStep a (x,F) q θ
    let V := cutoffStep a (x,G) q θ
    (V.1 ∉ P → U.1 = V.1) ∧ (U.1 = V.1 → V.2 ⊆ U.2 ∧ U.2 ⊆ V.2 ∪ P) := by
  let L := cutoffCandidates a x F q
  let K := cutoffCandidates a x G q
  have hLK : L.1 ⊆ K.1 := fun _ h => ⟨h.1,h.2.1,fun hg => h.2.2 (hsub hg)⟩
  by_cases hK : K.1.Nonempty
  · let z := nearestUnvisited K.1 0 ∅
    have hgreedy := nearestUnvisited_isGreedyChoice K.2 0 ∅ (by simpa using hK)
    have hz : z ∈ K.1 := hgreedy.1.1
    have hzL (hp : x+z ∉ P) : z ∈ L.1 :=
      ⟨hz.1, hz.2.1, fun h => (hold h).elim hz.2.2 hp⟩
    have hV : cutoffStep a (x,G) q θ = (x+z, G ∪ ball x ‖z‖) := by
      simp only [cutoffStep, ← show K = cutoffCandidates a x G q from rfl, if_pos hK, z]
    rw [hV]
    by_cases hL : L.1.Nonempty
    · let y := nearestUnvisited L.1 0 ∅
      have hU : cutoffStep a (x,F) q θ = (x+y, F ∪ ball x ‖y‖) := by
        simp only [cutoffStep, ← show L = cutoffCandidates a x F q from rfl, if_pos hL, y]
      rw [hU]
      constructor
      · intro hp
        have hy : y = z := nearestUnvisited_eq_of_isGreedyChoice L.2
          ⟨⟨hzL hp, hgreedy.1.2⟩, fun w hw => hgreedy.2 w ⟨hLK hw.1,hw.2⟩⟩
        exact congrArg (x+·) hy
      · intro he
        have he' : y = z := add_left_cancel he
        change G ∪ ball x ‖z‖ ⊆ F ∪ ball x ‖y‖ ∧ F ∪ ball x ‖y‖ ⊆ (G ∪ ball x ‖z‖) ∪ P
        rw [he']
        exact ⟨union_subset_union_left _ hsub, fun w hw => hw.elim
          (fun h => (hold h).elim (fun hG => Or.inl (Or.inl hG)) Or.inr)
          (fun h => Or.inl (Or.inr h))⟩
    · have hU : cutoffStep a (x,F) q θ = (x+a • θ.1, ∅) := by
        simp only [cutoffStep, ← show L = cutoffCandidates a x F q from rfl, if_neg hL]
      rw [hU]
      exact ⟨fun hp => False.elim (hL ⟨z,hzL hp⟩),
        fun he => False.elim (hno ((add_left_cancel he : a • θ.1 = z) ▸ hz.1))⟩
  · have hL : ¬L.1.Nonempty := fun h => hK (h.mono hLK)
    simp only [cutoffStep, ← show K = cutoffCandidates a x G q from rfl,
      ← show L = cutoffCandidates a x F q from rfl, if_neg hK, if_neg hL, empty_subset,
      implies_true, and_self]

/-- If the two walks first disagree after the early horizon, the landing of
the fresh walk on that query lies in the initially active history. -/
theorem cutoff_first_difference {d : ℕ} (a : ℝ) (s : Space d × Set (Space d))
    (q : ℕ → Configuration d) (θ : ℕ → sphere (0 : Space d) 1)
    (hno : ∀ i, a • (θ i).1 ∉ (q i).1) (m k : ℕ) :
    let U := cutoffRun a s q θ
    let V := cutoffRun a (s.1,∅) q θ
    (∃ i < m, (U (i+1)).1 - (U i).1 ≠ (V (i+1)).1 - (V i).1) →
      (∃ i < k, (U (i+1)).1 - (U i).1 ≠ (V (i+1)).1 - (V i).1) ∨
      ∃ j ∈ Finset.Ioc k m, (V j).1 ∈ s.2 := by
  intro U V hdiff
  obtain ⟨i,him,hbad⟩ := hdiff
  let D (l : ℕ) := (U (l+1)).1 - (U l).1 ≠ (V (l+1)).1 - (V l).1
  have hex : ∃ l, D l := ⟨i,hbad⟩
  let j := Nat.find hex
  by_cases hjk : j < k
  · exact Or.inl ⟨j,hjk,Nat.find_spec hex⟩
  have hp (l : ℕ) (hl : l ≤ j) : (U l).1 = (V l).1 ∧ (V l).2 ⊆ (U l).2 ∧ (U l).2 ⊆ (V l).2 ∪ s.2 := by
    induction l with
    | zero => exact ⟨rfl,empty_subset _,subset_union_right⟩
    | succ l ih =>
      obtain ⟨he,hsub,hold⟩ := ih (by omega)
      have hinc := not_ne_iff.mp (show ¬D l from Nat.find_min hex (by omega))
      rw [he] at hinc
      have he' := sub_left_inj.mp hinc
      have hstate : U l = ((V l).1,(U l).2) := Prod.ext he rfl
      have hquery := compare_cutoff_query a (V l).1 hsub hold (q l) (θ l) (hno l)
      have hnext : (cutoffStep a ((V l).1,(U l).2) (q l) (θ l)).1 =
          (cutoffStep a ((V l).1,(V l).2) (q l) (θ l)).1 := by
        rw [← hstate, Prod.eta]; exact he'
      have hsets := hquery.2 hnext
      rw [← hstate, Prod.eta] at hsets
      exact ⟨he',hsets⟩
  obtain ⟨he,hsub,hold⟩ := hp j le_rfl
  refine Or.inr ⟨j+1, Finset.mem_Ioc.mpr ⟨by omega,Nat.succ_le_of_lt ((Nat.find_min' hex hbad).trans_lt him)⟩, ?_⟩
  by_contra hnot
  have hstate : U j = ((V j).1,(U j).2) := Prod.ext he rfl
  have hnext := (compare_cutoff_query a (V j).1 hsub hold (q j) (θ j) (hno j)).1 hnot
  rw [← hstate, Prod.eta] at hnext
  exact Nat.find_spec hex (show (U (j+1)).1 - (U j).1 = (V (j+1)).1 - (V j).1 from congrArg₂ (·-·) hnext he)

/-- A Poisson proposal contains no point at the fixed fallback radius,
simultaneously at all query indices. Thus equal increments determine matching
success/reset decisions for the two coupled walks. -/
theorem cutoff_fallback_not_atom {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config) :
    ∀ᵐ w ∂cutoffInnovationLaw hd μ, ∀ j : ℕ, a • (w j).2.1 ∉ (config (w j).1).1 := by
  let := uniformDirection_probability hd
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let E : PoissonWindow d := ⟨sphere (0 : Space d) a, isClosed_sphere.measurableSet, isBounded_sphere⟩
  have hv := hp.nonvoid_probability_le_volume E
  have hz : volume E.1 = 0 := Measure.addHaar_sphere volume _ _
  have hdisj : ∀ᵐ ω ∂μ, Disjoint (config ω).1 E.1 := (ae_iff.mpr (le_zero_iff.mp (hv.trans_eq hz)))
  have hpair : ∀ᵐ p ∂μ.prod (uniformDirection d), Disjoint (config p.1).1 E.1 :=
    Measure.quasiMeasurePreserving_fst.ae hdisj
  apply ae_all_iff.mpr
  intro j
  filter_upwards [(measurePreserving_eval_infinitePi (fun _ : ℕ => μ.prod (uniformDirection d)) j).quasiMeasurePreserving.ae hpair] with w hw
  exact fun h => Set.disjoint_left.mp hw h (by simp [E, norm_smul, abs_of_nonneg ha])

end Capacity.Paper62
