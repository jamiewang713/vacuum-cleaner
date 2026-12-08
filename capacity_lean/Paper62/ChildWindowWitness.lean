import Paper62.FreeCoreWindow

/-! Finite witnesses for the bad-child event in Proposition 7.1. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

private def failedStart (o : Space d) (r s₀ δ : ℝ) (u L : ℕ) (t : ℕ → ProtectedQuery d) : Prop :=
  (t u).center∈ball o r ∧ (∀ k<u+L, protectedCount t k (ball o r)<⌈r^2*(Real.log r)^3⌉₊) ∧
    ¬relaxationWindow o r s₀ δ t u L

private theorem same_count {t v : ℕ → ProtectedQuery d} {n : ℕ} (eq : ∀ k<n, t k=v k) (B : Set (Space d)) :
    protectedCount t n B=protectedCount v n B := by
  unfold protectedCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro k hk
  rw [eq k (Finset.mem_range.mp hk)]

theorem protectedMass_congr_queries {t v : ℕ → ProtectedQuery d} {n : ℕ} (eq : ∀ k<n, t k=v k) (D B : Set (Space d)) :
    protectedMass D t n B=protectedMass D v n B := by
  have hist : protectedHistory D t n=protectedHistory D v n := by
    unfold protectedHistory
    apply iUnion_congr; intro i
    apply iUnion_congr; intro hi
    rw [eq i (Finset.mem_range.mp hi)]
  simp only [protectedMass,hist,same_count eq]

private theorem same_failedStart {t v : ℕ → ProtectedQuery d} (o : Space d) (r s₀ δ : ℝ) (u L : ℕ)
    (pos : 0<L) (eq : ∀ k<u+L, t k=v k) : failedStart o r s₀ δ u L t ↔ failedStart o r s₀ δ u L v := by
  have small (j : ℕ) (hj : j<L) := eq (u+j) (by omega)
  have mass (j : ℕ) (hj : j<L) := protectedMass_congr_queries (n:=u+j+1) (fun k hk => eq k (by omega))
  have count (k : ℕ) (hk : k<u+L) := same_count (n:=k) (fun j hj => eq j (by omega))
  have quota : ((Finset.range L).filter fun j => ∃ w, (t (u+j)).discovery=some w ∧
      ∀ s ∈ Icc s₀ r, protectedMass (ball o (4*r)) t (u+j+1) (ball w s)≤ENNReal.ofReal (s^6)) =
    ((Finset.range L).filter fun j => ∃ w, (v (u+j)).discovery=some w ∧
      ∀ s ∈ Icc s₀ r, protectedMass (ball o (4*r)) v (u+j+1) (ball w s)≤ENNReal.ofReal (s^6)) := by
    apply Finset.filter_congr
    intro j hj
    simp only [small j (Finset.mem_range.mp hj),mass j (Finset.mem_range.mp hj)]
  simp only [failedStart,relaxationWindow,eq u (by omega),quota]
  apply and_congr_right; intro _
  apply and_congr
  · exact forall_congr' fun k => forall_congr' fun hk => by rw [count k hk]
  · apply not_congr
    apply and_congr_left; intro _
    exact forall_congr' fun j => forall_congr' fun hj => by rw [small j hj]

def queryHistoryTrace {n : ℕ} (h : QueryHistory d n) (j : ℕ) : ProtectedQuery d :=
  if hj : j<n then h ⟨j,hj⟩ else ⟨0,0,none⟩

theorem measurable_queryHistoryTrace (n : ℕ) : Measurable (queryHistoryTrace (d:=d) (n:=n)) := by
  apply measurable_pi_lambda; intro j
  by_cases h : j<n
  · simpa only [queryHistoryTrace,dif_pos h] using measurable_pi_apply (X:=fun _ : Fin n => ProtectedQuery d) ⟨j,h⟩
  · simp only [queryHistoryTrace,dif_neg h]; exact measurable_const

/-- Failure is witnessed by a whole window within the observed prefix. -/
def failedChildWitness (o : Space d) (r s₀ δ : ℝ) (L n : ℕ) : Set (QueryHistory d n) :=
  {h | ∃ u, u+L≤n ∧ failedStart o r s₀ δ u L (queryHistoryTrace h)}

theorem measurableSet_failedChildWitness (o : Space d) (r s₀ δ : ℝ) (L n : ℕ) :
    MeasurableSet (failedChildWitness o r s₀ δ L n) := by
  have extm := measurable_queryHistoryTrace (d:=d) n
  simp only [failedChildWitness,ofPred_exists,ofPred_and]
  apply MeasurableSet.iUnion; intro u
  refine (MeasurableSet.const _).inter ?_
  change MeasurableSet (queryHistoryTrace ⁻¹' {t | failedStart o r s₀ δ u L t})
  apply MeasurableSet.preimage _ extm
  simp only [failedStart,ofPred_and,ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_ball.preimage (ProtectedQuery.measurable_center.comp (measurable_pi_apply u))
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_protectedCount_ball measurable_id k (measurable_const (a:=o)) r) measurable_const
  · exact (measurableSet_relaxationWindow o r s₀ δ u L).compl

theorem failedChildWitness_iff (o : Space d) (r s₀ δ : ℝ) {L : ℕ} (pos : 0<L) (n : ℕ)
    (tr : ℕ → ProtectedQuery d) : (fun i : Fin n => tr i)∈failedChildWitness o r s₀ δ L n ↔
    ∃ u, u+L≤n ∧ (tr u).center∈ball o r ∧
      (∀ k<u+L, protectedCount tr k (ball o r)<⌈r^2*(Real.log r)^3⌉₊) ∧ ¬relaxationWindow o r s₀ δ tr u L := by
  apply exists_congr; intro u
  apply and_congr_right; intro hu
  apply same_failedStart o r s₀ δ u L pos
  intro k hk
  simp only [queryHistoryTrace,dif_pos (by omega : k<n)]

end Capacity.Paper62

