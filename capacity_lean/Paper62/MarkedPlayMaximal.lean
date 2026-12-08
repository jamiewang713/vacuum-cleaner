import Paper62.MarkedPlayExponential
import Capacity.MultiplicativeMaximal

/-! Ville's inequality for the accumulated marked count and new volume
at all completed query indices of the original play. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {cfg : Ω → Configuration d} {D : Set (Space d)}

def observedPast (π : ProtectedPolicy d D E) (cfg : Ω → Configuration d) (n : ℕ) (v : E × Ω) :=
  (v.1,π.history v.1 (cfg v.2) n)

theorem measurable_observedPast (π : ProtectedPolicy d D E) (hc : Measurable cfg)
    (hD : MeasurableSet D) (n : ℕ) : Measurable (π.observedPast cfg n) :=
  measurable_fst.prodMk ((π.measurable_history hD n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))

def playFiltration (π : ProtectedPolicy d D E) (hc : Measurable cfg) (hD : MeasurableSet D) :
    Filtration ℕ (inferInstance : MeasurableSpace (E × Ω)) where
  seq n := MeasurableSpace.comap (π.observedPast cfg n) inferInstance
  le' n := (π.measurable_observedPast hc hD n).comap_le
  mono' := by
    apply monotone_nat_of_le_succ
    intro n
    let past (s : E × QueryHistory d (n+1)) := (s.1,Fin.init s.2)
    have mp : Measurable past := measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i.castSucc).comp measurable_snd)
    apply MeasurableSpace.comap_le_comap_of_eq_comp past mp
    funext v
    simp [past,observedPast,history,Fin.init_snoc]

/-- The all-horizon bound with the two manuscript signs obtained by
choosing θ = -1 and θ = 1. It applies to any measurable spatial mark,
including a mark truncated at a radius prescribed by the observed past. -/
theorem marked_play_maximal (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] {mark : QueryMark d E}
    (hm : ∀ n, MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1})
    (θ u : ℝ) :
    let T (n : ℕ) (v : E × Ω) := markedTotals D mark n (π.observedPast cfg n v)
    (ν.prod μ) {v | ∃ n, u ≤ (1-Real.exp θ)*(T n v).1 + θ*(T n v).2} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  intro T
  let := hp.isProbabilityMeasure
  let S := π.observedPast cfg
  let f := π.playFiltration hc hD
  let inc (n : ℕ) (v : E × Ω) := markedIncrement D mark (S n v) (π.observe n v.1 (S n v).2 (cfg v.2))
  let F (n : ℕ) (v : E × Ω) := countExponential θ (inc n v).1 (inc n v).2
  have ms (n : ℕ) : Measurable[f n] (S n) := comap_measurable _
  have mF (n : ℕ) : Measurable[f (n+1)] (F n) := by
    have mp := (ms n).mono (f.mono (Nat.le_succ n)) le_rfl
    have mq : Measurable[f (n+1)] (fun v : E × Ω => (S (n+1) v).2 (Fin.last n)) :=
      (measurable_pi_apply _).comp (ms _).snd
    have mi := (measurable_markedIncrement (mark := mark) hD (hm n)).comp (mp.prodMk mq)
    have he (v : E × Ω) : (S (n+1) v).2 (Fin.last n) = π.observe n v.1 (S n v).2 (cfg v.2) := by
      simp only [S,observedPast,history,Fin.snoc_last]
    have mg := @measurable_countExponential (E × Ω) (f (n+1)) θ _ mi.fst _ mi.snd
    simpa only [Function.comp_def,he] using mg
  have hint (n : ℕ) (B : Set (E × Ω)) (mB : MeasurableSet[f n] B) :
      ∫⁻ v in B, F n v ∂ν.prod μ ≤ (ν.prod μ) B := by
    obtain ⟨C,mC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp mB
    have h := π.marked_exponential_step (mark := mark) hp hc hd hD hb ν n (hm n) θ
      (C.indicator fun _ => 1) (measurable_const.indicator mC)
    let B := S n ⁻¹' C
    have mb : MeasurableSet B := mC.preimage (π.measurable_observedPast hc hD n)
    change (∫⁻ v, C.indicator (fun _ => 1) (S n v) * F n v ∂ν.prod μ) =
      ∫⁻ v, C.indicator (fun _ => 1) (S n v) ∂ν.prod μ at h
    have he (v : E × Ω) : C.indicator (fun _ => (1:ℝ≥0∞)) (S n v) * F n v = B.indicator (F n) v := by
      by_cases hv : S n v ∈ C <;> simp [B,hv]
    simp_rw [he] at h
    change (∫⁻ v, B.indicator (F n) v ∂ν.prod μ) = ∫⁻ v, B.indicator (fun _ => 1) v ∂ν.prod μ at h
    rw [lintegral_indicator mb,lintegral_indicator_const mb,one_mul] at h
    exact h.le
  have prod_eq (v : E × Ω) (n : ℕ) : factorProduct F n v = countExponential θ (T n v).1 (T n v).2 := by
    induction n with
    | zero => simp [T,markedTotals,countExponential,factorProduct]
    | succ n ih =>
      rw [factorProduct,ih]
      change _ = countExponential θ (markedTotals D mark _ (v.1,Fin.snoc _ _)).1 (markedTotals D mark _ (v.1,Fin.snoc _ _)).2
      rw [markedTotals_snoc]
      exact (countExponential_add ..).symm
  apply le_trans (measure_mono (t := {v | ∃ n, ENNReal.ofReal (Real.exp u) ≤ factorProduct F n v}) ?_)
  · apply (factorProduct_maximal_bound (ν.prod μ) f F mF hint (by positivity) ENNReal.ofReal_ne_top).trans_eq
    rw [Real.exp_neg,ENNReal.ofReal_inv_of_pos (Real.exp_pos _),one_div]
  · rintro v ⟨n,hn⟩
    exact ⟨n,prod_eq v n ▸ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hn)⟩

end Capacity.Paper62.ProtectedPolicy
