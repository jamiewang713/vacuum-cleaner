import Paper62.ProtectedTerminalPolicy
import Paper62.ProtectedConditionalQuery

/-! Realizing an optimized last action as a controller on the same
original Poisson cloud, after a prescribed local policy prefix. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {D : Set (Space d)} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

theorem action_admissible (π : ProtectedPolicy d D E) (n : ℕ) (p : E × QueryHistory d n) :
    (p.2,π.action n p) ∈ admissibleQueryAction D n := by
  cases n with
  | zero => exact ⟨(π.action 0 p).2.2,π.exterior_cutoff 0 p⟩
  | succ n => exact ⟨π.next_center n p,(π.action (n+1) p).2.2,π.exterior_cutoff _ p⟩

def replaceAction (π : ProtectedPolicy d D E) (n : ℕ) (a : QueryHistory d n → Space d × ℝ≥0)
    (ma : Measurable a) (ha : ∀ h, (h,a h) ∈ admissibleQueryAction D n) : ProtectedPolicy d D E where
  action := Function.update π.action n (a ∘ Prod.snd)
  measurable_action k := by
    by_cases hk : k = n
    · subst k
      simpa only [Function.update_self] using ma.comp measurable_snd
    · simpa only [Function.update_of_ne hk] using π.measurable_action k
  exterior_cutoff k p := by
    by_cases hk : k = n
    · subst k
      rw [Function.update_self]
      cases n with
      | zero => exact (ha p.2).2
      | succ n => exact (ha p.2).2.2
    · simpa only [Function.update_of_ne hk] using π.exterior_cutoff k p
  next_center k p := by
    by_cases hk : k+1 = n
    · subst n
      rw [Function.update_self]
      exact (ha p.2).1
    · simpa only [Function.update_of_ne hk] using π.next_center k p

theorem replaceAction_history (π : ProtectedPolicy d D E) (n : ℕ) (a : QueryHistory d n → Space d × ℝ≥0)
    (ma : Measurable a) (ha : ∀ h, (h,a h) ∈ admissibleQueryAction D n)
    (e : E) (q : Configuration d) {k : ℕ} (hk : k ≤ n) :
    (π.replaceAction n a ma ha).history e q k = π.history e q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [history,history,ih (by omega)]
    simp only [observe,replaceAction,Function.update_of_ne (show k ≠ n by omega)]

variable {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem terminal_event_probability (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) {B : Set (QueryHistory d (n+1))} (hB : MeasurableSet B) :
    let H (p : E × Ω) := π.history p.1 (cfg p.2) n
    (ν.prod μ).real {p : E × Ω | π.history p.1 (cfg p.2) (n+1) ∈ B} =
      ∫ p : E × Ω, terminalQueryReward μ cfg D B (H p,π.action n (p.1,H p)) ∂ν.prod μ := by
  intro H
  let := hp.isProbabilityMeasure
  let Z := E × QueryHistory d n
  let S (p : E × Ω) : Z := (p.1,H p)
  let R (s : Z) := terminalQueryReward μ cfg D B (s.2,π.action n s)
  let M := ν.prod μ
  have mS : Measurable S := measurable_fst.prodMk
    ((π.measurable_history hD n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  have mR : Measurable R := (measurable_terminalQueryReward hp hc hD hB).comp
    (measurable_snd.prodMk (π.measurable_action n))
  let Y (p : Z × QueryOutcome d) : QueryHistory d (n+1) := Fin.snoc p.1.2
    (queryRecord (π.action n p.1).1 (π.action n p.1).2 p.2)
  have ma : Measurable (fun p : Z × QueryOutcome d => π.action n p.1) := (π.measurable_action n).comp measurable_fst
  have mY : Measurable Y := measurable_snoc_history measurable_fst.snd
    (ProtectedQuery.measurable_record ma.fst ma.snd measurable_snd)
  have he := π.next_query_event_integral hp hc hD hb ν n (hB.preimage mY)
  change M.real {p : E × Ω | π.history p.1 (cfg p.2) (n+1) ∈ B} = ∫ p, R (S p) ∂M
  have hn : 0 ≤ᵐ[M.map S] R := Filter.Eventually.of_forall fun _ => measureReal_nonneg
  rw [← integral_map mS.aemeasurable mR.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := R) hn mR.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply he.trans
  apply lintegral_congr
  intro s
  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

/-- Fix a local controller through time n. A new controller on the same
seed and cloud, with identical prefixes, comes within ε of every
admissible last action, even if the competitor uses the full seed. -/
theorem nearOptimal_terminal_extension (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : IsOpen D) (hb : Bornology.IsBounded D) (he : Dᶜ.Nonempty)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) {B : Set (QueryHistory d (n+1))} (hB : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ProtectedPolicy d D E, (∀ e q k, k ≤ n → τ.history e q k = π.history e q k) ∧
      ∀ σ : ProtectedPolicy d D E, (∀ e q, σ.history e q n = π.history e q n) →
        (ν.prod μ).real {p : E × Ω | σ.history p.1 (cfg p.2) (n+1) ∈ B} ≤
          (ν.prod μ).real {p : E × Ω | τ.history p.1 (cfg p.2) (n+1) ∈ B} + ε := by
  let := hp.isProbabilityMeasure
  let M := ν.prod μ
  let H (p : E × Ω) := π.history p.1 (cfg p.2) n
  let R := terminalQueryReward μ cfg D B
  let G := admissibleQueryAction D n
  have mH : Measurable H := (π.measurable_history hD.measurableSet n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd))
  obtain ⟨a,ma,ha,hval⟩ := protected_terminal_policy hp hc hD he hB (M.map H) hε
  let τ := π.replaceAction n a ma ha
  have hτ (e : E) (q : Configuration d) {k : ℕ} (hk : k ≤ n) : τ.history e q k = π.history e q k :=
    π.replaceAction_history n a ma ha e q hk
  refine ⟨τ,fun e q _ hk => hτ e q hk,?_⟩
  intro σ hσ
  let f (p : E × Ω) := R (H p,σ.action n (p.1,H p))
  let g (p : E × Ω) := R (H p,a (H p))
  have mr : Measurable R := measurable_terminalQueryReward hp hc hD.measurableSet hB
  have mf : Measurable f := mr.comp (mH.prodMk ((σ.measurable_action n).comp (measurable_fst.prodMk mH)))
  have mg : Measurable g := mr.comp (mH.prodMk (ma.comp mH))
  have hi {u : E × Ω → ℝ} (mu : Measurable u) (hu : ∀ p, 0 ≤ u p ∧ u p ≤ 1) : Integrable u M :=
    (integrable_const (1:ℝ)).mono' mu.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hu p).1]; exact (hu p).2)
  have hfi := hi mf (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have hgi := hi mg (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have hcmp : f ≤ᵐ[M] fun p => g p + ε := by
    filter_upwards [ae_of_ae_map mH.aemeasurable hval] with p hp'
    have hbd : BddAbove ((fun y => R (H p,y)) '' {y | (H p,y) ∈ G}) :=
      ⟨1,by rintro _ ⟨_,_,rfl⟩; exact measureReal_le_one⟩
    apply le_trans _ hp'.le
    exact le_csSup hbd ⟨_,σ.action_admissible n (p.1,H p),rfl⟩
  have hh := integral_mono_ae hfi (hgi.add (integrable_const ε)) hcmp
  change (∫ p, f p ∂M) ≤ ∫ p, g p + ε ∂M at hh
  rw [integral_add hgi (integrable_const ε),integral_const,probReal_univ,one_smul] at hh
  rw [σ.terminal_event_probability hp hc hD.measurableSet hb ν n hB,
    τ.terminal_event_probability hp hc hD.measurableSet hb ν n hB]
  have ht (e : E) (q : Configuration d) : τ.history e q n = π.history e q n := hτ e q le_rfl
  have htA (s : E × QueryHistory d n) : τ.action n s = a s.2 := by simp [τ,replaceAction]
  simp only [hσ,ht,htA]
  exact hh

end Capacity.Paper62.ProtectedPolicy
