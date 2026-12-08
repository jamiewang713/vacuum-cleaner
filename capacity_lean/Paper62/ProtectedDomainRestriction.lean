import Paper62.ProtectedEventualProduct
import Paper62.EscapeTrialRecords
import Capacity.PoissonNullSets

/-! Removing a null interface from a protected play preserves the entire history.
The parent strategy uses the same actions on the smaller open domain. -/
noncomputable section
open MeasureTheory Set Metric
namespace Capacity.Paper62.ProtectedPolicy
variable {d : ℕ} {D V : Set (Space d)} {E : Type*} [MeasurableSpace E]

def restrictDomain (π : ProtectedPolicy d D E) (sub : V⊆D) : ProtectedPolicy d V E where
  action := π.action
  measurable_action := π.measurable_action
  exterior_cutoff := fun n p h => by
    obtain ⟨w,out,dist⟩ := π.exterior_cutoff n p (sub h)
    exact ⟨w,fun hv => out (sub hv),dist⟩
  next_center := fun n p => by
    have next := π.next_center n p
    cases h : (p.2 (Fin.last n)).discovery with
    | none =>
      simp only [ProtectedQuery.NextCenter,h] at next ⊢
      exact fun hv => next (sub hv)
    | some w => simpa only [ProtectedQuery.NextCenter,h] using next

theorem restrictDomain_history (π : ProtectedPolicy d D E) (sub : V⊆D) (e : E) (q : Configuration d)
    (avoids : Disjoint q.1 (D \ V)) (n : ℕ) :
    (π.restrictDomain sub).history e q n=π.history e q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := π.history e q n
    let a := π.action n (e,h)
    have sets : q.1 ∩ (unseenRegion V h ∩ closedBall a.1 a.2)=q.1 ∩ (unseenRegion D h ∩ closedBall a.1 a.2) := by
      ext x
      constructor
      · rintro ⟨pt,⟨v,fresh⟩,hx⟩
        exact ⟨pt,⟨sub v,fresh⟩,hx⟩
      · rintro ⟨pt,⟨v,fresh⟩,hx⟩
        exact ⟨pt,⟨Classical.byContradiction fun neg => disjoint_left.mp avoids pt ⟨v,neg⟩,fresh⟩,hx⟩
    simp only [history,ih]
    change (Fin.snoc h (queryRecord a.1 a.2 (protectedSearch (unseenRegion V h) a.1 a.2 q)) : QueryHistory d (n+1)) =
      Fin.snoc h (queryRecord a.1 a.2 (protectedSearch (unseenRegion D h) a.1 a.2 q))
    have search : protectedSearch (unseenRegion V h) a.1 a.2 q=protectedSearch (unseenRegion D h) a.1 a.2 q := by
      unfold protectedSearch
      rw [sets]
    rw [search]

theorem ae_restrictDomain_history {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (π : ProtectedPolicy d D E) (sub : V⊆D)
    (meas : MeasurableSet (D \ V)) (null : volume (D \ V)=0) :
    ∀ᵐ z ∂μ, ∀ e n, (π.restrictDomain sub).history e (cfg z) n=π.history e (cfg z) n := by
  filter_upwards [hp.disjoint_null_set_ae meas null] with z hz
  exact fun e n => π.restrictDomain_history sub e (cfg z) hz n

end Capacity.Paper62.ProtectedPolicy

