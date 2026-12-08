import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Measurable selection for a prescribed distribution of local
histories. A continuous parametrization by Baire space lets us choose
one digit at a time from measurable covers of the prefix images. -/

noncomputable section
open MeasureTheory Set Filter PiNat
open scoped Classical

namespace Capacity.Paper62

private theorem cover_inside_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A B : Set X} (hB : MeasurableSet B) (h : A ⊆ B) :
    ∀ᵐ x ∂μ, x ∈ toMeasurable μ A → x ∈ B := by
  have hz : μ (toMeasurable μ A ∩ Bᶜ) = 0 := by
    rw [Measure.measure_toMeasurable_inter hB.compl (measure_ne_top μ A),
      (show Disjoint A Bᶜ from Set.disjoint_left.mpr fun x hx hin => hin (h hx)).inter_eq,measure_empty]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx hA
  exact of_not_not fun hn => hx ⟨hA,hn⟩

private theorem identify_from_prefixes {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) (b : ℕ → ℕ) {x : X}
    (h : ∀ n, x ∈ closure (f '' cylinder b n)) : f b = x := by
  by_contra hn
  obtain ⟨v,u,hv,hu,hfv,hxu,hd⟩ := t2_separation hn
  obtain ⟨_,⟨a,n,rfl⟩,hab,hsub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open (show b ∈ f ⁻¹' v from hfv) (hv.preimage hf)
  have hs : f '' cylinder b n ⊆ v := by
    rw [mem_cylinder_iff_eq.mp hab]
    exact image_subset_iff.mpr hsub
  exact Set.disjoint_left.mp (hd.symm.closure_right hu) hxu (closure_mono hs (h n))

private theorem measurable_prefix_branch {X : Type*} [MeasurableSpace X]
    (H : List ℕ → Set X) (mH : ∀ s, MeasurableSet (H s)) :
    ∃ g : X → ℕ → ℕ, Measurable g ∧ ∀ x, x ∈ H [] →
      (∀ s, x ∈ H s → x ∈ ⋃ j, H (j :: s)) → ∀ n, x ∈ H (res (g x) n) := by
  let P (s : List ℕ) (x : X) (k : ℕ) := x ∈ H (k :: s) ∨ (k = 0 ∧ x ∉ ⋃ j, H (j :: s))
  have ex (s : List ℕ) (x : X) : ∃ k, P s x k := by
    by_cases h : x ∈ ⋃ j, H (j :: s)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact ⟨k,Or.inl hk⟩
    · exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  let pick (s : List ℕ) (x : X) := Nat.find (ex s x)
  have mPick (s : List ℕ) : Measurable (pick s) := by
    apply measurable_find
    intro k
    by_cases hk : k = 0
    · convert (mH (0 :: s)).union (MeasurableSet.iUnion fun j => mH (j :: s)).compl using 1
      ext x
      simp [P,hk]
    · convert mH (k :: s) using 1
      ext x
      simp [P,hk]
  have pick_mem (s : List ℕ) (x : X) (h : x ∈ ⋃ j, H (j :: s)) : x ∈ H (pick s x :: s) :=
    (Nat.find_spec (ex s x)).resolve_right (fun hn => hn.2 h)
  let : MeasurableSpace (List ℕ) := ⊤
  let : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ => trivial⟩
  have mp : Measurable (fun p : X × List ℕ => pick p.2 p.1) := measurable_from_prod_countable_left mPick
  let pref : ℕ → X → List ℕ := Nat.rec (fun _ => []) (fun _ v x => pick (v x) x :: v x)
  have mpref (n : ℕ) : Measurable (pref n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (measurable_of_countable (fun p : ℕ × List ℕ => p.1 :: p.2)).comp
        ((mp.comp (measurable_id.prodMk ih)).prodMk ih)
  let g (x : X) (n : ℕ) := pick (pref n x) x
  have hg (x : X) (n : ℕ) : res (g x) n = pref n x := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons (g x n)) ih
  refine ⟨g,measurable_pi_lambda _ (fun n => mp.comp (measurable_id.prodMk (mpref n))),?_⟩
  intro x hxroot hxstep
  have good (n : ℕ) : x ∈ H (pref n x) := by
    induction n with
    | zero => exact hxroot
    | succ n ih => exact pick_mem (pref n x) x (hxstep _ ih)
  exact fun n => hg x n ▸ good n

/-- A measurable right inverse on the image of a continuous map from
Baire space, up to a null set for the specified finite measure. The
conclusion covers the measurable hull of the image as well. -/
theorem measurable_lift_baire {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : (ℕ → ℕ) → X) (hf : Continuous f) :
    ∃ g : X → ℕ → ℕ, Measurable g ∧ ∀ᵐ x ∂μ, x ∈ toMeasurable μ (range f) → f (g x) = x := by
  let S (s : List ℕ) := f '' {b | res b s.length = s}
  let H (s : List ℕ) := toMeasurable μ (S s) ∩ closure (S s)
  have mH (s : List ℕ) : MeasurableSet (H s) := (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  have sh (s : List ℕ) : S s ⊆ H s := subset_inter (subset_toMeasurable _ _) subset_closure
  have cover (s : List ℕ) : S s ⊆ ⋃ k, H (k :: s) := by
    rintro _ ⟨b,hb,rfl⟩
    exact mem_iUnion.mpr ⟨b s.length,sh _ ⟨b,congrArg (List.cons (b s.length)) hb,rfl⟩⟩
  obtain ⟨g,mg,hg⟩ := measurable_prefix_branch H mH
  refine ⟨g,mg,?_⟩
  have hroot : S [] = range f := by simp [S]
  have step (s : List ℕ) : ∀ᵐ x ∂μ, x ∈ H s → x ∈ ⋃ j, H (j :: s) :=
    (cover_inside_ae μ (MeasurableSet.iUnion fun j => mH (j :: s)) (cover s)).mono
      (fun _ h hx => h hx.1)
  have hsub : range f ⊆ H [] := hroot ▸ sh []
  have root := cover_inside_ae μ (mH []) hsub
  filter_upwards [root,ae_all_iff.mpr step] with x hxroot hxstep hx
  apply identify_from_prefixes hf
  intro n
  have hn := (hg x (hxroot hx) hxstep n).2
  simpa only [S,res_length,cylinder_eq_res] using hn

/-- For a given law of histories, a Borel policy can choose an action
in each nonempty section of an analytic relation, almost everywhere. -/
theorem measurable_select_analytic {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty Y] (μ : Measure X) [IsFiniteMeasure μ] {R : Set (X × Y)}
    (hR : AnalyticSet R) :
    ∃ a : X → Y, Measurable a ∧ ∀ᵐ x ∂μ, (∃ y, (x,y) ∈ R) → (x,a x) ∈ R := by
  rw [AnalyticSet] at hR
  rcases hR with rfl | ⟨f,hf,rfl⟩
  · exact ⟨fun _ => Classical.arbitrary Y,measurable_const,by simp⟩
  · obtain ⟨g,mg,hg⟩ := measurable_lift_baire μ (Prod.fst ∘ f) hf.fst
    refine ⟨Prod.snd ∘ f ∘ g,hf.snd.measurable.comp mg,?_⟩
    filter_upwards [hg] with x hx h
    obtain ⟨y,t,ht⟩ := h
    have hfst := hx (subset_toMeasurable μ _ ⟨t,congrArg Prod.fst ht⟩)
    exact ⟨g x,Prod.ext hfst rfl⟩

end Capacity.Paper62
