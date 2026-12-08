import Paper62.ContinuationSelection
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Optimization of continuation payoffs whose strict upper level
sets on the admissible action graph are analytic. For every finite law
of histories a Borel policy attains the supremum within any positive
error almost everywhere and is admissible at every history. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical

namespace Capacity.Paper62

theorem nullMeasurableSet_analytic {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : AnalyticSet A) : NullMeasurableSet A μ := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f,hf,rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  · obtain ⟨g,_,hg⟩ := measurable_lift_baire μ f hf
    refine ⟨toMeasurable μ (range f),measurableSet_toMeasurable ..,?_⟩
    filter_upwards [hg] with x hx
    exact propext ⟨fun h => subset_toMeasurable μ _ h,fun h => ⟨g x,hx h⟩⟩

theorem analytic_inter {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X}
    (ha : AnalyticSet A) (hb : AnalyticSet B) : AnalyticSet (A ∩ B) := by
  have h (i : Bool) : AnalyticSet (if i then B else A) := by cases i <;> assumption
  have he : (⋂ i : Bool, if i then B else A) = A ∩ B := by
    ext x
    constructor
    · intro hx
      exact ⟨mem_iInter.mp hx false,mem_iInter.mp hx true⟩
    · intro hx
      exact mem_iInter.mpr fun i => by cases i; exact hx.1; exact hx.2
  rw [← he]
  exact AnalyticSet.iInter h

/-- The local value before an admissible action is chosen. -/
def continuationValue {X Y : Type*} (G : Set (X × Y)) (g : X × Y → ℝ) (x : X) : ℝ :=
  sSup ((fun y => g (x,y)) '' {y | (x,y) ∈ G})

private theorem value_gt_iff {X Y : Type*} {G : Set (X × Y)} {g : X × Y → ℝ}
    (hb : ∀ z ∈ G, g z ≤ 1) {x : X} (hn : ∃ y, (x,y) ∈ G) (t : ℝ) :
    t < continuationValue G g x ↔ ∃ y, (x,y) ∈ G ∧ t < g (x,y) := by
  obtain ⟨y,hy⟩ := hn
  have hbounded : BddAbove ((fun y => g (x,y)) '' {y | (x,y) ∈ G}) :=
    ⟨1,by rintro _ ⟨z,hz,rfl⟩; exact hb _ hz⟩
  rw [continuationValue,lt_csSup_iff hbounded ⟨g (x,y),y,hy,rfl⟩]
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,ht⟩
    exact ⟨z,hz,ht⟩
  · rintro ⟨z,hz,ht⟩
    exact ⟨_,⟨z,hz,rfl⟩,ht⟩

theorem continuationValue_analytic_superlevel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : Set (X × Y)} {g : X × Y → ℝ} (hb : ∀ z ∈ G, g z ≤ 1) (hn : ∀ x, ∃ y, (x,y) ∈ G)
    (h : ∀ t : ℝ, AnalyticSet {z | z ∈ G ∧ t < g z}) (t : ℝ) :
    AnalyticSet {x | t < continuationValue G g x} := by
  have he : {x | t < continuationValue G g x} = Prod.fst '' {z | z ∈ G ∧ t < g z} := by
    ext x
    change t < continuationValue G g x ↔ _
    rw [value_gt_iff hb (hn x)]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨(x,y),hy,rfl⟩
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact ⟨y,hy⟩
  rw [he]
  exact (h t).image_of_continuous continuous_fst

/-- Near-optimal selection for each prescribed law of histories.
The fallback is any admissible Borel action and ensures that the
selected policy remains admissible even on exceptional histories. -/
theorem measurable_nearOptimal_continuation {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty Y] (μ : Measure X) [IsFiniteMeasure μ]
    {G : Set (X × Y)} (hG : MeasurableSet G) {g : X × Y → ℝ} (hb : ∀ z ∈ G, g z ≤ 1)
    (h : ∀ t : ℝ, AnalyticSet {z | z ∈ G ∧ t < g z}) (base : X → Y) (mb : Measurable base)
    (hg : ∀ x, (x,base x) ∈ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : X → Y, Measurable a ∧ (∀ x, (x,a x) ∈ G) ∧
      ∀ᵐ x ∂μ, continuationValue G g x < g (x,a x) + ε := by
  let V := continuationValue G g
  have hn (x : X) : ∃ y, (x,y) ∈ G := ⟨base x,hg x⟩
  have mV : NullMeasurable V μ := by
    apply measurable_of_Ioi
    intro t
    exact nullMeasurableSet_analytic μ (continuationValue_analytic_superlevel hb hn h t)
  let v := mV.aemeasurable.mk V
  have mv : Measurable v := mV.aemeasurable.measurable_mk
  let R := {z : X × Y | z ∈ G ∧ v z.1 - ε < g z}
  have hR : AnalyticSet R := by
    let F (q : ℚ) := {z : X × Y | v z.1 - ε < (q:ℝ)} ∩ {z | z ∈ G ∧ (q:ℝ) < g z}
    have he : R = ⋃ q, F q := by
      ext z
      constructor
      · rintro ⟨hz,hlt⟩
        obtain ⟨q,hq,hr⟩ := exists_rat_btwn hlt
        exact mem_iUnion.mpr ⟨q,hq,hz,hr⟩
      · intro hu
        obtain ⟨q,hq,hz,hr⟩ := mem_iUnion.mp hu
        exact ⟨hz,lt_trans hq hr⟩
    rw [he]
    exact AnalyticSet.iUnion fun q => analytic_inter
      (measurableSet_lt ((mv.comp measurable_fst).sub measurable_const) measurable_const).analyticSet (h q)
  obtain ⟨a,ma,ha⟩ := measurable_select_analytic μ hR
  let legal := {x | (x,a x) ∈ G}
  have ml : MeasurableSet legal := hG.preimage (measurable_id.prodMk ma)
  refine ⟨legal.piecewise a base,ma.piecewise ml mb,?_,?_⟩
  · intro x
    by_cases hx : x ∈ legal
    · simp only [Set.piecewise,if_pos hx]
      exact hx
    · simpa only [Set.piecewise,if_neg hx] using hg x
  · filter_upwards [mV.aemeasurable.ae_eq_mk,ha] with x hx hs
    have hex := (value_gt_iff hb (hn x) (v x - ε)).mp (show v x - ε < V x by rw [hx]; exact sub_lt_self _ hε)
    have hs' := hs hex
    have hl : x ∈ legal := hs'.1
    simp only [Set.piecewise,if_pos hl]
    change V x < _
    have hlt : v x - ε < g (x,a x) := hs'.2
    change V x = v x at hx
    linarith

end Capacity.Paper62
