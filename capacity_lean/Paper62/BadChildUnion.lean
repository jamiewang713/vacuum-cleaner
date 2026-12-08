import Paper62.BadChildProduct
import Paper62.BadChildPrice
import Mathlib.Data.Nat.Choose.Bounds

/-! Union over the choices of disjoint bad children at the rounded parent scales. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem child_family_union_bound {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G : Finset ι) (k : ℕ)
    (eligible : Finset ι → Prop) (A : Finset ι → Set Ω) (q : ℝ)
    (bound : ∀ S∈G.powersetCard k, eligible S → μ (A S)≤ENNReal.ofReal q) :
    μ {z | ∃ S∈G.powersetCard k, eligible S ∧ z∈A S}≤ENNReal.ofReal ((G.card:ℝ)^k*q) := by
  let F := (G.powersetCard k).filter eligible
  have cards : F.card≤G.card^k := (Finset.card_filter_le ..).trans ((Finset.card_powersetCard ..).le.trans (Nat.choose_le_pow ..))
  have ev : {z | ∃ S∈G.powersetCard k, eligible S ∧ z∈A S}⊆⋃ S∈F, A S := by
    rintro z ⟨S,hs,ok,fail⟩
    exact mem_iUnion₂.mpr ⟨S,Finset.mem_filter.mpr ⟨hs,ok⟩,fail⟩
  have one S (hS : S∈F) := bound S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
  apply (measure_mono ev).trans ((measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum one).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cards) (bot_le : (0:ℝ≥0∞)≤_)).trans_eq
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow]

/-- For the actual mesh size, the single-region earlier H2 input pays for all
choices of the manuscript's k children, uniformly over the parent controller. -/
theorem bad_child_union_tail {α a : ℝ} (ap : 0≤a) (hp : 0<α) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let k := ⌈20*(δ⁻¹)^2*Real.log R⌉₊
      let L := ⌈(r:ℝ)^ε⌉₊
      ∀ {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ (o : Space d) (G : Finset ι) (b : ι → Space d) (s₀ : ℝ),
      (G.card:ℝ)≤(1+240*((R:ℝ)/r)*Real.sqrt d)^d → (∀ i∈G, ball (b i) (4*(r:ℝ))⊆ball o (4*(R:ℝ))) →
      (∀ i∈G, ∀ τ : ProtectedPolicy d (ball (b i) (4*(r:ℝ))) Unit,
        ((Measure.dirac ()).prod μ) {z | τ.queryTrace z.1 (cfg z.2)∈failedCoreWindow (b i) r s₀ δ L}≤
          ENNReal.ofReal (Real.exp (-(Real.log r)^2))) →
      ∀ (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E) (ν : Measure E) [IsProbabilityMeasure ν],
      (ν.prod μ) {z | ∃ S∈G.powersetCard k, (S : Set ι).PairwiseDisjoint (fun i => ball (b i) (4*(r:ℝ))) ∧
        ∀ i∈S, (fun j => (π.queryTrace z.1 (cfg z.2) j).project (ball (b i) (4*(r:ℝ))))∈
          failedCoreWindow (b i) r s₀ δ L} ≤ ENNReal.ofReal (Real.exp (-4*(Real.log R)^3)) := by
  filter_upwards [child_mesh_exception_prices ap hp,parent_window_scales hp ap 0,eventually_ge_atTop 25] with d price size hd
  intro T beyond R ε δ r k L ι Ω E _ _ μ cfg poisson hc o G b s₀ mesh inside earlier π ν _
  let p := Real.exp (-(Real.log r)^2)
  let M := ν.prod μ
  let bad (i : ι) (z : E × Ω) := (fun j => (π.queryTrace z.1 (cfg z.2) j).project (ball (b i) (4*(r:ℝ))))∈
    failedCoreWindow (b i) r s₀ δ L
  let eligible (S : Finset ι) := (S : Set ι).PairwiseDisjoint (fun i => ball (b i) (4*(r:ℝ)))
  have rp : 0<(r:ℝ) := (sq_pos_of_pos (by exact_mod_cast (show 0<d by omega) : 0<(d:ℝ))).trans_le (size T beyond).1
  have pos : 0<L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos rp ε)
  have one (S : Finset ι) (mem : S∈G.powersetCard k) (dis : eligible S) : M {z | ∀ i∈S, bad i z}≤ENNReal.ofReal (p^k) := by
    have sc := Finset.mem_powersetCard.mp mem
    have test := bad_child_product poisson hc (by omega : 0<d) o R (fun i : ↥S => b i) r s₀ δ L pos
      (fun i => inside i (sc.1 i.2)) (fun i _ j _ ne => dis i.2 j.2 (fun h => ne (Subtype.ext h)))
      π ν (Measure.dirac ()) p (Real.exp_pos _).le (fun i => earlier i (sc.1 i.2))
    rw [Fintype.card_coe,sc.2] at test
    apply (measure_mono ?_).trans test
    exact fun z h i => h i i.2
  exact (child_family_union_bound M G k eligible (fun S => {z | ∀ i∈S, bad i z}) (p^k) one).trans
    (ENNReal.ofReal_le_ofReal (price T beyond G.card mesh).1)

end Capacity.Paper62

