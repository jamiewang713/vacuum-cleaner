import Paper62.SpentFamilyTail
import Paper62.SpentTrialScales
import Paper62.ParentWindowExceptions
import Paper62.BadChildUnion

/-! The separated-spent exception in Proposition 7.1 conditional only on the
one-trial estimate. All counts, selections and probabilities use the parent law. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

/-- The page-24 trial conditioned on any past event through the selected landing.
Its success excludes all doubled cores at lags m through H and pays H/2
discoveries to the parent. -/
def childTrialAccess {d : ℕ} {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {o : Space d} {R : ℝ} (G : Finset ι) (b : ι → Space d) (r s₀ : ℝ) (m H : ℕ) (p : ℝ)
    (π : ProtectedPolicy d (ball o (4*R)) E) (ν : Measure E) (μ : Measure Ω)
    {cfg : Ω → Configuration d} (hc : Measurable cfg) : Prop :=
  let tr (z : E × Ω) := π.queryTrace z.1 (cfg z.2)
  let Q := ⋃ i∈G, ball (b i) (2*r)
  ∀ n (A : Set (E × Ω)), MeasurableSet[π.discoveryFiltration hc measurableSet_ball n] A →
    let candidates := {z | childTrialOrigin G b o R r s₀ (tr z) n}
    ENNReal.ofReal p*(ν.prod μ) (A ∩ candidates)≤(ν.prod μ) (A ∩ candidates ∩
      {z | countingSuccess (fun j => (tr z j).outcome) (hitRegion Q) (hitRegion (ball o R)) m H (H/2) n})

theorem spent_child_union_of_trial {α a p : ℝ} (ap : 0≤a) (hp : 0<α) (pp : 0<p) (pu : p≤1) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let L := ⌈(r:ℝ)^ε⌉₊
      let k := ⌈20*(δ⁻¹)^2*Real.log R⌉₊
      let m := ⌈40*(r:ℝ)^2⌉₊
      let H := 2*⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      ∀ {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {cfg : Ω → Configuration d} (hc : Measurable cfg) (o : Space d) (G : Finset ι) (b : ι → Space d) (s₀ : ℝ),
      (G.card:ℝ)≤(1+240*((R:ℝ)/r)*Real.sqrt d)^d → (∀ i∈G, b i∈ball o (1.2*(R:ℝ))) →
      ∀ (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E) (ν : Measure E) [IsProbabilityMeasure ν],
      (∀ S∈G.powersetCard k, (S : Set ι).Pairwise (fun i j => (r:ℝ)*(Real.log R)^2≤dist (b i) (b j)) →
        childTrialAccess S b r s₀ m H p π ν μ hc) →
      (ν.prod μ) {z | let tr := π.queryTrace z.1 (cfg z.2)
        tr∉failedLargeBall o R r ∧ separatedSpentChildren G b o R r s₀ δ L k tr} ≤
        ENNReal.ofReal (Real.exp (-4*(Real.log R)^3)) := by
  filter_upwards [spent_trial_scales ap hp pp pu,child_mesh_exception_prices ap hp,
    parent_window_scales hp ap 0,eventually_ge_atTop 25] with d trials prices scales hd
  intro T beyond R ε δ r L k m H ι Ω E _ _ μ _ cfg hc o G b s₀ mesh central π ν _ access
  let tr (z : E × Ω) := π.queryTrace z.1 (cfg z.2)
  let M := ν.prod μ
  let K := ⌈(R:ℝ)^2*(Real.log R)^3⌉₊
  let J := ⌊(k:ℝ)*(Real.log r)^3/100⌋₊
  let sep (S : Finset ι) := (S : Set ι).Pairwise (fun i j => (r:ℝ)*(Real.log R)^2≤dist (b i) (b j))
  let A (S : Finset ι) := {z : E × Ω | tr z∉failedLargeBall o R r ∧
    ∃ stop, (∀ j<stop, protectedCount (tr z) j (ball o (R:ℝ))<K) ∧
      ∀ i∈S, (fun j => (tr z j).project (ball (b i) (4*(r:ℝ))))∉failedCoreWindow (b i) r s₀ δ L ∧
        ∃ j<stop, ⌈(r:ℝ)^2*(Real.log r)^3⌉₊≤protectedCount (tr z) j (ball (b i) r)}
  obtain ⟨mp,qp,lp,B2,many,cheap⟩ := trials T beyond
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  obtain ⟨dd,ratio,_⟩ := scales T beyond
  have hr : 1≤(r:ℝ) := (one_le_pow₀ (by linarith only [dr] : 1≤(d:ℝ)) (n:=2)).trans dd
  have half : H/2=⌈(R:ℝ)^2/(d:ℝ)^2⌉₊ := by dsimp only [H]; omega
  have one (S : Finset ι) (mem : S∈G.powersetCard k) (separated : sep S) :
      M (A S)≤ENNReal.ofReal ((Real.exp (-(Real.log r)^2))^k) := by
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp mem
    have dis : (S : Set ι).PairwiseDisjoint (fun i => ball (b i) (r:ℝ)) := by
      intro i hi j hj ne
      apply Metric.ball_disjoint_ball
      apply le_trans _ (separated hi hj ne)
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) B2 2) (Nat.cast_nonneg (α:=ℝ) r)]
    have bound := spent_family_tail_of_trial hc S b π ν (δ:=δ) mp lp (H:=H) (half ▸ qp) pp.le pu hr ratio
      (fun i hi => central i (sub hi)) dis (J:=J) (card ▸ many) (access S mem separated)
    apply bound.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_nat_mul,Real.exp_le_exp,half]
    simpa only [neg_mul,mul_neg] using cheap
  have inc : {z : E × Ω | tr z∉failedLargeBall o R r ∧ separatedSpentChildren G b o R r s₀ δ L k (tr z)}⊆
      {z | ∃ S∈G.powersetCard k, sep S ∧ z∈A S} := by
    rintro z ⟨good,stop,parent,S,hs,separated,all⟩
    exact ⟨S,hs,separated,good,stop,parent,all⟩
  exact (measure_mono inc).trans ((child_family_union_bound M G k sep A _ one).trans
    (ENNReal.ofReal_le_ofReal (prices T beyond G.card mesh).1))

end Capacity.Paper62

