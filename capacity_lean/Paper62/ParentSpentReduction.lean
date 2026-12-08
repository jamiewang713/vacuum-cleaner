import Paper62.ParentWindowExceptions
import Paper62.BadChildUnion
import Paper62.ExceptionalVisitScales

/-! Proposition 7.1 reduced on the original protected play to the probability
of the separated good spent children in the actual child mesh. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem parent_window_spent_reduction.{u,v} :
    ∃ a h₀ : ℝ, 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let N := ⌈(R:ℝ)^ε⌉₊
      let L := ⌈(r:ℝ)^ε⌉₊
      let k := ⌈20*(δ⁻¹)^2*Real.log R⌉₊
      let s₀ := Real.exp (h*d)
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j∈Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A s₀ ε δ →
      (Real.exp (2*A*d)≤r → 100*r^2<T → ∀ (b : Space d) (τ : ProtectedPolicy d (ball b (4*(r:ℝ))) Unit),
        ((Measure.dirac ()).prod μ) {z | τ.queryTrace z.1 (cfg z.2)∈failedCoreWindow b r s₀ δ L}≤
          ENNReal.ofReal (Real.exp (-(Real.log r)^2))) →
      ∀ (o : Space d), ∃ G : Finset (GridIndex d),
        (∀ x∈closedBall o ((R:ℝ)+4*(r:ℝ)*N), ∃ i∈G, x∈ball (bufferedCubeCenter r i) r) ∧
        (∀ i∈G, ball (bufferedCubeCenter r i) (2*(r:ℝ))⊆closedBall o ((R:ℝ)+(R:ℝ)/d)) ∧
        (G.card:ℝ)≤(1+240*((R:ℝ)/r)*Real.sqrt d)^d ∧
        ∀ {E : Type v} [MeasurableSpace E] (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E) (ν : Measure E) [IsProbabilityMeasure ν],
        let P := ν.prod μ
        let separated := {z : E × Ω | π.queryTrace z.1 (cfg z.2)∉failedLargeBall o R r ∧ separatedSpentChildren G (bufferedCubeCenter r) o R r s₀ δ L k (π.queryTrace z.1 (cfg z.2))}
        let failed := {z : E × Ω | π.queryTrace z.1 (cfg z.2)∈failedCoreWindow o R s₀ δ N}
        P failed≤P separated+ENNReal.ofReal (Real.exp (-3*(Real.log R)^3))+2*ENNReal.ofReal (Real.exp (-4*(Real.log R)^3)) ∧
          (P separated≤ENNReal.ofReal (Real.exp (-4*(Real.log R)^3)) → P failed≤ENNReal.ofReal (Real.exp (-(Real.log R)^2))) := by
  obtain ⟨a,h₀,ap,h0,heavy⟩ := proposition_six_three.{u,v}
  refine ⟨a,h₀,ap,h0,?_⟩
  intro h₁ h1 small α A h pos sep hA hpos gap
  filter_upwards [heavy h₁ h1 small α A h pos sep hA hpos gap,parent_window_scales pos ap.le A,
    bad_child_union_tail (a:=a) ap.le pos,child_core_occupancy_tail (a:=a) ap.le pos,
    exceptional_visit_scales ap.le pos,eventually_ge_atTop 25] with d mass scales bad occ margins hd
  intro T beyond R ε δ r N L k s₀ Ω _ μ _ cfg poisson hc previous windows earlier o
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by linarith only [dr]
  obtain ⟨dd,ratio,length,lower,idx,_⟩ := scales T beyond
  change (d:ℝ)^2≤(r:ℝ) at dd
  change 1000*(r:ℝ)≤R at ratio
  have hr : 1≤(r:ℝ) := (one_le_pow₀ (by linarith only [dr] : 1≤(d:ℝ)) (n:=2)).trans dd
  have rp := zero_lt_one.trans_le hr
  have Rp : 1000≤(R:ℝ) := by linarith only [hr,ratio]
  let B := Real.log R
  have B2 : 2≤B := by
    apply (Real.le_log_iff_exp_le (by linarith only [Rp])).mpr
    have bound := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    rw [← Real.exp_nat_mul] at bound
    norm_num at bound
    linarith only [bound,Rp]
  have bp : 0<B := by linarith only [B2]
  obtain ⟨G,cover,core,card⟩ := parent_child_mesh hd o rp ratio length.le
  refine ⟨G,cover,fun i hi => (core i hi).2.2,card,?_⟩
  intro E _ π ν _ P separated failed
  let tr (z : E × Ω) := π.queryTrace z.1 (cfg z.2)
  let b := bufferedCubeCenter (d:=d) (r:ℝ)
  let H := {z : E × Ω | tr z∈failedLargeBall o R r}
  let F := {z : E × Ω | badChildFamily G b r s₀ δ L k (tr z)}
  let O := {z : E × Ω | ∃ i∈G, 2*r^d<configurationCount (childCoreWindow (b i) r) (cfg z.2)}
  have hH := (mass T beyond poisson hc previous windows o π ν).2
  change P H≤ENNReal.ofReal (Real.exp (-3*B^3)) at hH
  have hF := bad T beyond poisson hc o G b s₀ card (fun i hi => (core i hi).2.1) (fun i _ => earlier lower idx (b i)) π ν
  change P F≤ENNReal.ofReal (Real.exp (-4*B^3)) at hF
  have hO : P O≤ENNReal.ofReal (Real.exp (-4*B^3)) := by
    have eq : O=(univ : Set E) ×ˢ {z | ∃ i∈G, 2*r^d<configurationCount (childCoreWindow (b i) r) (cfg z)} := by ext z; simp [O]
    change (ν.prod μ) O≤_
    rw [eq,Measure.prod_prod,measure_univ,one_mul]
    exact occ T beyond poisson G b card
  let c := ⌈800*Real.sqrt (d:ℝ)⌉₊
  let s := ⌈100*Real.sqrt (d:ℝ)*B^2⌉₊
  let _ : NeZero c := ⟨(Nat.ceil_pos.mpr (by positivity : 0<800*Real.sqrt (d:ℝ))).ne'⟩
  let _ : NeZero s := ⟨(Nat.ceil_pos.mpr (by positivity : 0<100*Real.sqrt (d:ℝ)*B^2)).ne'⟩
  let col (m : ℕ) (i : GridIndex d) := fun j => (i j : ZMod m)
  have colors := child_mesh_colors (by omega : 0<d) rp bp
  obtain ⟨long,cost⟩ := margins T beyond
  have contain : failed⊆((separated ∪ H) ∪ F) ∪ O := by
    intro z fail
    by_contra excluded
    have good : tr z∉failedLargeBall o R r := fun h => excluded (Or.inl (Or.inl (Or.inr h)))
    have noBad : ¬badChildFamily G b r s₀ δ L k (tr z) := fun h => excluded (Or.inl (Or.inr h))
    have noSpent : ¬separatedSpentChildren G b o R r s₀ δ L k (tr z) := fun h => excluded (Or.inl (Or.inl (Or.inl ⟨good,h⟩)))
    have atoms i (hi : i∈G) : configurationCount (childCoreWindow (b i) r) (cfg z.2)≤2*r^d :=
      le_of_not_gt fun h => excluded (Or.inr ⟨i,hi,h⟩)
    have confined := π.parent_window_confinement hd z.1 (cfg z.2) dd (by linarith only [ratio]) (L:=N)
      (by linarith only [length,Nat.cast_nonneg (α:=ℝ) r]) good
    apply (parent_windows_of_mesh_exceptions G b (col c) (col s) π z.1 (cfg z.2) hr ratio (fun i hi => (core i hi).1) cover
      (fun i _ j _ ne eq => (colors i j ne).1 (congrFun eq)) (fun i _ j _ ne eq => (colors i j ne).2 (congrFun eq))
      atoms confined good noBad noSpent long ?_) fail
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using cost
  have union : P failed≤P separated+ENNReal.ofReal (Real.exp (-3*B^3))+2*ENNReal.ofReal (Real.exp (-4*B^3)) := by
    apply (measure_mono contain).trans ((measure_union_le ..).trans ?_)
    have left := (measure_union_le (μ:=P) (separated ∪ H) F).trans (add_le_add ((measure_union_le ..).trans (add_le_add (le_refl (P separated)) hH)) hF)
    exact (add_le_add left hO).trans_eq (by ring)
  refine ⟨union,fun last => union.trans ?_⟩
  apply (add_le_add (add_le_add last le_rfl) le_rfl).trans
  have compare : Real.exp (-4*B^3)≤Real.exp (-3*B^3) := Real.exp_le_exp.mpr (by nlinarith only [pow_nonneg bp.le 3])
  have add := add_le_add (add_le_add (ENNReal.ofReal_le_ofReal compare) (le_refl (ENNReal.ofReal (Real.exp (-3*B^3)))))
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal compare) (2:ℝ≥0∞))
  apply add.trans
  rw [show ∀ x : ℝ≥0∞, x+x+2*x=4*x by intro x; ring,← ENNReal.ofReal_ofNat (n:=4),← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_log (by norm_num : (0:ℝ)<4),← Real.exp_add,Real.exp_le_exp]
  change Real.log 4+ -3*B^3≤ -B^2
  nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),mul_le_mul_of_nonneg_right B2 (sq_nonneg B),one_le_pow₀ (by linarith only [B2] : 1≤B) (n:=2)]

end Capacity.Paper62

