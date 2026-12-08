import Paper62.FunctionalLimit

/-! The functional limit on every fixed compact time interval in the
uniform topology, with the same diffusion coefficient. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace Capacity.Paper62

abbrev CompactTrajectory (d : ℕ) (T : ℝ≥0) := C(Icc (0:ℝ) (T:ℝ), Space d)
instance compactTrajectoryMeasurableSpace (d : ℕ) (T : ℝ≥0) : MeasurableSpace (CompactTrajectory d T) := borel _
instance compactTrajectoryBorelSpace (d : ℕ) (T : ℝ≥0) : BorelSpace (CompactTrajectory d T) := ⟨rfl⟩

private def horizonLength (T : ℝ≥0) : ℕ := max 1 ⌈(T:ℝ)⌉₊
private theorem horizon_pos (T : ℝ≥0) : 0<horizonLength T := Nat.zero_lt_one.trans_le (le_max_left ..)
private def compactTime (T : ℝ≥0) : C(Icc (0:ℝ) (T:ℝ), unitInterval) :=
  ⟨fun t => ⟨(t:ℝ)/horizonLength T,div_nonneg t.property.1 (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (horizon_pos T))).mpr (t.property.2.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))))⟩,
    (continuous_subtype_val.div_const _).subtype_mk _⟩

private def extendTime {d : ℕ} (T : ℝ≥0) (f : UnitTrajectory d) : CompactTrajectory d T :=
  (Real.sqrt (horizonLength T)) • f.comp (compactTime T)

def compactWalkInterpolation {d : ℕ} (T : ℝ≥0) (n : ℕ) (X : Path d) : CompactTrajectory d T :=
  extendTime T (rescaledWalkInterpolation (n*horizonLength T) X)

def compactBrownianPath {d : ℕ} (T : ℝ≥0) (σ : ℝ) (f : BrownianTrajectory d) : CompactTrajectory d T :=
  ⟨fun t => σ • f ⟨(t:ℝ),t.property.1⟩,
    (f.continuous.comp (continuous_subtype_val.subtype_mk _)).const_smul σ⟩

/-- On every mesh cell this is exactly the interpolation of the two walk
values at physical time nt, divided by the square root of n. -/
theorem compactWalkInterpolation_on_cell {d n k : ℕ} (T : ℝ≥0) (X : Path d) (t : Icc (0:ℝ) (T:ℝ))
    (kn : k<n*max 1 ⌈(T:ℝ)⌉₊) (lo : (k:ℝ)≤n*(t:ℝ)) (hi : n*(t:ℝ)≤k+1) :
    compactWalkInterpolation T n X t = (Real.sqrt n)⁻¹ •
      ((1-(n*(t:ℝ)-k)) • X k+(n*(t:ℝ)-k) • X (k+1)) := by
  let L := horizonLength T
  have lp : 0<(L:ℝ) := Nat.cast_pos.mpr (horizon_pos T)
  have time : ((n*L:ℕ):ℝ)*(compactTime T t:ℝ)=n*(t:ℝ) := by
    change ((n*L:ℕ):ℝ)*((t:ℝ)/L)=n*(t:ℝ); push_cast; field_simp
  let v := (Real.sqrt (n*L:ℕ))⁻¹
  have scale : Real.sqrt L*v=(Real.sqrt n)⁻¹ := by
    dsimp only [v]; rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),mul_inv_rev]
    field_simp [Real.sqrt_pos.mpr lp |>.ne']
  change Real.sqrt L • walkInterpolation (n*L) (fun i => v • X i) (compactTime T t) = _
  change k<n*L at kn
  rw [walkInterpolation_on_cell (fun i => v • X i) (compactTime T t) kn (time ▸ lo) (time ▸ hi),time,smul_add,smul_add]
  simp only [smul_smul]
  congr 1 <;> congr 1 <;> rw [← scale] <;> ring

/-- Brownian scaling extends convergence on the unit interval to every compact
interval, keeping the given walk and Brownian motion on their original spaces. -/
theorem compact_limit_of_unit_limit {d : ℕ} {σ : ℝ}
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {Q : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {X : Ω → Path d} {F : Z → BrownianTrajectory d}
    (br : StandardBrownianMotion (fun t z => F z t) Q)
    (weak : TendstoInDistribution (fun n ω => rescaledWalkInterpolation n (X ω)) atTop
      (fun z => diffusionUnitPath σ (F z)) (fun _ => μ) Q) (T : ℝ≥0) :
    TendstoInDistribution (fun n ω => compactWalkInterpolation T n (X ω)) atTop
      (fun z => compactBrownianPath T σ (F z)) (fun _ => μ) Q := by
  let L := horizonLength T
  have lp : 0<(L:ℝ) := Nat.cast_pos.mpr (horizon_pos T)
  have grows : Tendsto (fun n : ℕ => n*L) atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_mul_of_pos_right n (horizon_pos T)) tendsto_id
  have seq : TendstoInDistribution (fun n ω => rescaledWalkInterpolation (n*L) (X ω)) atTop
      (fun z => diffusionUnitPath σ (F z)) (fun _ => μ) Q :=
    ⟨fun n => weak.forall_aemeasurable _,weak.aemeasurable_limit,weak.tendsto.comp grows⟩
  have cont : Continuous (extendTime (d:=d) T) := by
    unfold extendTime
    exact (ContinuousMap.continuous_precomp (Z:=Space d) (compactTime T)).const_smul (Real.sqrt (horizonLength T))
  have transfer := seq.continuous_comp cont
  let g := extendTime (d:=d) T ∘ diffusionUnitPath σ
  have mg : Measurable g := cont.measurable.comp (continuous_diffusionUnitPath σ).measurable
  have scaled := brownian_scaling_trajectory_law (F:=F) br (horizon_pos T)
  have eq : g ∘ brownianDiffusiveScaling L = compactBrownianPath (d:=d) T σ := by
    funext b; apply DFunLike.ext; intro t
    let s : ℝ≥0 := ⟨(compactTime T t:ℝ),(compactTime T t).property.1⟩
    have time : (L:ℝ≥0)*s=⟨(t:ℝ),t.property.1⟩ := by
      apply NNReal.eq; change (L:ℝ)*((t:ℝ)/L)=(t:ℝ); field_simp
    change Real.sqrt L • (σ • ((Real.sqrt L)⁻¹ • b ((L:ℝ≥0)*s)))=_
    rw [time,smul_comm σ,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr lp).ne',one_smul]
    rfl
  have mF : Measurable F := measurable_trajectory br.measurable
  have push : HasLaw (fun z => compactBrownianPath T σ (F z)) (Q.map (g ∘ F)) Q := by
    rw [← Measure.map_map mg mF]
    have law := (show HasLaw g ((Q.map F).map g) (Q.map F) from ⟨mg.aemeasurable,rfl⟩).comp scaled
    change HasLaw (compactBrownianPath T σ ∘ F) _ _
    rw [← eq]
    exact law
  refine ⟨transfer.forall_aemeasurable,push.aemeasurable,?_⟩
  have limEq : (⟨Q.map (fun z => compactBrownianPath T σ (F z)),Measure.isProbabilityMeasure_map push.aemeasurable⟩ : ProbabilityMeasure (CompactTrajectory d T)) =
      ⟨Q.map (g ∘ F),Measure.isProbabilityMeasure_map (mg.comp mF).aemeasurable⟩ := Subtype.ext push.map_eq
  rw [limEq]
  exact transfer.tendsto

theorem poisson_greedy_compact_functional_limit :
    ∀ᶠ d : ℕ in atTop, ∃ σ∈Icc (0.1:ℝ) 0.4, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (cfg : Ω → Configuration d) (hp : UnitPoissonCountLaw μ cfg),
      letI := hp.isProbabilityMeasure
      ∃ (Q : Measure (BrownianTrajectory d)) (_ : IsProbabilityMeasure Q),
        StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q ∧ ∀ T : ℝ≥0,
        TendstoInDistribution (fun n ω => compactWalkInterpolation T n (greedyPath (cfg ω).1 0)) atTop
          (compactBrownianPath T σ) (fun _ => μ) Q := by
  filter_upwards [poisson_greedy_functional_limit] with d dim
  obtain ⟨σ,band,clt⟩ := dim
  refine ⟨σ,band,?_⟩
  intro Ω _ μ cfg hp
  let := hp.isProbabilityMeasure
  obtain ⟨Q,hQ,br,weak⟩ := clt Ω μ cfg hp
  exact ⟨Q,hQ,br,compact_limit_of_unit_limit (F:=id) (X:=fun ω => greedyPath (cfg ω).1 0)
    (σ:=σ) br weak⟩

end Capacity.Paper62
