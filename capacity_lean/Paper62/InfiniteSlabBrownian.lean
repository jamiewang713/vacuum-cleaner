import Paper62.InfiniteSlabPaths

/-! The Brownian marginal on the countable product of slab couplings. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace Capacity.Paper62

private theorem covariance_of_ae_eq {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    {f g f' g' : Z → ℝ} (left : f =ᵐ[P] f') (right : g =ᵐ[P] g') :
    covariance f g P = covariance f' g' P := by
  unfold covariance
  rw [integral_congr_ae left,integral_congr_ae right]
  apply integral_congr_ae
  filter_upwards [left,right] with z hs ht
  rw [hs,ht]

theorem infinite_slab_brownian_law {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (M : ℕ → Measure ((ℕ → Ω) × BrownianTrajectory d)) [∀ i, IsProbabilityMeasure (M i)]
    (bm : ∀ i, StandardBrownianMotion (fun t z => z.2 t) (M i))
    (cut : ℕ → ℕ) (strict : StrictMono cut) (start : cut 0 = 0) :
    StandardBrownianMotion (fun t z => infiniteSlabPath cut strict (fun i => (z i).2) t)
      (Measure.infinitePi M) := by
  let Z := (ℕ → Ω) × BrownianTrajectory d
  let A := Measure.infinitePi M
  let path (z : ℕ → Z) := infiniteSlabPath cut strict (fun i => (z i).2)
  let times (i : ℕ) : ℝ≥0 := cut i
  let finitePath (K : ℕ) (t : ℝ≥0) (z : ℕ → Z) := pastedSlabBrownian (K:=K) times (fun i => z i.val) t
  have finite (K : ℕ) : StandardBrownianMotion (finitePath K) A := by
    have br := pasted_slab_brownian_law (K:=K) (fun i => M i.val) (fun i => bm i.val) times
      (fun _ _ h => Nat.cast_le.mpr (strict.monotone h)) (by simp [times,start])
    have restrict : MeasurePreserving (fun (z : ℕ → Z) (i : Fin (K+1)) => z i.val) A (Measure.pi fun i => M i.val) := by
      refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply i.val),?_⟩
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
    exact br.pullback restrict.measurable restrict.hasLaw
  have starts : ∀ᵐ z ∂A, ∀ i : ℕ, (z i).2 0=0 := by
    apply ae_all_iff.mpr; intro i
    exact (measurePreserving_eval_infinitePi M i).quasiMeasurePreserving.ae (bm i).zero_ae
  have agree (K : ℕ) (t : ℝ≥0) (ht : t ≤ cut K) :
      (fun z => path z t) =ᵐ[A] finitePath K t := by
    filter_upwards [starts] with z zero
    exact infinite_slab_path_on_prefix strict (fun i => (z i).2) zero ht
  have large (t : ℝ≥0) : t ≤ cut ⌈t⌉₊ := (Nat.le_ceil t).trans (Nat.cast_le.mpr (strict.id_le _))
  refine ⟨measurable_infinite_slab_path_eval cut strict,?_,?_,?_,Eventually.of_forall fun z => (path z).continuous⟩
  · constructor
    intro I
    let t := I.sup id
    have same : (fun z => I.restrict (fun s => path z s)) =ᵐ[A]
        (fun z => I.restrict (fun s => finitePath ⌈t⌉₊ s z)) := by
      filter_upwards [starts] with z zero
      funext s
      exact infinite_slab_path_on_prefix strict (fun i => (z i).2) zero
        ((Finset.le_sup (f:=id) s.property).trans (large t))
    exact ((finite ⌈t⌉₊).gaussian.hasGaussianLaw I).congr same.symm
  · intro t
    exact (integral_congr_ae (agree _ t (large t))).trans ((finite ⌈t⌉₊).mean t)
  · intro i j s t
    let k := ⌈max s t⌉₊
    have left := (agree k s ((le_max_left s t).trans (large _))).fun_comp (fun x : Space d => x i)
    have right := (agree k t ((le_max_right s t).trans (large _))).fun_comp (fun x : Space d => x j)
    exact (covariance_of_ae_eq left right).trans ((finite k).covariance i j s t)

theorem infinite_slab_increment {Ω : Type*} {d : ℕ} {cut : ℕ → ℕ} (strict : StrictMono cut)
    (z : ℕ → (ℕ → Ω) × BrownianTrajectory d) (zero : ∀ i, (z i).2 0 = 0)
    (i n : ℕ) (stop : cut i+n ≤ cut (i+1)) :
    let path := infiniteSlabPath cut strict (fun i => (z i).2)
    path (cut i+n : ℕ)-path (cut i) = (z i).2 n := by
  let K := i+1
  let ix : Fin (K+1) := ⟨i,by dsimp [K]; omega⟩
  let times (j : ℕ) : ℝ≥0 := cut j
  have mono : Monotone times := fun _ _ h => Nat.cast_le.mpr (strict.monotone h)
  have hi : (cut i : ℝ≥0) ≤ cut K := Nat.cast_le.mpr (strict.monotone (Nat.le_succ i))
  have hn : ((cut i+n:ℕ):ℝ≥0) ≤ cut K := Nat.cast_le.mpr stop
  have inc := pasted_slab_increment mono ix (r:=(n:ℝ≥0)) (fun _ => by
    change (cut i:ℝ≥0)+n ≤ cut (i+1); exact_mod_cast stop) (fun j => z j.val)
  dsimp only
  rw [infinite_slab_path_on_prefix strict _ zero hn,infinite_slab_path_on_prefix strict _ zero hi,Nat.cast_add]
  simpa only [pastedSlabBrownian,ContinuousMap.coe_mk,ix,times,zero,sub_zero] using inc

end Capacity.Paper62
