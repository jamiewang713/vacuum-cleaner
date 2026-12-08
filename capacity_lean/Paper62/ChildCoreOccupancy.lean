import Paper62.BadChildPrice
import Paper62.StoppedLocalization
import Capacity.PoissonWindowUpperTail

/-! A simultaneous Poisson occupancy bound for every child in the parent mesh. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

def childCoreWindow {d : ℕ} (b : Space d) (r : ℝ) : PoissonWindow d :=
  ⟨ball b r,measurableSet_ball,isBounded_ball⟩

theorem child_core_occupancy_tail {α a : ℝ} (ap : 0≤a) (hp : 0<α) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let δ := ((1/(10*((d:ℝ)+a+1)))/100)/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      ∀ {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (G : Finset ι) (b : ι → Space d),
      (G.card:ℝ)≤(1+240*((R:ℝ)/r)*Real.sqrt d)^d →
      μ {z | ∃ i∈G, 2*r^d<configurationCount (childCoreWindow (b i) r) (cfg z)} ≤
        ENNReal.ofReal (Real.exp (-4*(Real.log R)^3)) := by
  filter_upwards [child_mesh_exception_prices ap hp,parent_window_scales hp ap 0,eventually_ge_atTop 25] with d price size hd
  intro T beyond R δ r ι Ω _ μ cfg poisson G b mesh
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega)
  have rp : 0<(r:ℝ) := (sq_pos_of_pos dp).trans_le (size T beyond).1
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have unit := ProtectedPolicy.initial_unit_ball_volume (d:=d) hd
  rw [Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball] at unit
  have one (i : ι) : μ {z | 2*r^d<configurationCount (childCoreWindow (b i) r) (cfg z)}≤
      ENNReal.ofReal (Real.exp (-((r:ℝ)^d)/4)) := by
    apply (measure_mono (fun _ h => Nat.le_of_lt h)).trans ((poisson.window_count_upper_tail (childCoreWindow (b i) r) (2*r^d)).trans ?_)
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have vol : volume.real (ball (b i) (r:ℝ))≤(r:ℝ)^d := by
      rw [Measure.real,Measure.addHaar_ball_center volume]
      calc
        _ = (r:ℝ)^d*(volume (ball (0 : Space d) 1)).toReal := by
          nth_rw 1 [← mul_one (r:ℝ)]
          rw [Measure.addHaar_ball_mul_of_pos volume _ rp,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg rp.le _)]
        _ ≤ _ := mul_le_of_le_one_right (pow_nonneg rp.le _) unit
    change volume.real (ball (b i) (r:ℝ))-(2*r^d:ℕ)*Real.log 2≤_
    push_cast
    nlinarith only [vol,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (pow_nonneg rp.le d),pow_nonneg rp.le d]
  simp only [ofPred_exists,ofPred_and]
  apply (measure_mono (t:=⋃ i∈G, {z | 2*r^d<configurationCount (childCoreWindow (b i) r) (cfg z)}) ?_).trans
    ((measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum (fun i _ => one i)).trans ?_))
  · intro z h
    simpa using h
  · rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (price T beyond G.card mesh).2

end Capacity.Paper62

