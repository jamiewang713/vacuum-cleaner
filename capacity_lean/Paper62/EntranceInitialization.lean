import Paper62.EntranceFirstJump
import Paper62.EntranceInitialEndpoint
import Paper62.EntranceCyclicInitialization
import Paper62.EntranceDoublingStep

/-! Initialization of the dyadic entrance for the original walk in Lemma 6.2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal
namespace Capacity.Paper62

private theorem initial_geometry {d a : ℕ} {K ρ s : ℝ} {z e : Space d} {v : Path d} (unit : ‖e‖=1)
    (near : ‖z‖ ≤ 1/4) (large : (1000:ℝ) ≤ a) (root : 1 ≤ Real.sqrt d) (room : (d:ℝ)*(a:ℝ)^4 ≤ s)
    (length : ρ ≤ Real.sqrt d) (h0 : v 0=z) (cap : v ∈ cappedPath (a^2+1) ρ)
    (first : ‖v 1-z‖ ≤ Real.sqrt d ∧ inner ℝ e (v 1-z) ∈ Icc 12 13)
    (partialSums : ∀ j ≤ a^2, 0 ≤ inner ℝ e (referenceAfterFirst v j))
    (endpt : inner ℝ e (referenceAfterFirst v (a^2)) ∈ Icc (1.02*(a:ℝ)) (1.07*a) ∧
      ‖referenceAfterFirst v (a^2)‖ ≤ K*Real.sqrt d*a) :
    v ∈ entranceDepthAt e s (K+2) a (a^2+1) := by
  have normalZ := abs_real_inner_le_norm e z
  rw [unit,one_mul] at normalZ
  obtain ⟨lo,hi⟩ := abs_le.mp (normalZ.trans near)
  obtain ⟨f0,f1⟩ := first.2
  rw [inner_sub_right] at f0 f1
  have w1 := norm_add_le (v 1-z) z
  rw [sub_add_cancel] at w1
  have apos : 1 ≤ (a:ℝ) := by linarith
  have a2 : 1 ≤ (a:ℝ)^2 := one_le_pow₀ apos
  have a4 : (1000:ℝ) ≤ (a:ℝ)^4 := large.trans (le_self_pow₀ apos (by decide : 4≠0))
  have d1 : (1:ℝ) ≤ d := by nlinarith only [Real.sq_sqrt (Nat.cast_nonneg d),pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) root 2]
  have s10 : 10 ≤ s := by linarith only [room,a4,le_mul_of_one_le_left (by positivity : 0 ≤ (a:ℝ)^4) d1]
  constructor
  · intro k hk kn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have inward := partialSums j (by omega)
    change 0 ≤ inner ℝ e (v (j+1)-v 1) at inward
    rw [inner_sub_right] at inward
    apply entrance_initial_clearance unit s10 (by linarith only [lo,f0,inward])
    have steps := cappedPath_displacement h0 cap (j+1) kn
    have count : ((j+1:ℕ):ℝ) ≤ (a:ℝ)^2+1 := by exact_mod_cast kn
    have lim := mul_le_mul_of_nonneg_right count (Real.sqrt_nonneg (d:ℝ))
    have cap' := mul_le_mul_of_nonneg_left length (Nat.cast_nonneg (α:=ℝ) (j+1))
    have tri := norm_add_le (v (j+1)-z) z
    rw [sub_add_cancel] at tri
    have prod := mul_le_mul_of_nonneg_right a2 (Real.sqrt_nonneg (d:ℝ))
    have bound : ‖v (j+1)‖ ≤ (5/2)*Real.sqrt d*(a:ℝ)^2 := by
      linarith only [tri,steps,near,cap',lim,root,prod]
    have sq := pow_le_pow_left₀ (norm_nonneg _) bound 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)] at sq
    nlinarith only [sq,room,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (pow_nonneg (Nat.cast_nonneg a) 4)]
  · obtain ⟨⟨l,u⟩,n⟩ := endpt
    change 1.02*(a:ℝ) ≤ inner ℝ e (v (a^2+1)-v 1) at l
    change inner ℝ e (v (a^2+1)-v 1) ≤ 1.07*(a:ℝ) at u
    rw [inner_sub_right] at l u
    constructor
    · constructor <;> linarith only [lo,hi,f0,f1,l,u,large]
    · apply (entrance_transverse_le unit _).trans
      have sum := norm_add_le (v (a^2+1)-v 1) (v 1)
      rw [sub_add_cancel] at sum
      change ‖v (a^2+1)-v 1‖ ≤ _ at n
      have gain := mul_le_mul_of_nonneg_left apos (Real.sqrt_nonneg (d:ℝ))
      linarith only [sum,n,w1,first.1,near,root,gain]

theorem entrance_initialization.{u} : ∃ K p : ℝ, 1 ≤ K ∧ 0<p ∧ ∀ᶠ d : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg →
    ∀ e z : Space d, ‖e‖=1 → ‖z‖≤1/4 → let a := d^20
      ∀ s : ℝ, (d:ℝ)*(a:ℝ)^4 ≤ s →
      ENNReal.ofReal (p/(a:ℝ)^2) ≤ poissonGreedyLaw μ cfg z (entranceDepthAt e s K a (1+a^2)) := by
  obtain ⟨b,bp,first⟩ := entrance_first_jump.{u}
  obtain ⟨K,c,hK,cp,endpt⟩ := entrance_initial_endpoint.{u}
  let p := b*c/2
  have pp : 0 < p := by dsimp only [p]; positivity
  refine ⟨K+2,p,by linarith only [hK],pp,?_⟩
  filter_upwards [first,endpt,entrance_reference_error pp,radius_le_quarter,eventually_ge_atTop 1000] with d first endpt ref upper dim
  intro Ω _ μ cfg hp e z unit near a s room
  have hd : 0<d := by omega
  have d1000 : (1000:ℝ) ≤ d := by exact_mod_cast dim
  have d1 : (1:ℝ) ≤ d := by linarith only [d1000]
  have alarge : (1000:ℝ) ≤ a := by
    change (1000:ℝ) ≤ ((d^20:ℕ):ℝ)
    push_cast
    exact d1000.trans (le_self_pow₀ d1 (by decide : 20≠0))
  have ap : 0 < a := pow_pos hd _
  have ap' : 0<(a:ℝ) := Nat.cast_pos.mpr ap
  let m := a^2
  have mp : 0<m := pow_pos ap _
  let J := ball (0:Space d) (unitVolumeRadius d) ∩ {x | inner ℝ e x ∈ Icc 12 13}
  let U := {x : Space d | inner ℝ e x ∈ Icc (1.02*(a:ℝ)) (1.07*(a:ℝ)) ∧ ‖x‖ ≤ K*Real.sqrt d*a}
  let G := {v : Path d | v m ∈ U ∧ ∀ k ≤ m, 0 ≤ inner ℝ e (v k)}
  let read := fun v : Path d => (v 1-z,referenceAfterFirst v)
  let A := read ⁻¹' (J ×ˢ G)
  have innerM : Measurable (fun x : Space d => inner ℝ e x) := (continuous_const.inner continuous_id).measurable
  have mJ : MeasurableSet J := measurableSet_ball.inter (measurableSet_Icc.preimage innerM)
  have mU : MeasurableSet U := (measurableSet_Icc.preimage innerM).inter (measurableSet_le measurable_norm measurable_const)
  have mG : MeasurableSet G := by
    unfold G; simp only [ofPred_and,ofPred_forall]
    exact (mU.preimage (measurable_pi_apply m)).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (innerM.comp (measurable_pi_apply k)))
  have mr : Measurable read := ((measurable_pi_apply 1).sub measurable_const).prodMk measurable_referenceAfterFirst
  let ν := poissonFirstJumpLaw μ cfg
  have := hp.firstJumpLaw_probability
  have := iidReferencePathLaw_probability ν (0:Space d) m
  let R := iidReferencePathLaw ν z (m+1)
  have law : R A = ν J * iidReferencePathLaw ν 0 m G := by
    change R (read ⁻¹' (J ×ˢ G)) = _
    rw [← Measure.map_apply mr (mJ.prod mG),iidReferencePathLaw_first_tail,Measure.prod_prod]
  have cyclic := entrance_cyclic_initialization mp ν (innerSL ℝ e) mU
    (fun x hx => (show 0 ≤ 1.02*(a:ℝ) by positivity).trans hx.1.1)
  have mass : ENNReal.ofReal (b*c/(a:ℝ)^2) ≤ R A := by
    rw [law,div_eq_mul_inv,mul_assoc,ENNReal.ofReal_mul bp.le,ENNReal.ofReal_mul cp.le,ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ap')]
    apply mul_le_mul' (first hp e unit)
    apply le_trans _ cyclic
    change _ ≤ iidReferencePathLaw ν 0 m {v | v m ∈ U} / (m:ℝ≥0∞)
    rw [div_eq_mul_inv,show (m:ℝ≥0∞)=ENNReal.ofReal ((a:ℝ)^2) by simp [m,ENNReal.ofReal_pow]]
    exact mul_le_mul' (endpt hp e unit) le_rfl
  obtain ⟨ρ,rp,cap,error⟩ := ref
  let S := entranceDepthAt e s (K+2) a (m+1)
  have transfer := hp.capped_reference_event_lower hd z (m+1) rp ((mJ.prod mG).preimage mr)
    (measurableSet_entranceDepthAt e s (K+2) a (m+1))
    (show ∀ v, freezePath (m+1) v ∈ S ↔ v ∈ S by
      intro v
      have eq (j : ℕ) (hj : j≤m+1) : freezePath (m+1) v j=v j := by simp [freezePath,min_eq_left hj]
      simp only [S,entranceDepthAt,mem_ofPred_eq,eq _ le_rfl]
      apply and_congr_left; intro _
      apply forall_congr'; intro j; apply forall_congr'; intro _; apply forall_congr'; intro hj; rw [eq j hj])
    (by
      intro v start bounded hv
      obtain ⟨fj,g⟩ := (show v∈A from hv)
      exact initial_geometry unit near alarge (Real.one_le_sqrt.mpr d1) room (by linarith only [cap,upper,Real.sqrt_nonneg (d:ℝ)])
        start bounded ⟨(mem_ball_zero_iff.mp fj.1).le.trans (by linarith only [upper,Real.sqrt_nonneg (d:ℝ)]),fj.2⟩ g.2 g.1)
  rw [Nat.add_comm 1]
  apply le_trans _ transfer
  have loss := error (m+1) (by dsimp only [m,a]; omega)
  have mcast : (a:ℝ)^2=(d:ℝ)^40 := by dsimp only [a]; push_cast; ring
  rw [← mcast] at loss
  apply ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top loss)
  apply le_trans (add_le_add loss le_rfl) (le_trans _ mass)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [p]; field_simp; linarith

end Capacity.Paper62

