import Paper62.OrdinaryJoinIsotropy
import Paper62.ClockDeviation
import Paper62.CutoffBlockFamily

/-! The sum of joins at one depth of a prefix of the dyadic tree in (5.2). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Function
namespace Capacity.Paper62

/-- The intervals at one depth may have different lengths. The sum on the
right charges only those joins whose radial truncation changes their value. -/
theorem ordinary_join_level_tail {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (s a b : ι → ℕ) (dis : Pairwise (Disjoint on fun i => Finset.Ico (s i) (s i+a i+b i)))
    (S : Finset ι) (nonempty : S.Nonempty) {p R : ℝ} (p₂ : 2 ≤ p) (rp : 0 < R) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let J (i : ι) := intervalJoin cfg (s i) (a i) (b i)
    P {w | Real.exp 1*(2*Real.sqrt p*R*Real.sqrt S.card) < ‖∑ i ∈ S, J i w‖} ≤
      (∑ i ∈ S, P {w | R < ‖J i w‖}) + ENNReal.ofReal (Real.exp (-p)) := by
  intro P J
  let U (i : ι) := truncateVector R ∘ J i
  have mE (t h : ℕ) : Measurable (intervalEndpoint cfg t h) :=
    (measurable_pi_apply h).comp (measurable_intervalPath hc t)
  have mU (i : ι) : Measurable (U i) := (measurable_truncateVector R).comp
    (((mE (s i) (a i+b i)).sub (mE (s i) (a i))).sub (mE (s i+a i) (b i)))
  have ind : iIndepFun U P := by
    apply iIndepFun_of_disjoint_innovations μ _ dis U mU
    intro i w v agree
    have piece (t h : ℕ) (lo : s i ≤ t) (hi : t+h ≤ s i+a i+b i) :
        intervalEndpoint cfg t h w = intervalEndpoint cfg t h v := by
      apply intervalEndpoint_congr
      intro j hj
      exact agree _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    dsimp only [U,Function.comp_apply,J,intervalJoin]
    rw [piece _ _ le_rfl (by omega),piece _ _ le_rfl (by omega),piece _ _ (by omega) (by omega)]
  have bounded (i : ι) := ae_of_all P (fun w => norm_truncateVector_le rp.le (J i w))
  have lp (i : ι) : MemLp (U i) (.ofReal p) P := MemLp.of_bound (mU i).aestronglyMeasurable R (bounded i)
  have bound (i : ι) : lpNorm (U i) (.ofReal p) P ≤ R := by
    rw [← toReal_eLpNorm (lp i).1]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal rp.le)
    simpa [P,U,Function.comp_def] using eLpNorm_le_of_ae_bound (p:=ENNReal.ofReal p) (μ:=P) (C:=R) (bounded i)
  have hs := independent_hilbert_sum_Lp p₂ ind mU S (fun i _ => lp i)
    (fun i _ => truncated_ordinary_join_centered hp hc hd _ _ _ R)
  have sq : (∑ i ∈ S, lpNorm (U i) (.ofReal p) P^2) ≤ (S.card:ℝ)*R^2 := by
    simpa using Finset.sum_le_sum (s:=S) (fun i _ => pow_le_pow_left₀ lpNorm_nonneg (bound i) 2)
  let Z := ∑ i ∈ S, U i
  have mem : MemLp Z (.ofReal p) P := memLp_finsetSum' S (fun i _ => lp i)
  have size : lpNorm Z (.ofReal p) P ≤ 2*Real.sqrt p*R*Real.sqrt S.card := by
    apply hs.trans
    grw [sq,Real.sqrt_mul (Nat.cast_nonneg S.card),Real.sqrt_sq rp.le]
    exact le_of_eq (by ring)
  have pp : 0 < p := by linarith
  have card : 0 < S.card := Finset.card_pos.mpr nonempty
  have pos : 0 < 2*Real.sqrt p*R*Real.sqrt S.card := by positivity
  have normBound : eLpNorm Z (.ofReal p) P ≤ ENNReal.ofReal (2*Real.sqrt p*R*Real.sqrt S.card) := by
    apply (ENNReal.le_ofReal_iff_toReal_le mem.2.ne pos.le).mpr
    rwa [toReal_eLpNorm mem.1]
  let E (i : ι) := {w | R < ‖J i w‖}
  have sub : {w | Real.exp 1*(2*Real.sqrt p*R*Real.sqrt S.card) < ‖∑ i ∈ S, J i w‖} ⊆
      (⋃ i ∈ S, E i) ∪ {w | Real.exp 1*(2*Real.sqrt p*R*Real.sqrt S.card) < ‖Z w‖} := by
    intro w bad
    by_cases ex : w ∈ ⋃ i ∈ S, E i
    · exact Or.inl ex
    apply Or.inr
    have good (i : ι) (hi : i ∈ S) : ‖J i w‖ ≤ R := by
      by_contra! large
      exact ex (mem_iUnion₂.mpr ⟨i,hi,large⟩)
    change _ < ‖(∑ i ∈ S, U i) w‖
    rw [Finset.sum_apply]
    exact (Finset.sum_congr rfl fun i hi => (show U i w = J i w from if_pos (good i hi))) ▸ bad
  exact (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add
    (measure_biUnion_finset_le S E) (exp_tail_of_Lp mem.1 pp pos normBound)))

end Capacity.Paper62
