import Paper62.HilbertSumMoment
import Paper62.CutoffBlockFamily
import Paper62.OrdinaryJoinMoment

/-! Level-wise summation of joins on arbitrary deterministic partitions,
including partitions clipped at a prefix of a slab. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Function

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem partition_sum_bound (t : ℕ → ℕ) (ht : Monotone t)
    (U : ℕ → (ℕ → Ω) → Space d) (hm : ∀ i, Measurable (U i))
    (hdep : ∀ i w v, (∀ j ∈ Finset.Ico (t i) (t (i+1)), w j = v j) → U i w = U i v)
    {p R : ℝ} (hp : 2 ≤ p) (hR : 0 ≤ R) (n : ℕ)
    (hb : ∀ i < n, eLpNorm (U i) (.ofReal p) (Measure.infinitePi fun _ : ℕ => μ) ≤ .ofReal R)
    (hc : ∀ i < n, (∫ w, U i w ∂Measure.infinitePi fun _ : ℕ => μ) = 0) :
    lpNorm (∑ i ∈ Finset.range n, U i) (.ofReal p) (Measure.infinitePi fun _ : ℕ => μ) ≤
      2*Real.sqrt p*R*Real.sqrt n := by
  let P := Measure.infinitePi fun _ : ℕ => μ
  have hdis : Pairwise (Disjoint on fun i => Finset.Ico (t i) (t (i+1))) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro a hi hj
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi₂.not_ge ((ht (Nat.succ_le_of_lt h)).trans hj₁)
    · exact hj₂.not_ge ((ht (Nat.succ_le_of_lt h)).trans hi₁)
  have hind := iIndepFun_of_disjoint_innovations μ _ hdis U hm hdep
  have hmem (i : ℕ) (hi : i ∈ Finset.range n) : MemLp (U i) (.ofReal p) P :=
    ⟨(hm _).aestronglyMeasurable,(hb i (Finset.mem_range.mp hi)).trans_lt ENNReal.ofReal_lt_top⟩
  have hreal (i : ℕ) (hi : i ∈ Finset.range n) : lpNorm (U i) (.ofReal p) P ≤ R := by
    rw [← toReal_eLpNorm (hmem i hi).1]
    simpa only [ENNReal.toReal_ofReal hR] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb i (Finset.mem_range.mp hi))
  have hs : (∑ i ∈ Finset.range n, lpNorm (U i) (.ofReal p) P ^ 2) ≤ n*R^2 := by
    simpa using Finset.sum_le_sum (s := Finset.range n) fun i hi => pow_le_pow_left₀ lpNorm_nonneg (hreal i hi) 2
  apply (independent_hilbert_sum_Lp hp hind hm (Finset.range n) hmem
    (fun i hi => hc i (Finset.mem_range.mp hi))).trans
  grw [hs, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hR]
  exact le_of_eq (by ring)

/-- Endpoints of the fresh runs on the intervals between successive cuts. -/
def partitionEndpoint (config : Ω → Configuration d) (t : ℕ → ℕ) (i : ℕ) :
    (ℕ → Ω) → Space d := intervalEndpoint config (t i) (t (i+1)-t i)

private theorem cut_sum_pairs {A : Type*} [AddCommGroup A] (F : ℕ → A) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), F i = ∑ i ∈ Finset.range n, (F (2*i)+F (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ _ (2*n),
      ih,Finset.sum_range_succ]
    abel

private theorem dyadic_partition_bound {config : Ω → Configuration d}
    (hP : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {p R : ℝ} (hp : 2 ≤ p) (hR : 0 ≤ R) {N : ℕ}
    (hj : ∀ a l r, l+r ≤ N → eLpNorm (intervalJoin config a l r) (.ofReal p)
      (Measure.infinitePi fun _ : ℕ => μ) ≤ .ofReal R)
    (k : ℕ) (t : ℕ → ℕ) (ht : Monotone t) (hlen : t (2^k)-t 0 ≤ N) :
    lpNorm (intervalEndpoint config (t 0) (t (2^k)-t 0) -
      ∑ i ∈ Finset.range (2^k), partitionEndpoint config t i) (.ofReal p)
      (Measure.infinitePi fun _ : ℕ => μ) ≤ 6*Real.sqrt p*R*Real.sqrt (2^k : ℕ) := by
  let P := Measure.infinitePi fun _ : ℕ => μ
  induction k generalizing t with
  | zero => simp [partitionEndpoint]; positivity
  | succ k ih =>
    let n := 2^k
    let u (i : ℕ) := t (2*i)
    let X := partitionEndpoint config t
    let Y := partitionEndpoint config u
    let J (i : ℕ) := intervalJoin config (t (2*i)) (t (2*i+1)-t (2*i)) (t (2*i+2)-t (2*i+1))
    have hu : Monotone u := fun _ _ hij => ht (Nat.mul_le_mul_left 2 hij)
    have hpow : 2^(k+1) = 2*n := by dsimp [n]; ring
    have hmono (i : ℕ) : t (2*i) ≤ t (2*i+1) ∧ t (2*i+1) ≤ t (2*i+2) :=
      ⟨ht (by omega),ht (by omega)⟩
    have hpair (i : ℕ) : Y i = J i + (X (2*i) + X (2*i+1)) := by
      have ⟨h₁,h₂⟩ := hmono i
      funext w
      dsimp [Y,J,X,partitionEndpoint,intervalJoin,u]
      rw [show 2*(i+1)=2*i+2 by omega,show t (2*i+1)-t (2*i)+(t (2*i+2)-t (2*i+1)) = t (2*i+2)-t (2*i) by omega,
        Nat.add_sub_of_le h₁]
      abel
    have hmX (a l : ℕ) : Measurable (intervalEndpoint config a l) :=
      (measurable_pi_apply l).comp (measurable_intervalPath hc a)
    have hmJ (i : ℕ) : Measurable (J i) := ((hmX _ _).sub (hmX _ _)).sub (hmX _ _)
    have hlength (i : ℕ) (hi : i < n) :
        t (2*i+1)-t (2*i)+(t (2*i+2)-t (2*i+1)) ≤ N := by
      have ⟨h₁,h₂⟩ := hmono i
      have := ht (show 2*i+2 ≤ 2^(k+1) by omega)
      have := ht (Nat.zero_le (2*i))
      omega
    have hbound (i : ℕ) (hi : i < n) := hj (t (2*i)) _ _ (hlength i hi)
    have hdep (i : ℕ) (w v : ℕ → Ω) (h : ∀ j ∈ Finset.Ico (u i) (u (i+1)), w j = v j) :
        J i w = J i v := by
      have ⟨h₁,h₂⟩ := hmono i
      have hblock (a l : ℕ) (hl : t (2*i) ≤ a) (hr : a+l ≤ t (2*i+2)) :
          intervalEndpoint config a l w = intervalEndpoint config a l v := by
        apply intervalEndpoint_congr
        intro j hj
        apply h
        apply Finset.mem_Ico.mpr
        dsimp only [u]
        rw [show 2*(i+1)=2*i+2 by omega]
        omega
      dsimp only [J,intervalJoin]
      rw [hblock _ _ le_rfl (by omega),hblock _ _ le_rfl (by omega),hblock _ _ (by omega) (by omega)]
    have hs := partition_sum_bound u hu J hmJ hdep hp hR n hbound
      (fun i _ => (intervalJoin_centered hP hc hd _ _ _).2)
    have hm : MemLp (∑ i ∈ Finset.range n, J i) (.ofReal p) P := memLp_finsetSum' _ (fun i hi =>
      ⟨(hmJ i).aestronglyMeasurable,(hbound i (Finset.mem_range.mp hi)).trans_lt ENNReal.ofReal_lt_top⟩)
    have hcoarse := ih u hu (by simpa only [u,hpow,Nat.mul_zero] using hlen)
    let Z := intervalEndpoint config (t 0) (t (2*n)-t 0)
    change lpNorm (Z-∑ i ∈ Finset.range n,Y i) _ P ≤ _ at hcoarse
    have he : Z-∑ i ∈ Finset.range (2*n), X i =
        (Z-∑ i ∈ Finset.range n,Y i) + ∑ i ∈ Finset.range n,J i := by
      simp only [hpair,Finset.sum_add_distrib,cut_sum_pairs X n]
      abel
    rw [hpow]
    change lpNorm (Z-∑ i ∈ Finset.range (2*n),X i) _ P ≤ _
    rw [he]
    apply (lpNorm_add_le' hm (ENNReal.one_le_ofReal.mpr (by linarith))).trans
    apply (add_le_add hcoarse hs).trans
    change 6*Real.sqrt p*R*Real.sqrt (n : ℝ)+2*Real.sqrt p*R*Real.sqrt (n : ℝ) ≤
      6*Real.sqrt p*R*Real.sqrt ((2*n : ℕ) : ℝ)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hroot : (8 : ℝ) ≤ 6*Real.sqrt 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_nonneg 2,sq_nonneg (Real.sqrt 2-4/3)]
    have hn : 0 ≤ Real.sqrt p*R*Real.sqrt (n : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hroot hn]

private theorem endpoint_memLp {config : Ω → Configuration d} (hP : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) (s j : ℕ) :
    MemLp (intervalEndpoint config s j) (.ofReal p) (Measure.infinitePi fun _ : ℕ => μ) :=
  ⟨((measurable_pi_apply j).comp (measurable_intervalPath hc s)).aestronglyMeasurable,
    (intervalEndpoint_Lp hP hc hd s j j le_rfl hp).trans_lt ENNReal.ofReal_lt_top⟩

/-- The fixed-prefix slab comparison in Section 2.3. The cuts may repeat,
so clipping all cuts at any deterministic prefix is allowed. -/
theorem dyadic_partition_join_Lp_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      ∀ (k : ℕ) (t : ℕ → ℕ), Monotone t → t (2^k)-t 0 ≤ N →
      ∀ p : ℝ, 2 ≤ p → p ≤ 100*Real.log (4*N)^2 →
      eLpNorm (intervalEndpoint config (t 0) (t (2^k)-t 0) -
        ∑ i ∈ Finset.range (2^k), partitionEndpoint config t i) (.ofReal p)
        (Measure.infinitePi fun _ : ℕ => μ) ≤ .ofReal (216*a*p*Real.sqrt p*Real.sqrt (2^k : ℕ)) := by
  obtain ⟨h₀,hpos,hjoin⟩ := ordinary_join_Lp_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ h₁p hh α hα hα₁
  filter_upwards [hjoin h₁ h₁p hh α hα hα₁,eventually_ge_atTop 1] with d hj hd
  intro Ω _ μ _ config hP hc a N k t ht hlen p hp hup
  have ha : 0 < a := unitVolumeRadius_pos d
  have hR : 0 ≤ 36*a*p := mul_nonneg (by positivity) (by linarith)
  have h := dyadic_partition_bound hP hc hd hp hR (N := N)
    (fun s l r h => hj hP hc s l r h p hp hup) k t ht hlen
  have hm := (endpoint_memLp hP hc hd hp (t 0) (t (2^k)-t 0)).sub
    (memLp_finsetSum' (Finset.range (2^k)) (f := partitionEndpoint config t)
      (fun i _ => endpoint_memLp hP hc hd hp _ _))
  rw [← ofReal_lpNorm hm]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans_eq (by ring)

private theorem diffusive_endpoint {config : Ω → Configuration d} (hP : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) {N : ℕ}
    (hj : ∀ a l r, l+r ≤ N → eLpNorm (intervalJoin config a l r) (.ofReal p)
      (Measure.infinitePi fun _ : ℕ => μ) ≤ .ofReal (36*unitVolumeRadius d*p)) (j : ℕ) (hjN : j ≤ N) :
    eLpNorm (intervalEndpoint config 0 j) (.ofReal p) (Measure.infinitePi fun _ : ℕ => μ) ≤
      .ofReal (360*unitVolumeRadius d*p*Real.sqrt p*Real.sqrt j) := by
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  have hp₀ : 0 ≤ p := by linarith
  rcases eq_or_ne j 0 with rfl | hj₀
  · simpa using intervalEndpoint_Lp hP hc hd 0 0 0 le_rfl hp
  let k := (Nat.log 2 j)+1
  let n := 2^k
  let t (i : ℕ) := min i j
  have ht : Monotone t := fun _ _ hi => min_le_min_right _ hi
  have hjn : j ≤ n := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).le
  have hnj : n ≤ 2*j := by
    dsimp [n,k]
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hj₀)
  have h₀ : t 0 = 0 := Nat.zero_min j
  have hn : t n = j := min_eq_right hjn
  let P := Measure.infinitePi fun _ : ℕ => μ
  let U := partitionEndpoint config t
  let X := intervalEndpoint config 0 j
  have mU (i : ℕ) : Measurable (U i) := (measurable_pi_apply _).comp (measurable_intervalPath hc _)
  have hmem (i : ℕ) : MemLp (U i) (.ofReal p) P := endpoint_memLp hP hc hd hp _ _
  have hsum := memLp_finsetSum' (Finset.range n) (fun i _ => hmem i)
  have hdep (i : ℕ) (w v : ℕ → Ω) (h : ∀ l ∈ Finset.Ico (t i) (t (i+1)), w l = v l) :
      U i w = U i v := by
    apply intervalEndpoint_congr
    intro l hl
    exact h _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  have hbound (i : ℕ) (_hi : i < n) : eLpNorm (U i) (.ofReal p) P ≤ .ofReal (12*a*p) := by
    have hlen : t (i+1)-t i ≤ 1 := by dsimp only [t]; omega
    apply (intervalEndpoint_Lp hP hc hd _ _ 1 hlen hp).trans
    apply ENNReal.ofReal_le_ofReal
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow : (1+p)^((d : ℝ)⁻¹) ≤ 1+p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ 1+p) (inv_le_one_of_one_le₀ hd₁)
    change 8*(1 : ℕ)*a*((1 : ℕ)+p)^((d : ℝ)⁻¹) ≤ _
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hpow ha.le,mul_le_mul_of_nonneg_left hp ha.le]
  have hs := partition_sum_bound t ht U mU hdep hp (by positivity : 0 ≤ 12*a*p) n hbound
    (fun i _ => (intervalEndpoint_integrable_centered hP hc hd _ _).2)
  have he := dyadic_partition_bound hP hc hd hp (by positivity : 0 ≤ 36*a*p) hj k t ht
    (by change t n-t 0 ≤ N; simpa only [hn,h₀,Nat.sub_zero] using hjN)
  change lpNorm (intervalEndpoint config (t 0) (t n-t 0)-∑ i ∈ Finset.range n,U i) _ P ≤ _ at he
  rw [h₀,hn,Nat.sub_zero] at he
  rw [← ofReal_lpNorm (endpoint_memLp hP hc hd hp 0 j)]
  apply ENNReal.ofReal_le_ofReal
  have htri := lpNorm_le_lpNorm_add_lpNorm_sub' (f := X) hsum (ENNReal.one_le_ofReal.mpr (by linarith))
  have hroot : Real.sqrt (n : ℝ) ≤ (3/2)*Real.sqrt j := by
    have h := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (2*j : ℕ) by exact_mod_cast hnj)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),sq_nonneg (Real.sqrt 2-3/2),Real.sqrt_nonneg 2] : Real.sqrt 2 ≤ 3/2) (Real.sqrt_nonneg _))
  apply htri.trans ((add_le_add hs he).trans ?_)
  change 2*Real.sqrt p*(12*a*p)*Real.sqrt (n : ℝ)+6*Real.sqrt p*(36*a*p)*Real.sqrt (n : ℝ) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ a*p*Real.sqrt p by positivity)]

/-- Equation (2.7) for the original Poisson greedy path, including time zero.
The coordinates are in physical units. -/
theorem ordinary_diffusive_Lp_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config →
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      ∀ j : ℕ, j ≤ N → ∀ p : ℝ, 2 ≤ p → p ≤ 100*Real.log (4*N)^2 →
      eLpNorm (fun w : Path d => w j) (.ofReal p) (poissonGreedyLaw μ config 0) ≤
        .ofReal (360*a*p*Real.sqrt p*Real.sqrt j) := by
  obtain ⟨h₀,hpos,hjoin⟩ := ordinary_join_Lp_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ h₁p hh α hα hα₁
  filter_upwards [hjoin h₁ h₁p hh α hα hα₁,eventually_ge_atTop 1] with d hj hd
  intro Ω _ μ config hP a N j hjN p hp hup
  let := hP.completion.isProbabilityMeasure
  have hc := hP.configuration_measurable_completion
  have h := diffusive_endpoint hP.completion hc hd hp (fun s l r h => hj hP.completion hc s l r h p hp hup) j hjN
  have hm : MeasurePreserving (intervalPath (Ω := NullMeasurableSpace Ω μ) config 0)
      (Measure.infinitePi fun _ : ℕ => μ.completion) (poissonGreedyLaw μ config 0) :=
    ⟨measurable_intervalPath (Ω := NullMeasurableSpace Ω μ) hc 0,
      (intervalPath_law hP.completion hc hd 0).trans (congrFun hP.poissonGreedyLaw_completion 0)⟩
  rw [← eLpNorm_comp_measurePreserving (g := fun w : Path d => w j) (measurable_pi_apply j).aestronglyMeasurable hm]
  exact h

end Capacity.Paper62
