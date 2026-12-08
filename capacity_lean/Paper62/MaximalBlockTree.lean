import Paper62.DyadicJoinTreeTail
import Paper62.FreshLeafSum
import Paper62.SlabPrefixGrid

/-! The full path inside a block, including the last incomplete leaf. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {cfg : Ω → Configuration d}

/-- A single maximal block estimate in terms of the ordinary node exceptions
at lengths from h through the size of the block, and the actual leaf variance. -/
theorem maximal_block_of_join_tails (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (s k h : ℕ) (hh : 0 < h) {z r : ℝ} (hz : 0 < z) (p₂ : 2 ≤ z^2) (rp : 0 < r)
    (η : ℝ≥0∞) (node : ∀ u a b : ℕ, h ≤ a+b → a+b ≤ 2^k*h →
      (Measure.infinitePi (fun _ : ℕ => μ)) {w | r < ‖intervalJoin cfg u a b w‖} ≤ η) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let K : ℕ := 2^k
    let R := 2*unitVolumeRadius d*(h:ℝ)^2
    let V := ∫ Y, ‖Y h‖^2 ∂poissonGreedyLaw μ cfg 0
    let A := Real.exp 1*(2*z*r*Real.sqrt K)
    let L := 8*Real.sqrt d*(Real.sqrt (K*V)*z+R*z^2)+R
    P {w | ∃ j ≤ K*h, k*A+L < ‖intervalEndpoint cfg s j w‖} ≤
      (K*h+1:ℕ)*(k*((K:ℝ≥0∞)*η+ENNReal.ofReal (Real.exp (-z^2)))) +
        ENNReal.ofReal (K*Real.exp (-((1-Real.log 2)*h))+2*d*(K+1:ℕ)*Real.exp (-z^2)) := by
  intro P K R V A L
  let B (j : ℕ) := {w | (k:ℝ)*A < ‖slabPrefixError cfg s h k j w‖}
  have one (j : ℕ) (within : j ≤ K*h) : P (B j) ≤ k*((K:ℝ≥0∞)*η+ENNReal.ofReal (Real.exp (-z^2))) := by
    let t (i : ℕ) := s+min (i*h) j
    have mono : Monotone t := fun i l il => Nat.add_le_add_left (min_le_min_right j (Nat.mul_le_mul_right h il)) _
    have tail (i m n : ℕ) (im : i<m) (mn : m<n) (nk : n≤K) :
        P {w | r < ‖intervalJoin cfg (t i) (t m-t i) (t n-t m) w‖} ≤ η := by
      by_cases empty : t n = t m
      · have zero (w : ℕ → Ω) : intervalEndpoint cfg (t i+(t m-t i)) 0 w = 0 := rfl
        have E : {w | r < ‖intervalJoin cfg (t i) (t m-t i) (t n-t m) w‖} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro w
          simp [empty,intervalJoin,zero,rp.le.not_gt]
        rw [E,measure_empty]; exact bot_le
      have ti := mono im.le
      have tm := mono mn.le
      have cut : m*h < j := by
        by_contra! ge
        have ge' := ge.trans (Nat.mul_le_mul_right h mn.le)
        exact empty (by simp [t,min_eq_right ge,min_eq_right ge'])
      have lo := Nat.mul_le_mul_right h (show i+1 ≤ m from im)
      rw [Nat.succ_mul] at lo
      have a : h ≤ t m-t i := by
        dsimp [t]
        rw [min_eq_left cut.le,min_eq_left (show i*h ≤ j by omega)]
        omega
      have stop : t n ≤ s+j := Nat.add_le_add_left (min_le_right _ _) _
      have start : s ≤ t i := Nat.le_add_right _ _
      change j ≤ 2^k*h at within
      exact node _ _ _ (by omega) (by omega)
    have tree := dyadic_join_tree_tail hp hc hd k K le_rfl t mono p₂ rp η tail
    simpa only [B,A,slabPrefixError,Pi.sub_apply,Finset.sum_apply,t,Nat.zero_mul,zero_min,Nat.add_zero,
      show min (2^k*h) j = j from min_eq_right within,Nat.add_sub_cancel_left,Real.sqrt_sq hz.le] using tree
  let E := {w | ∃ q<K, ∃ v≤h, L <
    ‖(∑ i ∈ Finset.range q, intervalEndpoint cfg (s+i*h) h w)+intervalEndpoint cfg (s+q*h) v w‖}
  have leaves : P E ≤ ENNReal.ofReal (K*Real.exp (-((1-Real.log 2)*h))+2*d*(K+1:ℕ)*Real.exp (-z^2)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [P,Measure.real,E,L,R,V,mul_assoc,mul_left_comm,mul_comm] using fresh_leaf_prefix_concentration hp hc hd s K h hh hz
  have sub : {w | ∃ j ≤ K*h, k*A+L < ‖intervalEndpoint cfg s j w‖} ⊆
      (⋃ j ∈ Finset.range (K*h+1), B j) ∪ E := by
    rintro w ⟨j,hj,far⟩
    obtain ⟨q,hq,v,hv,rfl⟩ := slab_block_of_le (show 0<K from Nat.two_pow_pos _) hh hj
    let j := q*h+v
    by_cases err : w ∈ B j
    · exact Or.inl (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),err⟩)
    apply Or.inr
    refine ⟨q,hq,v,hv,?_⟩
    have sum : exitPrefixSum (fun i : Fin K => intervalEndpoint cfg (s+i.val*h) h w) q =
        ∑ i ∈ Finset.range q, intervalEndpoint cfg (s+i*h) h w := by
      unfold exitPrefixSum
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < q then intervalEndpoint cfg (s+i*h) h w else 0),
        ← Finset.sum_filter]
      congr 1
      ext i; simp; omega
    have eq := full_prefix_sub_blocks cfg w s h k q v hq hv
    rw [sum] at eq
    have eq' : intervalEndpoint cfg s j w = slabPrefixError cfg s h k j w +
        ((∑ i ∈ Finset.range q, intervalEndpoint cfg (s+i*h) h w)+intervalEndpoint cfg (s+q*h) v w) := by
      dsimp only [j]; rw [sub_eq_iff_eq_add.mp eq]; abel
    by_contra! small
    exact far.not_ge (eq' ▸ (norm_add_le ..).trans (add_le_add (le_of_not_gt err) small))
  apply (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add ?_ leaves))
  apply (measure_biUnion_finset_le _ B).trans
  simpa using Finset.sum_le_sum (s:=Finset.range (K*h+1))
    (fun j hj => one j (by have := Finset.mem_range.mp hj; omega))

end Capacity.Paper62
