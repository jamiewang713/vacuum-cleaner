import Paper62.IntervalJoin
import Paper62.SuccessiveSphereExits

/-! The k natural joins in the fixed-horizon comparison, including the remainder. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Capacity.Paper62

/-- At most one join is used per completed block. The last comparison tests
only the available part of the next block, including at the terminal horizon. -/
theorem consecutive_blocks_prefix_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : Ω → Configuration d) (P : Measure (ℕ → Ω)) (s b k n : ℕ)
    {r R : ℝ} (r₀ : 0 ≤ r) (η δ : ℝ≥0∞)
    (joins : ∀ i ≤ k, 0 < i → P {w | ∃ j ≤ min b (n-i*b), r < ‖intervalJoin cfg s (i*b) j w‖} ≤ η)
    (blocks : ∀ i ≤ k, P {w | ∃ j ≤ b, R < ‖intervalEndpoint cfg (s+i*b) j w‖} ≤ δ) :
    let X (w : ℕ → Ω) (i : Fin k) := intervalEndpoint cfg (s+i.val*b) b w
    P {w | ∃ i ≤ k, ∃ j ≤ b, i*b+j ≤ n ∧
      k*r+R < ‖intervalEndpoint cfg s (i*b+j) w-exitPrefixSum (X w) i‖} ≤
      (k+1:ℕ)*(η+δ) := by
  intro X
  let A (i : ℕ) := {w | 0 < i ∧ ∃ j ≤ min b (n-i*b), r < ‖intervalJoin cfg s (i*b) j w‖}
  let B (i : ℕ) := {w | ∃ j ≤ b, R < ‖intervalEndpoint cfg (s+i*b) j w‖}
  have charge (i : ℕ) (hi : i ≤ k) : P (A i ∪ B i) ≤ η+δ := by
    apply (measure_union_le ..).trans (add_le_add ?_ (blocks i hi))
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · simp [A]
    · exact (measure_mono (fun _ h => h.2 : A i ⊆ _)).trans (joins i hi pos)
  apply (measure_mono (t:=⋃ i ∈ Finset.range (k+1), A i ∪ B i) ?_).trans ((measure_biUnion_finset_le ..).trans ?_)
  · rintro w ⟨i,hi,j,hj,stop,far⟩
    by_contra miss
    have clean (l : ℕ) (hl : l ≤ k) : w ∉ A l ∪ B l :=
      fun bad => miss (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr (by omega),bad⟩)
    let Y (l v : ℕ) := intervalEndpoint cfg (s+l*b) v w
    let Z (t : ℕ) := intervalEndpoint cfg s t w
    let F (l : ℕ) := ∑ t ∈ Finset.range l, Y t b
    have error (l : ℕ) (hl : l ≤ k) (v : ℕ) (hv : v ≤ b) (endtime : l*b+v ≤ n) :
        ‖Z (l*b+v)-(F l+Y l v)‖ ≤ l*r := by
      induction l generalizing v with
      | zero => simp [Z,F,Y]
      | succ l ih =>
        have prev := ih (by omega) b le_rfl (by
          rw [← Nat.succ_mul]
          exact (Nat.le_add_right _ v).trans endtime)
        have join : ‖intervalJoin cfg s ((l+1)*b) v w‖ ≤ r := by
          by_contra! bad
          exact clean (l+1) hl (Or.inl ⟨by omega,v,le_min hv (by omega),bad⟩)
        have eq : Z ((l+1)*b+v)-(F (l+1)+Y (l+1) v) =
            intervalJoin cfg s ((l+1)*b) v w+(Z (l*b+b)-(F l+Y l b)) := by
          dsimp only [F,Z,Y,intervalJoin]
          rw [Finset.sum_range_succ,Nat.succ_mul]
          abel
        rw [eq]
        exact (norm_add_le ..).trans ((add_le_add join prev).trans_eq (by push_cast; ring))
    have curr : ‖Y i j‖ ≤ R := le_of_not_gt fun bad => clean i hi (Or.inr ⟨j,hj,bad⟩)
    have sum : exitPrefixSum (X w) i = F i := by
      unfold exitPrefixSum
      rw [Fin.sum_univ_eq_sum_range (fun t => if t < i then Y t b else 0),← Finset.sum_filter]
      dsimp only [F]
      congr 1
      ext t; simp; omega
    rw [sum] at far
    have eq : Z (i*b+j)-F i = (Z (i*b+j)-(F i+Y i j))+Y i j := by abel
    exact far.not_ge (eq ▸ (norm_add_le ..).trans ((add_le_add (error i hi j hj stop) curr).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) r₀) le_rfl)))
  · simpa [nsmul_eq_mul,mul_add] using Finset.sum_le_sum (s:=Finset.range (k+1)) (fun i hi => charge i (by have := Finset.mem_range.mp hi; omega))

end Capacity.Paper62
