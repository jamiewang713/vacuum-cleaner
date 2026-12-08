import Paper62.JoinLevelConcentration
import Paper62.DyadicJoinMoment

/-! Telescoping all internal levels, allowing repeated cuts after a prefix ends. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Function
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {cfg : Ω → Configuration d}

/-- From a uniform exception for each relevant node, bound the difference between
the full endpoint and the sum of the fresh leaves. Only disjoint intervals
within one level use independence. -/
theorem dyadic_join_tree_tail (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (k M : ℕ) (hM : 2^k ≤ M) (t : ℕ → ℕ) (ht : Monotone t)
    {p R : ℝ} (p₂ : 2 ≤ p) (rp : 0 < R) (η : ℝ≥0∞)
    (node : ∀ i j l : ℕ, i < j → j < l → l ≤ 2^k →
      (Measure.infinitePi (fun _ : ℕ => μ))
        {w | R < ‖intervalJoin cfg (t i) (t j-t i) (t l-t j) w‖} ≤ η) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := Real.exp 1*(2*Real.sqrt p*R*Real.sqrt M)
    P {w | k*A < ‖intervalEndpoint cfg (t 0) (t (2^k)-t 0) w -
      ∑ i ∈ Finset.range (2^k), partitionEndpoint cfg t i w‖} ≤
      k*((M:ℝ≥0∞)*η+ENNReal.ofReal (Real.exp (-p))) := by
  intro P A
  induction k generalizing t with
  | zero => simp [partitionEndpoint]
  | succ k ih =>
    let n := 2^k
    let u (i : ℕ) := t (2*i)
    let a (i : ℕ) := t (2*i+1) - u i
    let b (i : ℕ) := u (i+1) - t (2*i+1)
    let J (i : ℕ) := intervalJoin cfg (u i) (a i) (b i)
    have hn : 0 < n := by dsimp [n]; positivity
    have pow : 2^(k+1) = 2*n := by dsimp [n]; ring
    have size : n ≤ M := by omega
    have hu : Monotone u := fun i j le => ht (Nat.mul_le_mul_left 2 le)
    have cuts (i : ℕ) : u i ≤ t (2*i+1) ∧ t (2*i+1) ≤ u (i+1) :=
      ⟨ht (by omega),ht (by change 2*i+1 ≤ 2*(i+1); omega)⟩
    have endpt (i : ℕ) : u i + a i + b i = u (i+1) := by
      obtain ⟨h₁,h₂⟩ := cuts i
      dsimp only [a,b]
      omega
    have dis : Pairwise (Disjoint on fun i => Finset.Ico (u i) (u i+a i+b i)) := by
      intro i j ne
      change Disjoint (Finset.Ico _ _) (Finset.Ico _ _)
      rw [endpt,endpt]
      apply Finset.disjoint_left.mpr
      intro x hi hj
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
      rcases lt_or_gt_of_ne ne with less | more
      · exact hi₂.not_ge ((hu less).trans hj₁)
      · exact hj₂.not_ge ((hu more).trans hi₁)
    have pair (i : ℕ) (w : ℕ → Ω) : partitionEndpoint cfg u i w =
        J i w + (partitionEndpoint cfg t (2*i) w + partitionEndpoint cfg t (2*i+1) w) := by
      have ⟨h₁,h₂⟩ := cuts i
      have len : a i+b i = u (i+1)-u i := by dsimp only [a,b]; omega
      have mid : u i+a i = t (2*i+1) := Nat.add_sub_of_le h₁
      dsimp only [J,intervalJoin]
      rw [len,mid]
      dsimp only [partitionEndpoint,u,a,b]
      rw [show 2*(i+1) = 2*i+1+1 by omega]
      abel
    have fold (w : ℕ → Ω) (l : ℕ) :
        (∑ i ∈ Finset.range l, partitionEndpoint cfg u i w) =
          (∑ i ∈ Finset.range l, J i w) + ∑ i ∈ Finset.range (2*l), partitionEndpoint cfg t i w := by
      induction l with
      | zero => simp
      | succ l prev =>
        rw [show 2*(l+1)=2*l+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
          Finset.sum_range_succ _ (2*l+1),Finset.sum_range_succ _ (2*l),prev,pair]
        abel
    let full := intervalEndpoint cfg (t 0) (t (2*n)-t 0)
    let coarse (w : ℕ → Ω) := full w - ∑ i ∈ Finset.range n, partitionEndpoint cfg u i w
    let layer (w : ℕ → Ω) := ∑ i ∈ Finset.range n, J i w
    have coarseTail : P {w | (k:ℝ)*A < ‖coarse w‖} ≤
        k*((M:ℝ≥0∞)*η+ENNReal.ofReal (Real.exp (-p))) := by
      apply ih size u hu
      intro i j l ij jl lim
      exact node (2*i) (2*j) (2*l) (by omega) (by omega) (by change l ≤ n at lim; omega)
    have bound := ordinary_join_level_tail hp hc hd u a b dis (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne') p₂ rp
    have layerTail : P {w | A < ‖layer w‖} ≤ M*η+ENNReal.ofReal (Real.exp (-p)) := by
      apply (measure_mono ?_).trans (bound.trans (add_le_add ?_ le_rfl))
      · intro w bad
        change A < ‖layer w‖ at bad
        change Real.exp 1*(2*Real.sqrt p*R*Real.sqrt (Finset.range n).card) < ‖layer w‖
        apply lt_of_le_of_lt _ bad
        dsimp only [A]
        rw [Finset.card_range]
        gcongr
      · have costs (i : ℕ) (hi : i ∈ Finset.range n) :
            P {w | R < ‖J i w‖} ≤ η := by
          have hi' := Finset.mem_range.mp hi
          exact node (2*i) (2*i+1) (2*(i+1)) (by omega) (by omega) (by omega)
        exact (Finset.sum_le_sum costs).trans (by simp; gcongr)
    have sub : {w | (k+1:ℕ)*A < ‖full w - ∑ i ∈ Finset.range (2*n), partitionEndpoint cfg t i w‖} ⊆
        {w | (k:ℝ)*A < ‖coarse w‖} ∪ {w | A < ‖layer w‖} := by
      intro w hw
      change ((k+1:ℕ):ℝ)*A < ‖full w - ∑ i ∈ Finset.range (2*n), partitionEndpoint cfg t i w‖ at hw
      by_contra outside
      have c : ‖coarse w‖ ≤ k*A := le_of_not_gt fun bad => outside (Or.inl bad)
      have l : ‖layer w‖ ≤ A := le_of_not_gt fun bad => outside (Or.inr bad)
      have eq : full w - ∑ i ∈ Finset.range (2*n), partitionEndpoint cfg t i w = coarse w + layer w := by
        dsimp only [coarse,layer]; rw [fold]; abel
      apply hw.not_ge
      rw [eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (norm_add_le ..).trans (add_le_add c l)
    rw [pow]
    apply (measure_mono sub).trans ((measure_union_le ..).trans ((add_le_add coarseTail layerTail).trans_eq ?_))
    rw [Nat.cast_succ,add_mul,one_mul]

end Capacity.Paper62
