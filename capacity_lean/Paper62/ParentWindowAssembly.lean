import Paper62.ParentWindowConfinement
import Paper62.ParentChildRelaxation
import Paper62.ParentWindowScan

/-! From a bound on exceptional core visits to both clauses of a parent H2
window, on the actual trace and with the final spending query included. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

def exceptionalChild (b : Space d) (r s₀ δ : ℝ) (L stop : ℕ) (tr : ℕ → ProtectedQuery d) : Prop :=
  (fun i => (tr i).project (ball b (4*r)))∈failedCoreWindow b r s₀ δ L ∨
    ∃ k<stop, ⌈r^2*(Real.log r)^3⌉₊≤protectedCount tr k (ball b r)

/-- The visit count counts indices once even when several exceptional child
cores contain the same center. -/
theorem parent_window_of_exceptional_visits {o : Space d} {R s₀ δ : ℝ} {tr : ℕ → ProtectedQuery d}
    {N L u : ℕ} (G : Finset (Space d))
    (hr : 1≤(⌈R^δ⌉₊:ℝ)) (ratio : 1000*(⌈R^δ⌉₊:ℝ)≤R)
    (central : ∀ b∈G, b∈ball o (1.2*R))
    (cover : ∀ x∈closedBall o (R+4*(⌈R^δ⌉₊:ℝ)*N), ∃ b∈G, x∈ball b (⌈R^δ⌉₊:ℝ))
    (conf : confinedParentWindows o R ⌈R^δ⌉₊ N tr)
    (good : tr∉failedLargeBall o R ⌈R^δ⌉₊)
    (start : (tr u).center∈ball o R)
    (spend : ∀ k<u+N, protectedCount tr k (ball o R)<⌈R^2*(Real.log R)^3⌉₊)
    (long : 10≤L)
    (budget : (((Finset.range N).filter (fun j => ∃ b∈G, (tr (u+j)).center∈ball b (⌈R^δ⌉₊:ℝ) ∧
      exceptionalChild b ⌈R^δ⌉₊ s₀ δ L (u+N) tr)).card+L+1)*(L+1)≤N) :
    relaxationWindow o R s₀ δ tr u N := by
  let r : ℝ := ⌈R^δ⌉₊
  obtain ⟨centers,jumps⟩ := conf u start spend
  constructor
  · intro j hj
    obtain ⟨w,hw,hit,_,jump⟩ := jumps j hj
    exact ⟨w,hw,hit,jump.le.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))⟩
  · let bad (j : ℕ) := ¬∃ b∈G, (tr (u+j)).center∈ball b r ∧ ¬exceptionalChild b r s₀ δ L (u+N) tr
    let : DecidablePred bad := fun j => Classical.propDecidable (bad j)
    have sub : (Finset.range N).filter bad ⊆ (Finset.range N).filter
        (fun j => ∃ b∈G, (tr (u+j)).center∈ball b r ∧ exceptionalChild b r s₀ δ L (u+N) tr) := by
      intro j h
      obtain ⟨range,excluded⟩ := Finset.mem_filter.mp h
      have le := (Finset.mem_range.mp range).le
      have dist := (centers j le).1
      obtain ⟨b,hb,contains⟩ := cover _ (mem_closedBall.mpr (dist.trans (by
        gcongr)))
      exact Finset.mem_filter.mpr ⟨range,b,hb,contains,Classical.byContradiction fun neg => excluded ⟨b,hb,contains,neg⟩⟩
    have scan := parent_window_scan (fun j => parentRelaxedLanding o R s₀ tr (u+j)) bad N L long
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card sub) _) _)).trans budget) (by
        intro a fit ok
        obtain ⟨b,hb,inCore,eligible⟩ := Classical.not_not.mp ok
        have tests := not_or.mp (show ¬(_ ∨ _) from eligible)
        have unspent (k : ℕ) (hk : k<u+a+L) : protectedCount tr k (ball b r)<⌈r^2*(Real.log r)^3⌉₊ :=
          lt_of_not_ge fun ge => tests.2 ⟨k,by omega,ge⟩
        simpa only [Nat.add_assoc] using child_window_parent_quota hr ratio (central b hb) inCore unspent
          (fun k hk => spend k (by omega)) tests.1 good)
    apply (min_le_right N _).trans (scan.trans_eq ?_)
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    rfl

end Capacity.Paper62

