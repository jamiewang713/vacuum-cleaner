import Paper62.FreeCoreWindow

/-! Transfer of the entire relaxation quota to the ordinary full-space history. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

def freeRelaxationWindow (W : Path d) (b s₀ δ : ℝ) (u L : ℕ) : Prop :=
  (∀ j < L, dist (W (u+j)) (W (u+j+1)) ≤ 4*max s₀ (⌈b^δ⌉₊:ℝ)) ∧
  min L ⌈0.9*(L:ℝ)+1⌉₊ ≤ ((Finset.range L).filter fun j => ∀ s, s₀ ≤ s →
    protectedMass univ (freeQuery W) (u+j+1) (ball (W (u+j+1)) s) ≤ ENNReal.ofReal (s^6)).card

theorem free_window_of_projected {S : Set (Space d)} (start o : Space d) (hd : 25 ≤ d)
    {b s₀ δ : ℝ} {N u L : ℕ} (hb : 1 ≤ b) (hlen : u+L ≤ N)
    (vol : freshVolumeSum S start N ≤ 2*N) (growth : (N:ℝ)*2^d*(2*N+1)+N ≤ b^6) :
    let W := greedyPath S start
    let tr := fun i => (freeQuery W i).project (ball o (4*b))
    relaxationWindow o b s₀ δ tr u L → freeRelaxationWindow W b s₀ δ u L := by
  intro W tr good
  have landed (j : ℕ) {w : Space d} (hit : (tr (u+j)).discovery = some w) : W (u+j+1) = w := by
    change (if W (u+j+1) ∈ ball o (4*b) then some (W (u+j+1)) else none) = some w at hit
    split at hit
    · exact Option.some.inj hit
    · contradiction
  constructor
  · intro j hj
    obtain ⟨w,_,hit,jump⟩ := good.1 j hj
    change dist (W (u+j)) w ≤ _ at jump
    simpa only [← landed j hit] using jump
  · apply good.2.trans (Finset.card_le_card ?_)
    intro j hj
    obtain ⟨range,w,hit,small⟩ := Finset.mem_filter.mp hj
    have hj := Finset.mem_range.mp range
    have hw : W (u+j+1) ∈ ball o (2*b) := by
      obtain ⟨v,hv,h,_⟩ := good.1 j hj
      exact (landed j h).symm ▸ hv
    refine Finset.mem_filter.mpr ⟨range,?_⟩
    intro s hs
    by_cases sb : s ≤ b
    · rw [← free_core_mass o _ hb hw sb]
      simpa only [← landed j hit] using small s ⟨hs,sb⟩
    · have large := free_full_mass_bound hd S start N vol (u+j+1) (by omega) (ball (W (u+j+1)) s)
      exact large.trans (ENNReal.ofReal_le_ofReal (growth.trans (pow_le_pow_left₀ (by linarith) (le_of_not_ge sb) 6)))

end Capacity.Paper62
