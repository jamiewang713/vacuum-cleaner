import Paper62.BufferedGridGeometry
import Paper62.BufferedExposure

/-! Charging the grid points that qualify at a partial history to
discoveries and first-exposed volume on the original play. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62

def gridNeighborhood {d : ℕ} (S : Finset (GridIndex d)) := ⋃ k ∈ S, ball (capacityGridPoint k) 4

private theorem measurableSet_gridNeighborhood {d : ℕ} (S : Finset (GridIndex d)) :
    MeasurableSet (gridNeighborhood S) := S.measurableSet_biUnion fun _ _ => measurableSet_ball

theorem grid_charge_measure {d : ℕ} (hd : 0 < d) (S : Finset (GridIndex d)) (η : Measure (Space d))
    {v : ℝ≥0∞} (h : ∀ k ∈ S, v ≤ η (ball (capacityGridPoint k) 4)) :
    S.card*v ≤ ENNReal.ofReal ((1+16*Real.sqrt d)^d) * η (gridNeighborhood S) := by
  let B (k : GridIndex d) := ball (capacityGridPoint k) 4
  let Y := gridNeighborhood S
  let f k := (B k).indicator fun _ => (1:ℝ≥0∞)
  have mb (k) : MeasurableSet (B k) := measurableSet_ball
  have mf k : Measurable (f k) := measurable_const.indicator (mb k)
  have sub k (hk : k ∈ S) : B k ⊆ Y := subset_iUnion_of_subset k (subset_iUnion_of_subset hk Subset.rfl)
  have prob k (hk : k ∈ S) : ∫⁻ w, f k w ∂η.restrict Y = η (B k) := by
    simp only [f,lintegral_indicator_const (mb k),one_mul,Measure.restrict_apply (mb k),inter_eq_left.mpr (sub k hk)]
  calc
    _ = ∑ _k ∈ S, v := by simp
    _ ≤ ∑ k ∈ S, ∫⁻ w, f k w ∂η.restrict Y := Finset.sum_le_sum fun k hk => (h k hk).trans_eq (prob k hk).symm
    _ = ∫⁻ w, ∑ k ∈ S, f k w ∂η.restrict Y := (lintegral_finsetSum S fun k _ => mf k).symm
    _ ≤ ∫⁻ _w, ENNReal.ofReal ((1+16*Real.sqrt d)^d) ∂η.restrict Y := by
      apply lintegral_mono
      intro w
      simp only [f,indicator_apply,Finset.sum_boole]
      simpa only [ENNReal.ofReal_natCast,B] using ENNReal.ofReal_le_ofReal (capacityGrid_overlap hd S w)
    _ = _ := by simp [Y]

def bufferedLevelGrid {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (cfg : Ω → Configuration d)
    (D U : Set (Space d)) (x : Space d) (r : ℝ) (A : Set (Space d)) (m H : ℕ) (p : ℝ≥0∞) :=
  (capacityGrid x r).filter fun k => capacityGridPoint k ∈ cthickening 1 A ∧
    p ≤ bufferedEscapeProbability μ cfg D U (ball x (3*r)) A m H (capacityGridPoint k)

namespace ProtectedPolicy
variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {D : Set (Space d)}

private theorem partial_ball_witness (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (l : ℝ) (z : Space d) (hz : z ∈ cthickening 1 (π.partialHistory e q n l)) :
    (∃ k ≤ n, (π.queryTrace e q k).center ∈ ball z 4) ∨
      ∃ b : Space d, ball b (1/4) ⊆ ball z 4 ∧ ball b (1/4) ∩ closure D ⊆ π.partialHistory e q n l := by
  let F := π.partialHistory e q n l
  have ht : z ∈ thickening (11/10) F := cthickening_subset_thickening' (by norm_num) (by norm_num) F hz
  obtain ⟨y,hy,hdist⟩ := (mem_thickening_iff_exists_edist_lt F z).mp ht
  have hzy : dist z y < 11/10 := by simpa only [edist_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] using hdist
  have ballCase (k : ℕ) (hk : k ≤ n) (r : ℝ) (hy : y ∈ closedBall (π.queryTrace e q k).center r)
      (inc : closure D ∩ closedBall (π.queryTrace e q k).center r ⊆ F) :
      (∃ k ≤ n, (π.queryTrace e q k).center ∈ ball z 4) ∨
        ∃ b : Space d, ball b (1/4) ⊆ ball z 4 ∧ ball b (1/4) ∩ closure D ⊆ F := by
    rcases buffered_charge_ball z _ hy hzy with h|⟨b,h⟩
    · exact Or.inl ⟨k,hk,h⟩
    · exact Or.inr ⟨b,fun w hw => (h hw).2,fun w hw => inc ⟨hw.2,(h hw.1).1⟩⟩
  rcases hy with h|h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [history_apply_trace] at hi
    apply ballCase i i.2.le _ hi.2
    intro w hw
    exact Or.inl (mem_iUnion.mpr ⟨i,by rwa [history_apply_trace]⟩)
  · exact ballCase n le_rfl l h.2 subset_union_right

/-- A grid point with positive escape probability already has the collar
needed for the volume charge, even when the test ball crosses the boundary. -/
theorem buffered_escape_interior {μ : Measure Ω} {cfg : Ω → Configuration d}
    (law : UnitPoissonCountLaw μ cfg) {U Q F : Set (Space d)} (mU : MeasurableSet U)
    {m H : ℕ} (hH : 0 < H) {z : Space d} (hz : z ∈ cthickening 1 F)
    (prob : 0 < bufferedEscapeProbability μ cfg D U Q F m H z) : ball z 4 ⊆ D := by
  unfold bufferedEscapeProbability poissonGreedyLaw at prob
  rw [Measure.map_apply_of_aemeasurable (law.greedyPath_aemeasurable z)
    (measurableSet_bufferedEscapeEvent D mU Q F m H)] at prob
  obtain ⟨ω,hw⟩ := nonempty_of_measure_ne_zero prob.ne'
  change greedyPath (cfg ω).1 z ∈ bufferedEscapeEvent D U Q F m H at hw
  obtain ⟨out,inside⟩ := hw.1 0 hH
  have ne : z ≠ greedyPath (cfg ω).1 z (0+1) := fun he =>
    out (he ▸ cthickening_mono (by norm_num : (1:ℝ) ≤ 5) F hz : greedyPath (cfg ω).1 z (0+1) ∈ cthickening 5 F)
  have clear : z ∉ cthickening 5 Dᶜ := (inside (mem_ball_self (dist_pos.mpr ne))).2
  intro w near
  by_contra outside
  apply clear
  exact mem_cthickening_of_dist_le z w 5 _ outside (by rw [dist_comm]; linarith [mem_ball.mp near])

theorem buffered_level_grid_charge (μ : Measure Ω) (cfg : Ω → Configuration d) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hb : Bornology.IsBounded D) (U : Set (Space d)) (x : Space d) (r : ℝ)
    (law : UnitPoissonCountLaw μ cfg) (mU : MeasurableSet U) (m H : ℕ) (hH : 0 < H) (p : ℝ≥0∞) (pos : 0 < p) (e : E) (q : Configuration d)
    (n : ℕ) {l : ℝ} (hl : l ≤ (π.queryTrace e q n).radius) :
    let F := π.partialHistory e q n l
    let S := bufferedLevelGrid μ cfg D U x r F m H p
    let mark : QueryMark d E := fun k s => bufferedActive μ cfg D U x r m H p s.2 (π.action k s).1
    let T := markedTotals D mark (n+1) (e,π.history e q (n+1))
    (S.card:ℝ)*(1/(2*Real.sqrt d))^d ≤ (1+16*Real.sqrt d)^d*(1+T.2+T.1) := by
  intro F S mark T
  let Y := gridNeighborhood S
  have inBall (k : GridIndex d) (hk : k ∈ S) : ball (capacityGridPoint k) 4 ⊆ Y :=
    subset_iUnion_of_subset k (subset_iUnion_of_subset hk Subset.rfl)
  have yD : Y ⊆ D := by
    intro w hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp hw
    obtain ⟨hk,hw⟩ := mem_iUnion.mp hk
    obtain ⟨hz,prob⟩ := (Finset.mem_filter.mp hk).2
    exact buffered_escape_interior law mU hH hz (pos.trans_le prob) hw
  have active (k : ℕ) (s : ℝ)
      (hF : prospectiveSweep D (π.history e q k) (π.queryTrace e q k).center s ⊆ F) :
      Y ∩ closedBall (π.queryTrace e q k).center s ⊆ mark k (e,π.history e q k) := by
    rintro w ⟨hw,hb⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    obtain ⟨hj,hw⟩ := mem_iUnion.mp hj
    have hq := (Finset.mem_filter.mp hj).2.2
    refine ⟨j,(Finset.mem_filter.mp hj).1,hw,hq.trans (bufferedEscapeProbability_antitone μ cfg D U _ m H _ ?_)⟩
    rw [← π.queryTrace_center e q k]
    exact (union_subset_union_right _ (inter_subset_inter_right _ (closedBall_subset_closedBall
      ((dist_comm _ w).trans_le hb)))).trans hF
  have prior k (hk : k < n) := active k (π.queryTrace e q k).radius (by
    have hs := (π.completedSweep_history_mono e q (Nat.succ_le_of_lt hk)).trans (show completedSweep D (π.history e q n) ⊆ F from subset_union_left)
    change completedSweep D (Fin.snoc _ _) ⊆ F at hs
    rw [completedSweep_snoc] at hs
    exact hs)
  have hV := π.partial_exposure_volume hb e q Y yD mark n hl prior (active n l Subset.rfl)
  have hN := π.centers_le_marked_count e q Y yD mark n prior
  let c k := (π.queryTrace e q k).center
  let δ := ∑ k ∈ Finset.range (n+1), Measure.dirac (c k)
  let η := δ + volume.restrict F
  have hδ (B : Set (Space d)) (mB : MeasurableSet B) :
      δ B = (((Finset.range (n+1)).filter (fun k => c k ∈ B)).card : ℝ≥0∞) := by
    simp only [δ,Measure.finsetSum_apply,Measure.dirac_apply' _ mB,indicator_apply,Pi.one_apply,Finset.sum_boole]
  have hN' : (markedTotals D mark n (e,π.history e q n)).2 ≤ T.2 := by
    change _ ≤ (markedTotals D mark (n+1) (e,Fin.snoc _ _)).2
    rw [markedTotals_snoc]
    exact Nat.le_add_right ..
  have hmass : η Y ≤ ENNReal.ofReal (1+(T.2:ℝ)+T.1) := by
    rw [show η Y = δ Y + (volume.restrict F) Y from Measure.add_apply ..,
      hδ Y (measurableSet_gridNeighborhood S),Measure.restrict_apply (measurableSet_gridNeighborhood S),
      ENNReal.ofReal_add (by positivity) (markedTotals_volume_nonneg ..),ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg _),
      ENNReal.ofReal_one,ENNReal.ofReal_natCast]
    exact add_le_add (by exact_mod_cast hN.trans (Nat.add_le_add_left hN' 1)) hV
  have hsqrt : 1 ≤ Real.sqrt (d:ℝ) := (Real.one_le_sqrt).mpr (by exact_mod_cast hd)
  have hv : (1/(2*Real.sqrt d))^d ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have each (j : GridIndex d) (hj : j ∈ S) :
      ENNReal.ofReal ((1/(2*Real.sqrt d))^d) ≤ η (ball (capacityGridPoint j) 4) := by
    let B := ball (capacityGridPoint j) 4
    change _ ≤ δ B + (volume.restrict F) B
    rcases π.partial_ball_witness e q n l (capacityGridPoint j) (Finset.mem_filter.mp hj).2.1 with ⟨i,hi,hw⟩|⟨b,hb,hinc⟩
    · apply le_add_right
      rw [hδ B measurableSet_ball]
      have hn : 1 ≤ ((Finset.range (n+1)).filter (fun k => c k ∈ B)).card :=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hw⟩⟩
      exact (ENNReal.ofReal_le_ofReal hv).trans (by rw [ENNReal.ofReal_one]; exact_mod_cast hn)
    · apply le_add_left
      rw [Measure.restrict_apply measurableSet_ball]
      have he : ball b (1/4) ⊆ B ∩ F := fun w hw => ⟨hb hw,hinc ⟨hw,subset_closure (yD (inBall j hj (hb hw)))⟩⟩
      have hvol := ENNReal.ofReal_le_ofReal (quarter_ball_volume_lower hd b)
      rw [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne] at hvol
      exact hvol.trans (measure_mono he)
  have h := (grid_charge_measure hd S η each).trans (mul_le_mul_right hmass _)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (by positivity)] at h
  have hTv : 0 ≤ T.1 := markedTotals_volume_nonneg ..
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (1+16*Real.sqrt d)^d*(1+(T.2:ℝ)+T.1))).mp h

theorem buffered_level_card_le (μ : Measure Ω) (cfg : Ω → Configuration d) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hb : Bornology.IsBounded D) (U : Set (Space d)) (x : Space d) (r : ℝ)
    (law : UnitPoissonCountLaw μ cfg) (mU : MeasurableSet U) (m H : ℕ) (hH : 0 < H) {p : ℝ} (hp : 0 < p) (e : E) (q : Configuration d)
    (n : ℕ) {l : ℝ} (hl : l ≤ (π.queryTrace e q n).radius) {b : ℝ}
    (bound : let mark : QueryMark d E := fun k s => bufferedActive μ cfg D U x r m H (ENNReal.ofReal p) s.2 (π.action k s).1
             let T := markedTotals D mark (n+1) (e,π.history e q (n+1))
             p*(1+T.2+T.1) ≤ b) :
    ((bufferedLevelGrid μ cfg D U x r (π.partialHistory e q n l) m H (ENNReal.ofReal p)).card:ℝ) ≤
      (34*d)^d*b/p := by
  let a := 2*Real.sqrt (d:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hinv : (1/a)^d*a^d = 1 := by rw [← mul_pow]; simp [ha.ne']
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt (d:ℝ) ≤ d := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg d),sq_nonneg (Real.sqrt d-1)]
  have coeff : (1+16*Real.sqrt d)^d*a^d ≤ (34*(d:ℝ))^d := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (by positivity) ha.le)
    dsimp [a]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]
  let mark : QueryMark d E := fun k s => bufferedActive μ cfg D U x r m H (ENNReal.ofReal p) s.2 (π.action k s).1
  let T := markedTotals D mark (n+1) (e,π.history e q (n+1))
  let S := bufferedLevelGrid μ cfg D U x r (π.partialHistory e q n l) m H (ENNReal.ofReal p)
  change p*(1+T.2+T.1) ≤ b at bound
  have hV : 0 ≤ T.1 := markedTotals_volume_nonneg ..
  have ch : (S.card:ℝ)*(1/a)^d ≤ (1+16*Real.sqrt d)^d*(1+T.2+T.1) :=
    π.buffered_level_grid_charge μ cfg hd hb U x r law mU m H hH _ (ENNReal.ofReal_pos.mpr hp) e q n hl
  have hc : (S.card:ℝ) ≤ (34*d)^d*(1+T.2+T.1) := calc
    _ = ((S.card:ℝ)*(1/a)^d)*a^d := by rw [mul_assoc,hinv,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right ch (pow_nonneg ha.le d)
    _ = ((1+16*Real.sqrt d)^d*a^d)*(1+T.2+T.1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coeff (by positivity)
  apply (le_div_iff₀ hp).mpr
  calc
    (S.card:ℝ)*p ≤ ((34*d)^d*(1+T.2+T.1))*p := mul_le_mul_of_nonneg_right hc hp.le
    _ = (34*d)^d*(p*(1+T.2+T.1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)

end ProtectedPolicy
end Capacity.Paper62
