import Paper62.SpatialPacking

/-! The deterministic localization estimate (4.4) from the stopped monitor bounds. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity.Paper62
variable {d : ℕ}

/-- A finite grid inside the center region, including a net on its boundary. -/
theorem exists_monitor_grid (o : Space d) (R : ℝ) {mesh : ℝ} (hm : 0 < mesh) :
    ∃ G : Finset (Space d), (G : Set (Space d)) ⊆ closedBall o R ∧
      (∀ y ∈ closedBall o R, ∃ z ∈ G, dist y z ≤ mesh) ∧
      ∀ y ∈ sphere o R, ∃ z ∈ G, z ∈ sphere o R ∧ dist y z ≤ mesh := by
  obtain ⟨I,hI,fI,core⟩ := finite_cover_balls_of_compact (isCompact_closedBall o R) hm
  obtain ⟨J,hJ,fJ,boundary⟩ := finite_cover_balls_of_compact (isCompact_sphere o R) hm
  refine ⟨fI.toFinset ∪ fJ.toFinset,?_,?_,?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hi|hj
    · exact hI (fI.mem_toFinset.mp hi)
    · exact sphere_subset_closedBall (hJ (fJ.mem_toFinset.mp hj))
  · intro y hy
    obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (core hy)
    exact ⟨z,Finset.mem_union_left _ (fI.mem_toFinset.mpr hz),(mem_ball.mp near).le⟩
  · intro y hy
    obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (boundary hy)
    exact ⟨z,Finset.mem_union_right _ (fJ.mem_toFinset.mpr hz),hJ hz,(mem_ball.mp near).le⟩

/-- A grid covering the closed center region and its boundary, with the
cardinality needed for the common exceptional event. -/
theorem exists_monitor_grid_card (hd : 0 < d) (o : Space d) {R mesh : ℝ} (hR : 0 ≤ R) (hm : 0 < mesh) :
    ∃ G : Finset (Space d), (G : Set (Space d)) ⊆ closedBall o R ∧
      (∀ y ∈ closedBall o R, ∃ z ∈ G, dist y z ≤ mesh) ∧
      (∀ y ∈ sphere o R, ∃ z ∈ G, z ∈ sphere o R ∧ dist y z ≤ mesh) ∧
      (G.card:ℝ) ≤ 2*(1+2*R/mesh)^d := by
  obtain ⟨I,hi,cover,nI⟩ := closed_ball_packing_cover hd o hR hm
  obtain ⟨J,hj,shell,nJ⟩ := subset_ball_packing_cover hd o hR hm (sphere_subset_closedBall (x := o) (ε := R))
  refine ⟨I ∪ J,?_,?_,?_,?_⟩
  · intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => hi h) (fun h => sphere_subset_closedBall (hj h))
  · intro y hy
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (cover hy)
    exact ⟨z,Finset.mem_union_left _ hz,(mem_ball.mp h).le⟩
  · intro y hy
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (shell hy)
    exact ⟨z,Finset.mem_union_right _ hz,hj hz,(mem_ball.mp h).le⟩
  · exact (Nat.cast_le.mpr (Finset.card_union_le I J)).trans (by push_cast; linarith)

/-- A finite dyadic monitor family with the top radius inserted exactly. -/
theorem exists_monitor_radii_card {lo top : ℝ} (hlo : 0 < lo) (hlt : lo ≤ top) :
    ∃ radii : Finset ℝ, lo ∈ radii ∧ top ∈ radii ∧ (∀ ρ ∈ radii, ρ ∈ Icc lo top) ∧
      (radii.card:ℝ) ≤ top/lo+2 ∧
      ∀ t, lo ≤ t → t ≤ top → ∃ ρ ∈ radii, t ≤ ρ ∧ ρ ≤ 2*t := by
  obtain ⟨N,lower,hN⟩ := exists_nat_pow_near ((one_le_div hlo).mpr hlt) (by norm_num : (1:ℝ)<2)
  let r (j : ℕ) := min ((2:ℝ)^j*lo) top
  let J := Finset.range (N+2)
  have mem (j : ℕ) (hj : j < N+2) : r j ∈ J.image r :=
    Finset.mem_image_of_mem r (Finset.mem_range.mpr hj)
  have first : r 0 = lo := by simp [r,min_eq_left hlt]
  have last : r (N+1) = top := min_eq_right (le_of_lt ((div_lt_iff₀ hlo).mp hN))
  refine ⟨J.image r,first ▸ mem 0 (by omega),last ▸ mem (N+1) (by omega),?_,?_,?_⟩
  · intro ρ hρ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hρ
    exact ⟨le_min (le_mul_of_one_le_left hlo.le (one_le_pow₀ (by norm_num))) hlt,min_le_right ..⟩
  · have card : (J.image r).card ≤ N+2 := (Finset.card_image_le).trans_eq (Finset.card_range _)
    have pow : N ≤ 2^N := N.lt_two_pow_self.le
    have bound : (N:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast pow
    exact (Nat.cast_le.mpr card).trans (by push_cast; linarith)
  · intro t htlo httop
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hlo).mpr htlo) (by norm_num : (1:ℝ)<2)
    have hnN : n < N+1 := by
      by_contra! hnN
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hnN
      linarith [div_le_div_of_nonneg_right httop hlo.le]
    refine ⟨r (n+1),mem _ (by omega),le_min ((div_lt_iff₀ hlo).mp hn').le httop,?_⟩
    apply (min_le_left ..).trans
    rw [pow_succ]
    linarith [(le_div_iff₀ hlo).mp hn]

theorem exists_monitor_radii {lo top : ℝ} (hlo : 0 < lo) (hlt : lo ≤ top) :
    ∃ radii : Finset ℝ, lo ∈ radii ∧ top ∈ radii ∧ (∀ ρ ∈ radii, ρ ∈ Icc lo top) ∧
      ∀ t, lo ≤ t → t ≤ top → ∃ ρ ∈ radii, t ≤ ρ ∧ ρ ≤ 2*t := by
  obtain ⟨S,loS,topS,range,_,cover⟩ := exists_monitor_radii_card hlo hlt
  exact ⟨S,loS,topS,range,cover⟩

/-- Round a net of the central ball to the actual monitor grid. The resulting
top-radius balls contain a half-unit neighborhood of the entire enlarged collar. -/
theorem top_radius_monitor_cover (hd : 0 < d) (o : Space d) (G : Finset (Space d))
    {R mesh : ℝ} (hR : 2 ≤ R/1000) (hm : mesh ≤ R/50000)
    (grid : ∀ y ∈ closedBall o (2.7*R), ∃ z ∈ G, dist y z ≤ mesh) :
    ∃ K : Finset (Space d), K ⊆ G ∧ (K.card:ℝ) ≤ 108001^d ∧
      ∀ y ∈ ball o (2.7006*R), ball y (1/2) ⊆ ⋃ z ∈ K, ball z (R/1000) := by
  have pos : 0 < R := by linarith
  obtain ⟨S,core,net,card⟩ := closed_ball_packing_cover hd o (R := 2.7*R) (r := R/20000)
    (by positivity) (by positivity)
  let f (n : Space d) := if hn : n ∈ closedBall o (2.7*R) then (grid n hn).choose else o
  have round (n) (hn : n ∈ S) : f n ∈ G ∧ dist n (f n) ≤ mesh := by
    simpa only [f,dif_pos (core hn)] using (grid n (core hn)).choose_spec
  refine ⟨S.image f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    exact (round n hn).1
  · have ratio : 1+2*(2.7*R)/(R/20000) = 108001 := by field_simp; ring
    rw [ratio] at card
    exact (Nat.cast_le.mpr Finset.card_image_le).trans card
  · intro y hy w hw
    obtain ⟨p,hyp,hpo⟩ := exists_dist_le_le (x := y) (z := o)
      (δ := 0.0006*R) (ε := 2.7*R) (by positivity) (by positivity) (by linarith [mem_ball.mp hy])
    obtain ⟨n,hn,hpn⟩ := mem_iUnion₂.mp (net (mem_closedBall.mpr hpo))
    refine mem_iUnion₂.mpr ⟨f n,Finset.mem_image_of_mem f hn,mem_ball.mpr ?_⟩
    linarith [dist_triangle w y (f n),dist_triangle y p (f n),dist_triangle p n (f n),
      mem_ball.mp hw,mem_ball.mp hpn,(round n hn).2]

/-- Equation (4.4). The volume premise is the volume part of the common
stopped threshold bound (including a possible unit overshoot). -/
theorem spatial_localization_cover (hd : 0 < d) (F : Set (Space d)) (o x v : Space d)
    (G : Finset (Space d)) (radii : Finset ℝ) {R mesh smin s u : ℝ}
    (hmin : 2 ≤ smin) (htop : smin ≤ R/1000) (hm : mesh ≤ smin/50)
    (hs : 0 ≤ s) (hu : 1 ≤ u)
    (grid : ∀ y ∈ closedBall o (2.7*R), ∃ z ∈ G, dist y z ≤ mesh)
    (htopmem : R/1000 ∈ radii)
    (scales : ∀ t, smin ≤ t → t ≤ R/1000 → ∃ ρ ∈ radii, t ≤ ρ ∧ ρ ≤ 2*t)
    (hx : ∃ p ∈ closedBall o (2.7*R), dist x p ≤ mesh)
    (hv : dist v x ≤ s+3*unitVolumeRadius d+3)
    (monitor : ∀ z ∈ G, ∀ ρ ∈ radii, volume.real (cthickening 1 F ∩ ball z ρ) ≤ ρ^6+1) :
    let A := F ∩ ball v u ∩ ball o (2.7006*R)
    ∃ S : Finset (Space d), (S : Set _) ⊆ A ∧ A ⊆ ⋃ y ∈ S, ball y 1 ∧
      (S.card:ℝ) ≤ (5000000 * Real.sqrt d)^(8*d) * (max smin (max s (u+2)))^6 := by
  intro A
  let a := unitVolumeRadius d
  let T := s+u+smin+3*a+5
  let M := max smin (max s (u+2))
  have ha : 0 < a := unitVolumeRadius_pos d
  have hT : smin ≤ T := by dsimp [T]; linarith
  have largeCover : ∃ (K : Finset (Space d)) (ρ : ℝ), K ⊆ G ∧ (K.card:ℝ) ≤ 108001^d ∧
      ρ ∈ radii ∧ 0 ≤ ρ ∧ ρ ≤ 4*T ∧ ∀ y ∈ A, ball y (1/2) ⊆ ⋃ z ∈ K, ball z ρ := by
    by_cases small : T ≤ (R/1000)/4
    · obtain ⟨p,hp,hxp⟩ := hx
      obtain ⟨z,hz,hpz⟩ := grid p hp
      obtain ⟨ρ,hρ,lo,hi⟩ := scales T hT (by linarith)
      refine ⟨{z},ρ,Finset.singleton_subset_iff.mpr hz,?_,hρ,by linarith,by linarith,?_⟩
      · simp only [Finset.card_singleton,Nat.cast_one]
        exact one_le_pow₀ (by norm_num)
      · intro y hy w hw
        refine mem_iUnion₂.mpr ⟨z,Finset.mem_singleton_self _,mem_ball.mpr ?_⟩
        have hyb : y ∈ ball v u := hy.1.2
        dsimp [T,a] at lo
        linarith [dist_triangle w y z,dist_triangle y v z,dist_triangle v x z,dist_triangle x p z,
          mem_ball.mp hw,mem_ball.mp hyb]
    · obtain ⟨K,hK,card,cover⟩ := top_radius_monitor_cover hd o G (hmin.trans htop) (by linarith) grid
      exact ⟨K,R/1000,hK,card,htopmem,by linarith,by linarith,fun y hy => cover y hy.2⟩
  obtain ⟨K,ρ,hK,card,hρ,posρ,hiρ,margin⟩ := largeCover
  let W := ⋃ z ∈ K, ball z ρ
  obtain ⟨S,sub,cover,size⟩ := unit_cover_of_thickened_volume hd F A W (fun _ h => h.1.1) margin
    ((Bornology.isBounded_biUnion_finset K).2 fun _ _ => isBounded_ball)
  refine ⟨S,sub,cover,size.trans ?_⟩
  have vol : volume.real (cthickening 1 F ∩ W) ≤ (K.card:ℝ)*(ρ^6+1) := by
    simp only [W,inter_iUnion]
    apply (measureReal_biUnion_finset_le K _).trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (fun z (hz : z ∈ K) => monitor z (hK hz) ρ hρ))
  have root : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have ar := normalized_ball_radius_upper hd ha (volume_ball_unitVolumeRadius hd 0)
  have m₁ : smin ≤ M := le_max_left _ _
  have m₂ : s ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have m₃ : u+2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have mpos : 1 ≤ M := by linarith
  have prodM : M ≤ Real.sqrt d*M := le_mul_of_one_le_left (by linarith) root
  have prodD : Real.sqrt d ≤ Real.sqrt d*M := le_mul_of_one_le_right (by linarith) mpos
  have radius : ρ ≤ 40*Real.sqrt d*M := by dsimp [T] at hiρ; linarith
  let b := 5000000*Real.sqrt d
  have b2 : 2 ≤ b := by dsimp [b]; linarith
  have b1 : 1 ≤ b := by linarith
  have rp : ρ^6 ≤ b^6*M^6 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ posρ (radius.trans ?_)
    exact mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (by linarith)
  have one : 1 ≤ b^6*M^6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ b1) (one_le_pow₀ mpos)
  have factor : (Real.sqrt d)^d*(K.card:ℝ) ≤ b^d := by
    calc
      _ ≤ (Real.sqrt d)^d*108001^d := by gcongr
      _ = (Real.sqrt d*108001)^d := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by dsimp [b]; linarith) _
  calc
    _ ≤ (Real.sqrt d)^d*((K.card:ℝ)*(ρ^6+1)) := by gcongr
    _ = ((Real.sqrt d)^d*(K.card:ℝ))*(ρ^6+1) := (mul_assoc ..).symm
    _ ≤ b^d*(2*(b^6*M^6)) := mul_le_mul factor (by linarith) (by positivity) (by positivity)
    _ ≤ b^d*(b*(b^6*M^6)) := by gcongr
    _ = b^(d+7)*M^6 := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1 (by omega)) (by positivity)

end Capacity.Paper62
