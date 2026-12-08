import Capacity.SparseSetAvoidance928
import Capacity.DemonCoupling
import Capacity.H2Statement

/-!
# Exact statements for subsection 3.1 of vacuum_draft_928.tex

These definitions use the draft's two-piece threshold and sqrt(d)/10^10
closed neighborhood, not the older ThickLocallyRelaxed convention.
VirginRelaxedTarget records the quantified conclusion of the draft;
its proof from H2 is supplied in Subsection31FromH2928.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity.Draft928

def minRadius (d : ℕ) : ℝ := Real.sqrt d / 5

def threshold (d : ℕ) (ch r : ℝ) : ℝ :=
  if r ≤ 3 * Real.sqrt d / 10 then Real.exp (-ch * d)
  else Real.sqrt (unitBallCoefficient d * r ^ d)

def RelaxedTo {d : ℕ} (ch upper : ℝ) (A : Set (Space d)) (z : Space d) : Prop :=
  ∀ r : ℝ, minRadius d ≤ r → r ≤ upper →
    volume (ball z r ∩ cthickening (sparseEta d) A) <
      ENNReal.ofReal (threshold d ch r)

def Relaxed {d : ℕ} (ch : ℝ) (W : Path d) (n : ℕ) : Prop :=
  ∀ r : ℝ, minRadius d ≤ r →
    volume (ball (W n) r ∩ cthickening (sparseEta d) (pathHistory W n)) <
      ENNReal.ofReal (threshold d ch r)

def window (ε : ℝ) (t : ℕ) : ℕ := ⌈(t : ℝ) ^ ε⌉₊

def windowCount (P : ℕ → Prop) (s h : ℕ) : ℕ :=
  ((Finset.Ioc s (s + h)).filter P).card

/-- Integer form of the 80 percent bound, for all starts up to t.
The last window ends at t+h, exactly as in the draft. -/
def DenseWindows (P : ℕ → Prop) (t h : ℕ) : Prop :=
  ∀ s ≤ t, 4 * h ≤ 5 * windowCount P s h

def virginEvent {d : ℕ} (ch ε : ℝ) (t : ℕ) : Set (Path d) :=
  {W | DenseWindows (Relaxed ch W) t (window ε t)}

def jumpEvent {d : ℕ} (N : ℕ) (a : ℝ) : Set (Path d) :=
  {W | ∃ n < N, a < dist (W n) (W (n + 1))}

def simultaneousCount (P Q : ℕ → Prop) (m s h : ℕ) : ℕ :=
  windowCount (fun n => P n ∧ Q (n - m)) s h

def SimultaneousWindows (P Q : ℕ → Prop) (m t h : ℕ) : Prop :=
  ∀ s, m ≤ s → s + h ≤ t →
    3 * h ≤ 5 * simultaneousCount P Q m s h

def simultaneousEvent {d : ℕ} (ch ε : ℝ) (m t : ℕ) :
    Set (Path d × Path d) :=
  {p | SimultaneousWindows (Relaxed ch p.1) (Relaxed ch p.2)
    m t (window ε t)}

def logSquareError (C c : ℝ) (t : ℕ) : ℝ :=
  C * Real.exp (-c * Real.log (t : ℝ) ^ 2)

def H1 {d : ℕ} (law : Parameters.FreshLaw d) (T : ℝ) : Prop :=
  H1UnitVolume law T ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ T →
    law 0 {W | ‖W n‖ ≤ (n : ℝ) ^ (1 / 4 : ℝ)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-10 : ℝ))

/-- Count integer times in the real open interval (s,s+L).
The ceiling only bounds the finite enumeration; the strict real
inequality keeps the upper endpoint excluded, including for integral L. -/
def openWindowCount (P : ℕ → Prop) (s : ℕ) (L : ℝ) : ℕ :=
  ((Finset.Ioc s (s + ⌈L⌉₊)).filter
    (fun (k : ℕ) => (k : ℝ) < (s : ℝ) + L ∧ P k)).card

/-- The centered-domain, arbitrary-start H2 bounds the number of non-relaxed
integer times in the open window strictly by L/10. Since the spending time
is integer valued or infinite, t+ceil(L) ≤ tau expresses t+L ≤ tau exactly. -/
def h2Event {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (ch ε T : ℝ) (config : Ω → Configuration d)
    (π : Demon.Policy d (ball 0 (Real.sqrt T)) E) (z : Space d) : Set (E × Ω) :=
  let L := (Real.sqrt T) ^ ε
  {p | ∀ t : ℕ,
    ((t + ⌈L⌉₊ : ℕ) : ℕ∞) ≤ shallowSpendingTime (Real.sqrt T)
      (Demon.path (config p.2).1 π p.1 z) →
    Demon.path (config p.2).1 π p.1 z t ∈
      ball 0 ((1 - 3 / (d : ℝ)) * Real.sqrt T) →
    (openWindowCount (fun k => ¬ RelaxedTo ch (Real.sqrt T / d)
        (Demon.swept (config p.2).1 π p.1 z k)
        (Demon.path (config p.2).1 π p.1 z k)) t L : ℝ) < (1 / 10 : ℝ) * L}

def H2 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (ch ε T : ℝ) : Prop :=
  ∀ (E : Type) [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (π : Demon.Policy d (ball 0 (Real.sqrt T)) E) (z : Space d),
    ENNReal.ofReal (1 - Real.exp (-(Real.log T ^ 2))) ≤
      (ν.prod μ) (h2Event ch ε T config π z)

/-- The virgin-density implication at fixed dimension and epsilon.
The constants and starting time are quantified before T. -/
def VirginRelaxedTarget {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (ch ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ,
    ∀ T : ℝ,
      (∀ T' : ℝ, Real.exp ((d : ℝ) ^ 2) ≤ T' → T' < T →
        H1 (poissonGreedyLaw μ config) T' ∧ H2 μ config ch ε T') →
      ∀ t : ℕ, t₀ ≤ t → (t : ℝ) ≤ T →
        ENNReal.ofReal (1 - logSquareError C c t) ≤
          poissonGreedyLaw μ config 0 (virginEvent ch ε t)

/-- Full high-dimensional target, including the epsilon range and
constants uniform in the horizon and in the Poisson realization.
Its proof is supplied in Subsection31FromH2928. -/
def VirginRelaxedStatement (ch : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ d₀ : ℕ, 6 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ,
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
          (config : Ω → Configuration d),
          UnitPoissonCountLaw μ config → Measurable config →
          ∀ T : ℝ,
            (∀ T' : ℝ, Real.exp ((d : ℝ) ^ 2) ≤ T' → T' < T →
              H1 (poissonGreedyLaw μ config) T' ∧ H2 μ config ch ε T') →
            ∀ t : ℕ, t₀ ≤ t → (t : ℝ) ≤ T →
              ENNReal.ofReal (1 - logSquareError C c t) ≤
                poissonGreedyLaw μ config 0 (virginEvent ch ε t)

/-- Exact path and full swept-history coupling on every locally finite
infinite configuration. -/
theorem ball_demon_coupling {d : ℕ} {S : Set (Space d)}
    (hl : LocallyFiniteConfiguration S) (hi : S.Infinite)
    (a z : Space d) (R : ℝ) (n : ℕ) :
    Demon.path S (Demon.stay (ball a R) Unit) () z n = greedyPath S z n ∧
    Demon.swept S (Demon.stay (ball a R) Unit) () z n =
      pathHistory (greedyPath S z) n :=
  Demon.stay_eq_greedy hl hi () z n

theorem windowCount_le (P : ℕ → Prop) (s h : ℕ) :
    windowCount P s h ≤ h := by
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem windowCount_inter_lower (P Q : ℕ → Prop) (s h : ℕ) :
    windowCount P s h + windowCount Q s h ≤
      windowCount (fun n => P n ∧ Q n) s h + h := by
  let A := (Finset.Ioc s (s + h)).filter P
  let B := (Finset.Ioc s (s + h)).filter Q
  have hu : (A ∪ B).card ≤ h := by
    apply (Finset.card_le_card (show A ∪ B ⊆ Finset.Ioc s (s + h) from
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans
    simp
  have he : A ∩ B = (Finset.Ioc s (s + h)).filter (fun n => P n ∧ Q n) := by
    ext n
    simp [A, B]
    tauto
  calc
    _ = (A ∩ B).card + (A ∪ B).card :=
      (Finset.card_inter_add_card_union A B).symm
    _ ≤ (A ∩ B).card + h := Nat.add_le_add_left hu _
    _ = _ := by
      rw [he]
      simp only [windowCount, Nat.add_right_cancel_iff]
      apply congrArg Finset.card
      ext n
      simp

theorem windowCount_shift (Q : ℕ → Prop) (m s h : ℕ) (hms : m ≤ s) :
    windowCount (fun n => Q (n - m)) s h = windowCount Q (s - m) h := by
  unfold windowCount
  apply Finset.card_bij (fun n _ => n - m)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro a ha b hb heq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    refine ⟨n + m, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, by simpa using hn.2⟩

/-- The 80+80-100=60 argument, with the suffix clock shifted by m. -/
theorem denseWindows_simultaneous (P Q : ℕ → Prop) (m t h : ℕ)
    (hP : DenseWindows P t h) (hQ : DenseWindows Q t h) :
    SimultaneousWindows P Q m t h := by
  intro s hms hst
  have hp := hP s (by omega)
  have hq := hQ (s - m) (by omega)
  rw [← windowCount_shift Q m s h hms] at hq
  have hi := windowCount_inter_lower P (fun n => Q (n - m)) s h
  change 3 * h ≤ 5 * windowCount (fun n => P n ∧ Q (n - m)) s h
  omega

theorem four_fifths_iff (k h : ℕ) :
    4 * h ≤ 5 * k ↔ (4 / 5 : ℝ) * h ≤ k := by
  constructor
  · intro hh
    have hr : (4 : ℝ) * h ≤ 5 * k := by exact_mod_cast hh
    linarith
  · intro hh
    have hr : (4 : ℝ) * h ≤ 5 * k := by linarith
    exact_mod_cast hr

theorem three_fifths_iff (k h : ℕ) :
    3 * h ≤ 5 * k ↔ (3 / 5 : ℝ) * h ≤ k := by
  constructor
  · intro hh
    have hr : (3 : ℝ) * h ≤ 5 * k := by exact_mod_cast hh
    linarith
  · intro hh
    have hr : (3 : ℝ) * h ≤ 5 * k := by linarith
    exact_mod_cast hr

/-- The almost-sure version stated in the draft follows from the stronger
pathwise identity and almost-sure infinitude of the Poisson configuration. -/
theorem poisson_ball_demon_coupling {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (a z : Space d) (R : ℝ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      Demon.path (config ω).1 (Demon.stay (ball a R) Unit) () z n =
        greedyPath (config ω).1 z n ∧
      Demon.swept (config ω).1 (Demon.stay (ball a R) Unit) () z n =
        pathHistory (greedyPath (config ω).1 z) n := by
  filter_upwards [hProcess.ae_infinite hd] with ω hi n
  exact ball_demon_coupling (config ω).2 hi a z R n

end Capacity.Draft928
