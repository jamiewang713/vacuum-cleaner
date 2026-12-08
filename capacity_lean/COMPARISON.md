# The manuscript and the Lean proofs

[The paper](../vacuum%20cleaner.pdf) and the Lean 4 formalization prove the same main theorem. Some intermediate estimates and proof steps differ. The section numbers below follow the current manuscript. Some source comments refer to earlier drafts.

## The main result

[`Capacity.Paper62.theorem_one_one_joint`](Paper62/JointTheoremOneOne.lean) combines all three conclusions of Theorem 1.1. The constants and dimension threshold are uniform. For each sufficiently large dimension the theorem chooses a single deterministic diffusion coefficient before the Poisson cloud is specified. It preserves the law of the original cloud and couples the walk to one Brownian motion at all integer horizons starting at two. The same coefficient appears in the calibration and the functional limit on every compact time interval.

The model input is `UnitPoissonCountLaw`. The [all-scale induction](Paper62/AllScaleInduction.lean) establishes the return and window estimates that occur as assumptions in intermediate arguments. The joint theorem requires no additional return or window hypotheses.

## Reading the proof

| Paper | Lean sources | What to look for |
| --- | --- | --- |
| §2 | [PropositionTwoOne](Paper62/PropositionTwoOne.lean), [BaseMaximalJoin](Paper62/BaseMaximalJoin.lean) | The fixed-cut moment bound in Proposition 2.1(2), a maximal estimate through the base horizon, returns, calibration and dyadic couplings. |
| §3 | [ManuscriptAvoidance](Paper62/ManuscriptAvoidance.lean), [UnbufferedCapacityBound](Paper62/UnbufferedCapacityBound.lean), [BufferedCapacityBound](Paper62/BufferedCapacityBound.lean) | History avoidance in the closed ball of radius $3\ell/4$ and the two capacity estimates for partial searches. |
| §§3–4 | [ManuscriptSpending](Paper62/ManuscriptSpending.lean), [BaseH2](Paper62/BaseH2.lean) | The spending time is the first time the cumulative number of discoveries in the inner ball reaches the quota. The last admissible window can include the discovery that spends the quota. |
| §5 | [AllHorizonJoin](Paper62/AllHorizonJoin.lean), [PropositionFiveOne](Paper62/PropositionFiveOne.lean) | Maximal discrepancies after a deterministic cut and the return estimate under the earlier induction hypotheses. |
| §5 | [BaseCommonComparison](Paper62/BaseCommonComparison.lean), [FixedHorizonComparison](Paper62/FixedHorizonComparison.lean), [LemmaFiveTwo](Paper62/LemmaFiveTwo.lean) | The base, later and uniform comparisons use the coefficient at the largest dyadic integer at most $T$. |
| §§6–7 | [PropositionSixThree](Paper62/PropositionSixThree.lean), [BadChildProduct](Paper62/BadChildProduct.lean), [PropositionSevenOne](Paper62/PropositionSevenOne.lean) | Large heavy balls, joint bounds for exceptional child boxes and the induction step for parent windows. |
| §8 | [FinalPastedSlabs](Paper62/FinalPastedSlabs.lean), [CouplingWeakLimit](Paper62/CouplingWeakLimit.lean), [TheoremOneOne](Paper62/TheoremOneOne.lean), [CompactFunctionalLimit](Paper62/CompactFunctionalLimit.lean) | Finite couplings, passage to a weakly convergent subsequence, preservation of the marginals and error bounds, and compact-time convergence. |

## Scope of the intermediate results

* **Proposition 3.4.** In the integral estimate, setting the Lean radius to $3r/2$ gives the paper’s $3r$ ball. The buffered grid estimate is proved for $r\ge1$ without a containment assumption on the test ball. The manuscript allows every $r>0$, but for $0<r<1/2$ its stated probability lower bound exceeds one. The radii used in the proof of Theorem 1.1 are covered.
* **Proposition 5.1.** [The all-horizon estimate](Paper62/AllHorizonJoin.lean) implies the revised threshold $C a_d\log^2(2n)+n^{2\epsilon}$. Lean uses either the base threshold or the power threshold according to the scale. [JoinObstruction](Paper62/JoinObstruction.lean) explains why the earlier power-only statement fails at the cut $u=1$ and horizon $n=2^d$.
* **Lemma 5.2.** The fixed-horizon comparison is split into two theorems. Through $N$, the checked estimate starts at $n=2$ and gives the $n^{0.46}$ threshold for $n\ge d^4$. For $2\le n<d^4$ it retains an extra $80000n^{0.4}$, which the paper absorbs using $n^{1/15}\le d^{4/15}$ and $a_d\asymp\sqrt d$. The trivial $n=1$ case and this last absorption are outside the combined Lean statement. The uniform estimate is `lemma_five_two_dyadic`.
* **Section 6.** The [entrance proof](Paper62/EntranceFromComparisons.lean) uses a different sequence of initial scales. The [capacity–volume estimate](Paper62/HeavyBallBufferedCapacity.lean) uses local covers by unit balls and centers within $2.7R$ of the origin of the monitor region. The paper uses volume growth and allows centers within $3R$. Lean proves the final heavy-ball bound of Proposition 6.3 in the range needed for the induction.
* **Proposition 7.2.** The induction uses [events witnessed by finite records](Paper62/ProtectedEventualProduct.lean). The separate [Borel product theorem](Paper62/BorelQueryProduct.lean) covers arbitrary Borel events of infinite records when the parent domain is the union of the disjoint open regions. Extending this theorem to an arbitrary larger parent domain, as in the paper, remains open in this formalization.
* **Introduction.** The density and hyperplane-crossing consequences are not separate Lean theorems in this package.

## Verification

Run the [build and audit instructions](../README.md#check-the-lean-proofs) with the pinned Lean and Mathlib versions. [Capacity/Audit.lean](Capacity/Audit.lean) reports the axioms of selected declarations, including the main theorem and the additional comparison and product results. The standalone package passed both commands with cached dependencies. All 770 audited declarations used only `propext`, `Classical.choice` and `Quot.sound`. The audit checks proof dependencies. The correspondence with the manuscript is described above.
