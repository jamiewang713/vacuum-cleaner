# The manuscript and the Lean proofs

The reference is the [paper in this repository](../vacuum%20cleaner.pdf). Some Lean comments refer to the page and proposition numbers of an earlier draft. The links below follow the current paper.

## The main result

[`Capacity.Paper62.theorem_one_one_joint`](Paper62/JointTheoremOneOne.lean) states the three conclusions of Theorem 1.1 together. The constants and dimension threshold are chosen before the dimension. The coefficient is chosen once per dimension, before the Poisson cloud. The extension preserves the original cloud and uses a single Brownian trajectory for all integer horizons starting at two. The same coefficient appears in the squared calibration and in convergence in distribution on each compact time interval with the uniform topology.

The input `UnitPoissonCountLaw` describes the unit-intensity Poisson model. The [induction theorem](Paper62/AllScaleInduction.lean) proves the required return and window estimates. They are hypotheses in intermediate induction steps, not additional assumptions in the joint theorem. The proof applies the induction on the completed probability space when necessary.

## Reading the proof

| Paper | Lean sources | What they establish |
| --- | --- | --- |
| §2 | [PropositionTwoOne](Paper62/PropositionTwoOne.lean), [BaseMaximalJoin](Paper62/BaseMaximalJoin.lean) | Jump and occupation bounds, returns, joins, variance calibration and finite dyadic couplings through the base horizon. |
| §3, Lemma 3.3 | [RelaxedHistoryHit](Paper62/RelaxedHistoryHit.lean), [ChildTrialHistoryHit](Paper62/ChildTrialHistoryHit.lean) | The full ordinary history and the protected history near a discovery, respectively. The latter controls the open ball of radius 0.95 times the relaxation scale, which contains the closed ball of radius three quarters of that scale. |
| §3, Proposition 3.4 | [UnbufferedCapacityBound](Paper62/UnbufferedCapacityBound.lean), [BufferedCapacityBound](Paper62/BufferedCapacityBound.lean) | Integral and grid estimates for partial searches. In the integral estimate set the Lean radius to $3r/2$ to obtain the paper's $3r$ ball. |
| §§4–5 | [BaseH2](Paper62/BaseH2.lean), [PropositionFiveOne](Paper62/PropositionFiveOne.lean), [FixedHorizonComparison](Paper62/FixedHorizonComparison.lean), [LemmaFiveTwo](Paper62/LemmaFiveTwo.lean) | Initial relaxed windows, joining two walks, the return bound and Brownian comparisons under the earlier induction inputs. |
| §§6–7 | [PropositionSixThree](Paper62/PropositionSixThree.lean), [BadChildProduct](Paper62/BadChildProduct.lean), [PropositionSevenOne](Paper62/PropositionSevenOne.lean), [AllScaleInduction](Paper62/AllScaleInduction.lean) | Heavy-ball control, joint bounds on exceptional child boxes, parent windows and the simultaneous induction. |
| §8 | [FinalPastedSlabs](Paper62/FinalPastedSlabs.lean), [TheoremOneOne](Paper62/TheoremOneOne.lean), [CompactFunctionalLimit](Paper62/CompactFunctionalLimit.lean) | A single infinite coupling, its realization with the original Poisson cloud, and compact-time convergence. |

## Differences from the printed argument

These distinctions matter when checking an individual lemma against the source.

* **Proposition 2.1(2).** The printed join display uses an unbound $n$ and maximizes a quantity independent of $j$. The formal proposition proves the fixed-split moment estimate used in the paper's proof, with bound $36a_dp$ for $2\le p\le100\log^2(4N)$. The maximal estimate is separate.
* **Spending time in H2.** Lean counts discoveries in the inner ball cumulatively through time $t$, as in the opening of §4. The display defining the spending time in §3 omits the counting index. The Lean threshold is the ceiling of $R^2(\log R)^3$.
* **Proposition 3.4(2).** The checked grid estimate requires $r\ge20$ and $B(x,2r+10)\subseteq B(o,4R)$. The printed unrestricted statement cannot hold for every positive radius, since $\log(2r)<0$ when $0<r<1/2$. The proof of the main result uses the restricted estimate.
* **Proposition 5.1.** The checked maximal error threshold is $n^{2\epsilon}$ for $N<n\le T$. For $1\le n\le N$, `base_maximal_join` gives $26a_d\log^2(2n)$ with failure probability at most $5\exp(-\log^2(2n))$. The printed threshold throughout the base range is stronger than the one checked here.
* **Lemma 5.2.** For $n>N$, the fixed-horizon comparison uses the largest dyadic length at most $n$. The uniform test estimate chooses a coefficient for a fixed test horizon and parameter $K$. These statements do not identify a common finite-scale coefficient for every $n\le T$ as in the printed lemma. The final joint theorem does use a single limiting coefficient.
* **Proposition 7.2.** The formal argument proves the product estimate for [finite records](Paper62/ProtectedFiniteProduct.lean) and [increasing events witnessed by finite records](Paper62/ProtectedEventualProduct.lean). These cover the bad-child events used in the induction. The more general formulation for arbitrary Borel events of an infinite history is outside this check.
* **Section 8.** The paper takes a subsequential weak limit. Lean constructs the infinite coupling by joining Brownian paths on successive dyadic time intervals. The zero-density and hyperplane-crossing consequences in the introduction are not separate formalized theorems here.

## Verification scope

Both the working project and the portable package passed `lake build` and `lake env lean Capacity/Audit.lean` using Lean and Mathlib v4.33.1 with cached dependencies. All 743 declarations listed in [the audit](Capacity/Audit.lean), including the joint theorem, reported only `propext`, `Classical.choice`, and `Quot.sound`. This check records the dependencies of those Lean declarations. The comparisons above describe how their mathematical statements relate to the paper.
