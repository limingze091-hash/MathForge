# Two invitations from the research notebook

These are new exercises proposed with AI. Neither is presented as a previously unsolved problem in the literature. Both can be tried offline in MathForge.html.

## 1. Can all six orders occur?

**Source.** Ming Ze Li, *Fixed-Alternative Robustness Radii and the Non-Universality of Voting-Rule Robustness* (September 27, 2026), Propositions 2 and 3, pp. 6–8. The manuscript is individually authored. The website reproduces the two constructions, not the full simulation study.

**Proposed conjecture.** Each of the six strict orderings of the robustness radii is attainable with three candidates and three or four voters under the conditions below. A different election may be used for each order.

- Each voter has an original and one fixed alternative ballot. Both contain three distinct integer entries from 0 to 100, interpreted as hundredths. The alternative changes the top choice.
- FPTP awards one point to the top candidate. Borda awards 2, 1 and 0 in descending order. Score sums the utilities. Resolve equal totals in favor of A, then B, then C.
- Require a common original winner under all three rules. Each radius is the smallest number of voters switching to their fixed alternatives that changes that rule's winner. All three radii must be finite and distinct. Each rule may have a different minimizing subset.

| F = FPTP, B = Borda, S = Score | Task |
| --- | --- |
| F < B < S | Reproduce Profile 1, with radii (1, 2, 3) in F, B, S order |
| S < B < F | Reproduce Profile 2, with radii (3, 2, 1) |
| F < S < B | Find a witness or prove impossibility |
| B < F < S | Find a witness or prove impossibility |
| B < S < F | Find a witness or prove impossibility |
| S < F < B | Find a witness or prove impossibility |

A witness for one row is a useful contribution. Report every ballot, the initial winner, a smallest switch set for each rule, and why no smaller set suffices. One failed search cannot disprove an existence claim. A proof of impossibility for a target must cover the entire stated domain.

### Try this before looking at the answer

Load Profile 1. Under Score, can two switches ever change the winner? Compare the two best gains for A with the gap between A and B. Then check C separately.

<details>
<summary>Check the argument from Proposition 2</summary>

B leads A by 0.60. Each original ballot gives A 0.20 less than B, and each alternative gives A 0.05 more. Each switch closes 0.25 of the gap. Two close at most 0.50, and three close 0.75. C starts behind B and each switch makes its position worse. So three switches are necessary and sufficient.

For any challenger, a switch has a fixed effect on its score relative to the original winner. Discard nonpositive gains. When a chosen voter has a smaller gain than an unchosen one, swap them. Repeating this exchange shows that the first $k$ gains in descending order give the best possible improvement with at most $k$ changes. Use all positive gains if there are fewer. A tie suffices for a challenger earlier in A, B, C order. A later challenger must take the lead. The earliest successful count across both challengers is the radius.

Change the ballots and compare the sorted gains with the exhaustive check in the lab.

</details>

## 2. Does the minimum move?

**Source.** Maximilian Ng, Ming Ze Li, Joshua Cheung, Haoyang Dong and Jizheng Li, *Producing Annoying Sounds with Chalk by Varying Angle of Contact*, Hang Lung Mathematics Awards, vol. 11 (2025), pp. 327–353. See equation (20) and Appendix B, Table 3.

**Prediction to test.** If one group is removed, the refitted quadratic still has its minimum strictly inside the original measured interval, regardless of which group was removed.

| Contact area (cm²) | Mean annoyance |
| ---: | ---: |
| 2.5 | 51.4647 |
| 2.8 | 54.9595 |
| 3.1 | 53.4484 |
| 3.4 | 50.8158 |
| 3.7 | 62.1083 |

Fit an equal-weight least-squares quadratic to the retained printed means. Minimize on the fixed closed interval [2.5, 3.7], checking both endpoints. Omitting an endpoint means evaluating part of the fit outside the retained range. Does the answer change if you restrict the interval to retained areas?

The printed equation (20) gives a minimum near 2.607 cm². The five printed pairs give about 2.851 cm² when refitted. The discrepancy is unresolved here. A replication should state the inputs, weights, precision and domain. Contact area alone does not specify a chalk angle. The original model also used drawing distance and geometry.

### Could averaging the five trials explain the difference?

<details>
<summary>Expand the squares before reading the calculation</summary>

At one area, let $m$ be the exact mean of the five observations and $p$ the predicted height of a candidate curve. Since $\sum_i(y_i-m)=0$, the cross terms cancel.

$$
\sum_{i=1}^5(y_i-p)^2=\sum_{i=1}^5(y_i-m)^2+5(m-p)^2.
$$

The first term is fixed. Every area contributes the same factor of five to the second term. Thus fitting the 25 observations and fitting the five exact means give the same least-squares curve when the area inputs are held fixed and the trials have equal weights.

| Inputs | Minimum in cm² |
| --- | ---: |
| Equation (20), p. 341, using the printed coefficients | 2.607 |
| Table 2, 25 trials, using Table 3 areas | 2.851264 |
| Exact means of those trials, using Table 3 areas | 2.851264 |
| Table 3, means rounded to four decimal places | 2.851267 |

Both tables appear on p. 350. Section 4.1.2 on p. 340 also lists areas to two decimal places. Repeating the equal-weight fit with those five areas and the Table 2 trials gives about 2.871 cm². These checks narrow the question. The original regression inputs and settings would help explain the remaining difference.

</details>

## Share your work

Choose **Attach to private journal** in either lab to keep the settings, result and your note together. Your draft stays in this browser. If another experiment is attached, the app asks before replacing it. Export the entry as Markdown for a portable copy.


Save an observation, copy the experiment record and paste it into [a GitHub observation](https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml). Include your reasoning, limitations and any assistance. The record contains your note. Check it for private information before posting. No automatic upload occurs.

For a local check, run `node experiments/check-invitations.mjs` with Node 24. This checks both original profiles, the profile parser, the gain formula against enumeration on 1,000 generated elections, the six constrained fits and the Table 2 replication. The generated cases test the software. The exchange argument justifies the formula.
