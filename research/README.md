# MathForge · Direct bounds for CircleCore

**Partial result.** The original definitions survive unchanged. This release proves several unconditional cases of the disk inequality and an equivalence to a high-overlap case. It does not prove the remaining case, unrestricted Directional72, or the three-cut conjecture.

Read [the mathematical note](CircleCore-Note.pdf), the [new theorem statements](extensions/Result.lean) or the [combined source](CircleCoreDirect.lean). All formulas refer to the same Frobenius inner product, equal four-cycle, cuts and rank functions as the uploaded source.

## Proven scope

Put Y = U + V, r = rank across 14|23 of U and m = rank across 13|24 of V. Let R be the reciprocal squared absolute Frobenius cosine between T and Y, when it is defined and positive. Write x = log_d r, y = log_d m and s = 4 sqrt(log_d(2R)). The desired disk inequality is

$$
(x+s)^2 + \max(0,y+s-2)^2 \ge 4.
$$

The Lean declarations are in the FourCycle namespace.

| Result | Statement |
| --- | --- |
| finite_compression | For k from 1 to d or k = jd with 1 ≤ j ≤ d, squared cosine is at most (m/k + kr)/d². The Lean version is cross-multiplied. |
| compression_product | When U is nonzero and 2Rr ≤ d², we have 3d⁴ ≤ 16R²rm. |
| covers_disk | For positive ranks, nonzero Y and nonzero overlap, any one of the nine alternatives in Covered suffices. |
| directional72_upto_pow87 | The original directional conclusion for every 2 ≤ d ≤ 2^87, with all original gap and placement hypotheses. |
| directional72_rank70 | The same conclusion for all d ≥ 2 if r ≤ 2^70 or m ≤ d² 2^70. |
| directional72_covered | In addition to Covered, any admissible gap t ≥ 3/7 suffices. |
| high_overlap | A directional failure would yield a failure in the same dimension and placement with R < 13/12. It may change the tensors, ranks and gap. |
| circleCore_iff_high | CircleCore F ↔ HighOverlapCore F. Both are propositions. The equivalence is proved. |
| scalar_limits | Optimizing the compression inequality alone cannot prove the full disk. This is strictly a scalar example. |

The bound for d ≤ 2^87 is a symbolic proof. It is neither an enumeration nor an assertion about the size of arrays constructed in memory. The proof allows arbitrary cancellation in this entire range. The original file also contains a conditional route using FixedAccuracy. The new direct results use no such premise.

## What is left

Read HighOverlapCore in [Result.lean](extensions/Result.lean) and Remainder in [Residual.lean](extensions/Residual.lean). To obtain a full proof it suffices to prove the disk in the simultaneous regime recorded there. For a potential violating pair after descent we must have

- d > (2R)^87 ≥ 2^87 and 1 ≤ R < 13/12
- r > (2R)^70 and m > d²(2R)^70
- s < 3/7 and x + y + 5s²/32 > 4
- 3d⁴ ≤ 16R²rm
- combined input energy greater than (2R)^36 times output energy
- real cosine of U and V below −(1 − 2^−36).

A failure outside the high-overlap regime is reduced to one inside it. This is an existence implication. A low-overlap pair is not automatically excluded.

## Verification

Use Lean 4.24.0 with mathlib v4.24.0. The project includes a Lake file, the frozen combined source from the supplied ZIP and 14 extension modules. The entry point imports only mathlib modules. The combined file and the individual modules are alternative build modes, as they declare the same names.

~~~sh
lake update
lake exe cache get
lake env bash verify.sh
~~~

Use `lake env bash verify.sh --modules` to also recompile the separate chain. The verification transcript in [standalone.txt](verification/standalone.txt) was produced directly with the matching Lean compiler and a locally prepared mathlib cache. The script checks the frozen source hash, compares all module bodies to the assembled source, and treats compiler warnings as errors. See the printed theorem hypotheses in addition to the kernel axiom reports. The script `python3 assemble.py` regenerates the combined file after changes to the extension modules.

## Attribution

The one-vertex compression method and its equal-label estimate are in Zhu, Ren and Liu, [Sharp Two-Cut Trade-offs and Three-Cut Separations for Restricted Partition Rank](https://arxiv.org/pdf/2612.31998v1), Lemma 6.3. Here the third summand of their estimate is omitted by setting its rank to zero. The direct proof uses sparse rows over both fields and only two sets of compression sizes. The original directional estimate is related to their Corollary 7.2 and the paper's use of arithmetic tensor geometry. The directional target and the three-cut question in §8.4 are distinct. No claim of research priority is made.
