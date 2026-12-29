# From Binary Patterns to Permutations

*A combinatorial investigation of rank minimization*

[Home](../README.md) · [My Research Journal](journal.md) · [Experiment code](../experiments/six.mjs) · [Contribution guide](../CONTRIBUTING.md)

## Count

Start with an n × n board. Select any set of cells. Two selected cells collide if they share a row or a column. A row with three cells contains three unordered pairs, even though it has only two gaps between adjacent cells.

Write $r_i$ for the number of selected cells in row $i$, and $c_j$ for the number in column $j$. Define

$$
R=\sum_i \binom{r_i}{2},\qquad C=\sum_j \binom{c_j}{2},\qquad D=R+C.
$$

**First proof exercise.** Can a pair be counted by both sums? Try an empty board and then a board with one cell. What does each example tell you about the claim that zero collisions guarantee a permutation?

**Four goals for a handwritten argument**

1. Count the nonempty 3 × 3 boards. Explain the subtraction in $2^9-1$.
2. Count boards with one selected cell per row and per column, first for three rows, then for n rows.
3. Give a bijection between those boards and permutations. State the inverse map.
4. Show that exactly n selected cells and $D=0$ together characterize permutation matrices. Prove both implications. Identify where the count n is essential.

These are exercises. Add your own argument with a date and an account of any assistance.

## Learn

A rank counts independent columns. Try to predict the rank cost W from the simpler collision count D. Here is a test that fails even when the number of selected cells stays fixed.

| Board | Selected positions, numbered from zero | R | C | D | W |
| --- | --- | ---: | ---: | ---: | ---: |
| [10](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.10.1.4194304) | 1, 3 | 0 | 0 | 0 | 9 |
| [20](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.20.1.4194304) | 2, 4 | 0 | 0 | 0 | 8 |

The search program found this pair. It refutes the claim that the cell count and D together determine W. Can you design another measurement that distinguishes them? Test your measurement on a different pair. When you are ready, compare it with the [corner rule and its proof](journal.md#elementary-proof).

The next section introduces the matrix calculation. You can finish the counting exercises without it.

## 1. Predict before calculating

Number the cells from 0 to 8, reading across each row. A filled cell at position $k$ contributes $2^k$ to the board ID. [Board 84](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.84.1.4194304) fills cells 2, 4 and 6. Move cell 2 to cell 0 to obtain [board 81](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.81.1.4194304).

Both boards have one filled cell in every row. Which column counts change? Write down a prediction about the score before checking it.

## 2. Build the matrices

Let $P$ be a nonzero binary $3\times 3$ board. Stack its rows in order to get a column $x$ of length 9. Let $e$ have a 1 in position 0 and zeros elsewhere. Work over the reals with $c=2^{22}$.

$$
A=xx^T+c ee^T.
$$

Label each row and column of $A$ by a pair. The pair $(i,j)$ represents position $3i+j$, with indices starting at zero. Form a second matrix by swapping the second and fourth indices and subtracting from the identity.

$$
V_{(i,j),(k,l)}=I_{(i,j),(k,l)}-A_{(i,l),(k,j)}.
$$

The score is $W=\operatorname{rank}(A)+\operatorname{rank}(V)$.

**First hand check.** For board 84, the entries $V_{(0,0),(2,2)}$ and $V_{(0,0),(0,0)}$ are $-1$ and $1-c$. Derive both from the definition. Now calculate the same entries for board 81. Which entries of $A$ did you need?

<details>
<summary>Check the calculation</summary>

On board 81 the two entries are $0$ and $-c$. For the first, the relevant product is $P_{02}P_{20}$. For the second, the diagonal contribution is $1-P_{00}^2-c$. The computed rank pairs for boards 84 and 81 are respectively (2, 4) and (2, 8). Two entries alone do not establish these ranks.

</details>

## 3. Reproduce the finite result

Run `node experiments/six.mjs` from the repository root with Node.js 24. No installation of packages is needed. The script checks all 511 nonempty masks using integer elimination. The second mask and weight stay fixed.

| Score | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Boards | 6 | 0 | 10 | 56 | 145 | 294 |

The minimum occurs at 84, 98, 140, 161, 266 and 273. Each board has one filled cell per row and column. There are exactly $3!=6$ permutation matrices, so these are all of them. This settles the classification by enumeration for these inputs. The [elementary argument](journal.md#why-the-six-permutations-score-6) explains the scores of the six permutations. Excluding the remaining boards without a search is a separate task.

## Explore

The following questions use more linear algebra. Try the first before reading the worked proof. The rest are further tasks for this notebook.

1. **Why do permutation boards score 6?** Start with board 273, the identity. Write a vector of length 9 as a three-by-three array $Y$. Compute the action of $V$ on that array. Which arrays satisfy $VY=0$ when interpreted in row order? Count the free parameters. Then ask which parts survive when you change the permutation while keeping $e$ fixed.
2. **Can another board do better?** Seek a lower bound that applies to all nonempty boards. First determine when $x$ and $e$ are dependent. Check that exceptional case separately before assuming the first rank is 2.
3. **Why is 7 missing?** List the rank pairs compatible with 7. Translate each into a required nullity of $V$. Write down exactly which possibility you can exclude and why.
4. **What happens in other dimensions?** Replace 3 by $d$ in the indexing and use vectors of length $d^2$. Keep the same corner and weight. Try $d=2$ on paper before testing $d=4$. Does the set of minimizers still consist of precisely the $d!$ permutation boards? Treat this as a question.

The supplied script runs only the three-by-three case. The experiment does not resolve HighOverlapCore or Three-Cut. No Lean verification of the proposed structural arguments is claimed.

## Keep a research record

For each attempt, record the date, your prediction before running the code, one reproducible calculation, the last step you can justify, and the next question. Credit assistance separately. If you later formalize a lemma in Lean, include its exact hypotheses and compare its conclusion with the original question.

The experiment and prompts are AI-assisted. [Contribution record](../CONTRIBUTIONS.md) · [Back to MathForge](../README.md)
