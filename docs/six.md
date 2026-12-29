# Rank Minimization and Permutation Structures in Binary Tensor Models

**Working notebook · Experiment 01**  
[Open the challenge](https://mathforge-proof-lab.vercel.app/#research/challenge) · [Source](../experiments/six.mjs) · [Record a contribution](../CONTRIBUTING.md)

Why do six boards tie for first place? And why does no board finish just one point behind them?

You will need outer products, rank, null spaces and the rank–nullity theorem. The four indices below are a way to label matrix entries. No prior tensor theory is needed.

## 1. Predict before calculating

Number the cells from 0 to 8, reading across each row. A filled cell at position $k$ contributes $2^k$ to the board ID. [Board 84](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.84.1.4194304) fills cells 2, 4 and 6. Move cell 2 to cell 0 to obtain [board 81](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.81.1.4194304).

Both boards have one filled cell in every row. Which column counts change? Write down a prediction about the score before checking it.

## 2. Build the matrices

Let $P$ be a nonzero binary $3\\times 3$ board. Stack its rows in order to get a column $x$ of length 9. Let $e$ have a 1 in position 0 and zeros elsewhere. Work over the reals with $c=2^{22}$.

$$
A=xx^T+c ee^T.
$$

Label each row and column of $A$ by a pair. The pair $(i,j)$ represents position $3i+j$, with indices starting at zero. Form a second matrix by swapping the second and fourth indices and subtracting from the identity.

$$
V_{(i,j),(k,l)}=I_{(i,j),(k,l)}-A_{(i,l),(k,j)}.
$$

The score is $W=\\operatorname{rank}(A)+\\operatorname{rank}(V)$.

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

The minimum occurs at 84, 98, 140, 161, 266 and 273. Each board has one filled cell per row and column. There are exactly $3!=6$ permutation matrices, so these are all of them. This settles the classification by enumeration for these inputs. A structural explanation remains to be written here.

## 4. Work through one question at a time

1. **Why do permutation boards score 6?** Start with board 273, the identity. Write a vector of length 9 as a three-by-three array $Y$. Compute the action of $V$ on that array. Which arrays satisfy $VY=0$ when interpreted in row order? Count the free parameters. Then ask which parts survive when you change the permutation while keeping $e$ fixed.
2. **Can another board do better?** Seek a lower bound that applies to all nonempty boards. First determine when $x$ and $e$ are dependent. Check that exceptional case separately before assuming the first rank is 2.
3. **Why is 7 missing?** List the rank pairs compatible with 7. Translate each into a required nullity of $V$. Write down exactly which possibility you can exclude and why.
4. **What happens in other dimensions?** Replace 3 by $d$ in the indexing and use vectors of length $d^2$. Keep the same corner and weight. Try $d=2$ on paper before testing $d=4$. Does the set of minimizers still consist of precisely the $d!$ permutation boards? Treat this as a question.

The supplied script runs only the three-by-three case. The experiment does not resolve HighOverlapCore or Three-Cut. No Lean verification of the proposed structural arguments is claimed.

## 5. Keep a research record

For each attempt, record the date, your prediction before running the code, one reproducible calculation, the last step you can justify, and the next question. Credit assistance separately. If you later formalize a lemma in Lean, include its exact hypotheses and compare its conclusion with the original question.

The experiment and prompts are AI-assisted. [Contribution record](../CONTRIBUTIONS.md) · [Back to MathForge](../README.md)
