# My Research Journal

**Entry 01 · December 2026 · Two squares, no collisions. Why did the score change?**

[Illustrated PDF](My-Research-Journal.pdf) · [The experiment](six.md) · [Contribution record](../CONTRIBUTIONS.md) · [Home](../README.md)

I wanted a student who had never studied matrices to be able to question a result about rank. So I began with something you can see. Do any two marks share a row or a column?

*This is a retrospective account prepared with AI assistance. The worked proof below is AI-assisted.*

## What was my first conjecture?

I wanted to know how far counting could take us. The first conjecture in the lab was that two boards with the same number of marks and the same collision count $D$ must have the same score $W$.

Here a collision is an unordered pair of marks in one row or one column. The score adds the ranks of two matrices. Throughout the main experiment the board is $3 \times 3$, the second mask contains only the top-left square and its weight is $2^{22}$. Row and column numbers below start at 1.

## Why did it seem plausible?

Move the top mark on board 84 from right to left. On board 81 the first column now contains two marks. The collision count rises from 0 to 1 and the score rises from 6 to 10. That made collisions worth testing. It also left another question. What else did that move change?

## Which experiment challenged it?

The search returned boards 10 and 20. Each has two marks, no collisions and an empty top-left square. The second rank still changes by one.

| Board | Marked squares | $D$ | Rank of $A$ | Rank of $V$ | $W$ |
| --- | --- | ---: | ---: | ---: | ---: |
| 10 | (1,2), (2,1) | 0 | 2 | 7 | 9 |
| 20 | (1,3), (2,2) | 0 | 2 | 6 | 8 |
| 34 | (1,2), (2,3) | 0 | 2 | 6 | 8 |

Boards 10 and 20 refute the conjecture. Board 34 makes it easier to isolate what changed. Keep the upper mark of board 10 fixed. Move only the lower one to the rightmost column. The first column is now empty.

## How did I revise the conjecture?

The revised rule applies to two marks in different rows and different columns. These rows and columns pick out a rectangle of four cells. The revised rule asks whether the top-left square belongs to this rectangle, even when that square is empty.

- If both the first row and the first column contain a mark, $W=9$.
- Otherwise, $W=8$.

The rule fits all 18 boards. A count explains the sizes of the groups. A separate argument explains their scores.

## What help did I get from AI?

AI suggested counting collisions, wrote the search code and identified the counterexample. It then found the corner condition, checked the 18 boards and drafted the arguments below. I asked for an explanation a student could check using school algebra.

## Which step did I prove myself?

My contribution here was choosing the question, shaping the experiment around a failed guess and asking for a proof that a student could follow. I have not recorded an independent proof of the rank step. The worked proof is included so anyone can check it, question it or offer a different one.

## What can I still not explain?

Every permutation board scores 6. How can I show, without checking all 511 boards, that every other nonempty board scores at least 8? The step that breaks down is easy to locate. When two marks share a row, an equation may have to add several numbers instead of copying just one.

## Elementary proof

### Count the rectangles

Omit one of three rows and one of three columns. The remaining four squares give two diagonals. Choosing one diagonal recovers the marks uniquely, so there are $3 \cdot 3 \cdot 2=18$ boards. To keep the top-left corner, omit a row other than the first and a column other than the first. This gives $2 \cdot 2 \cdot 2=8$ boards, leaving 10.

### Find the first rank

Let $P$ be the zero-one board, $x$ its nine entries read row by row as a column and $e$ the column with only the first entry equal to 1. For a real weight $c$ different from 0 and 1, set

$$
A=xx^T+c ee^T,\qquad V_{(i,j),(k,l)}=I_{(i,j),(k,l)}-A_{(i,l),(k,j)}.
$$

Every column of $A$ is a combination of $x$ and $e$. A marked square away from the corner gives the column $x$. The corner column is either $ce$ or $x+ce$, so we can recover $e$ as well. The two columns $x$ and $e$ are independent because $x$ has a mark away from the corner. Thus $A$ has rank 2.

### Count free choices in nine equations

Arrange the nine unknowns of $Vy=0$ on the board and let $h=y_{11}$. Ordinary elimination leaves one pivot for each variable determined by the others. If $f$ numbers may be chosen freely, the rank is $9-f$.

By the definition of $V$, the equation at square $(i,j)$ is

$$
y_{ij}=\sum_{k,l}P_{il}P_{kj}y_{kl}+c\,\mathbf{1}_{(i,j)=(1,1)}h.
$$

Ignore the corner term for a moment. There is at most one mark in row $i$ and at most one in column $j$. If either is absent, the sum vanishes. Otherwise there is exactly one nonzero product. Copy the number at the intersection of the second mark’s row and the first mark’s column.

Outside the rectangle every number is zero. Inside it each marked square copies itself, so we can choose two numbers freely. The two unmarked squares copy each other and share one more free number. Conversely, any three choices made this way solve the equations without the corner term.

### Put back the corner term

- **Corner outside the rectangle.** The equation is $h=ch$. Since $c\ne1$, this still sets $h=0$. There are three free choices. The score is $2+(9-3)=8$.
- **Marked corner.** The equation is $h=h+ch$. Since $c\ne0$, this forces $h=0$. We lose one free choice.
- **Unmarked corner inside.** Write $v$ for the opposite number. We have $v=h$ and $h=v+ch$. Substitution gives $ch=0$, so $h=v=0$. Only one free choice is lost because these two numbers were already equal.

In either inside case there are two free choices and the score is $2+(9-2)=9$.

**Test the assumption.** Change only the weight to 1 on board 20. Now $h=h$ leaves an extra free number. The first rank is still 2, so the score becomes $2+(9-4)=7$. This uses a different weight from the original search.

### Why the six permutations score 6

Put one mark in each row and column. The available columns give $3\cdot2\cdot1=6$ arrangements. Before the corner term, the three marks give three free numbers. Each of the three pairs of marks defines two opposite unmarked squares that copy each other. These pairs partition all six unmarked squares because each square determines its unique row mark and column mark. That gives another three choices.

The corner is always inside the occupied rows and columns. As above, the corner term takes away exactly one free choice. The first rank is still 2. Thus $f=3+3-1=5$ and $W=2+(9-5)=6$.

This proves the scores of those six boards. Excluding every other nonempty board from scores below 8 still relies on the [finite enumeration](six.md#3-reproduce-the-finite-result) in this project. Neither the argument nor the search settles CircleCore or Three-Cut. No Lean verification of this journal proof is claimed.

[Reproduce the checks](../experiments/check-journal.mjs) · [Contribute an alternative proof](../CONTRIBUTING.md)
