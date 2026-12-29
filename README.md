# MathForge

A personal mathematics lab for testing conjectures and finding the step a proof still needs.

[Open the lab](https://mathforge-proof-lab.vercel.app/#home) · [Try the first challenge](https://mathforge-proof-lab.vercel.app/#research/challenge) · [How to contribute](CONTRIBUTING.md) · [Watch the 77-second guide](https://mathforge-proof-lab.vercel.app/guide.mp4)

## Can moving one square change the score?

These boards each have three filled squares. Move the upper-right square to the upper left. Before opening the second board, predict what will happen to the score, the sum of two matrix ranks.

[![Two grids with the top square moved from right to left. The other two squares stay fixed.](docs/images/one-move.svg)](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.84.1.4194304)

[Inspect board A](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.84.1.4194304) · [Inspect board B](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.81.1.4194304)

<details>
<summary>See the result and the next question</summary>

Board A scores 2 + 4 = 6. Board B scores 2 + 8 = 10. The number of selected squares alone cannot determine the score. Which feature of their arrangement matters?

In both trials the second mask selects only the upper-left corner and has weight 2²². An AI-assisted search checked all 511 nonempty first masks under those conditions. Exactly six attained the minimum of 6. The search identifies the winners. Why do they win?

[Reproduce the enumeration](docs/six.md)

</details>

## Research notebook

[**Rank Minimization and Permutation Structures in Binary Tensor Models**](docs/six.md) is a working investigation for readers familiar with matrix rank and null spaces. Start with a puzzle from the enumeration. Six boards score 6, ten score 8, and **none scores 7**. What rules out the missing value?

The notebook defines the two matrices, gives a hand calculation to try and separates the finite search from questions about larger boards. New arguments belong in the notebook with their assumptions and credits.

## How to Contribute

**I welcome observations, counterexamples, unfinished proofs and failed approaches.** A useful note gives the next person something precise to check. No coding experience is needed.

1. Open [Why exactly six?](https://mathforge-proof-lab.vercel.app/#research/challenge). Three of the six patterns are shown. Try to find another, or test a rule that you think they share.
2. Select **Write an explanation**. Describe your prediction, the board you tested, what happened and one remaining question. Credit any help you used.
3. Choose **Preview note → Export JSON**. To submit, [open the workshop](https://mathforge-proof-studio.halvedbramble512.chatgpt.site/#research/write), choose **Draft options → Import JSON**, sign in, preview the note and select **Send for review** after confirming permission.

The public lab saves work in your browser. Exporting a file leaves it on your device. Only the workshop sends notes to the editorial queue.

Prefer an open discussion? [Post a public mathematical observation on GitHub](https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml). For lesson ideas, corrections and a worked example, see [CONTRIBUTING.md](CONTRIBUTING.md).

## Why I built it

I started by asking AI to help me work through tensor problems beyond my coursework. I kept coming back to one question. If Lean checked an argument, had we actually proved the statement we started with?

In the Three-Cut investigation, the distinction mattered. A reduction stood on its own, but a cancellation bound still depended on an assumption called `Directional72`. I wanted a place where someone else could see exactly where the argument stopped and try a smaller question.

Both investigations began outside MathForge. I chose the problems, designed the learning sequence and directed revisions. AI designed the interface, implemented the website, developed the advanced derivations and wrote the Lean formalizations. [Read the division of work](CONTRIBUTIONS.md).

## Explore the lab

| Starting point | Try this |
| --- | --- |
| [Foundations](https://mathforge-proof-lab.vercel.app/#start) | Change an edge and count what survives. |
| [Olympiad](https://mathforge-proof-lab.vercel.app/#balance) | Find a minimum, then explain why no smaller value works. |
| [Undergraduate](https://mathforge-proof-lab.vercel.app/#compression) | Change a dimension and compare rank bounds. |
| [CircleCore](https://mathforge-proof-lab.vercel.app/#research/background) | Inspect the reduction to the unresolved `HighOverlapCore` case. |
| [Three-Cut](https://mathforge-proof-lab.vercel.app/#frontier) | Separate the proved reduction from the conditional estimate. |

Neither general problem is solved here. The six-pattern experiment concerns a finite family.

[Build your own lesson](https://mathforge-proof-lab.vercel.app/#contribute) · [Watch the square example (50 seconds)](https://mathforge-proof-lab.vercel.app/contribute.mp4)

[![Lesson editor walkthrough](docs/images/guide-25.jpg)](https://mathforge-proof-lab.vercel.app/guide.mp4)

## Development timeline

| Date | Milestone |
| --- | --- |
| September 2026 | I began thinking about AI-assisted mathematical exploration. This date is from memory. |
| By December 27, 2026 | The Three-Cut investigation had produced partial results in a restricted model. |
| By December 28, 2026 | The CircleCore investigation had isolated a remaining case. The lab had grown from individual experiments into four learning levels, notebooks and lesson authoring. The first working version is undated. |
| December 28, 2026 (Pacific time, December 29 UTC) | I published the documentation and source archive on GitHub. |

## Run locally

[Download the source archive](MathForge-GitHub-Ready.zip), extract it and run `python3 -m http.server 8000 --directory site` inside the MathForge directory. Visit http://localhost:8000. The static edition supports local experiments and exports. [Technical documentation](docs/TECHNICAL.md)
