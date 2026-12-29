# MathForge

**A personal laboratory for experimental mathematics**

Start with a question you can test. Change one object, make a prediction and try to break it. Save the step you can justify and the question you still have.

[Open MathForge](https://mathforge-proof-lab.vercel.app/#home) · [Voting and chalk](docs/invitations.md) · [My Research Journal](docs/journal.md) · [Experiment notes](docs/six.md) · [How to contribute](CONTRIBUTING.md) · [77-second guide](https://mathforge-proof-lab.vercel.app/guide.mp4)

## Why I built MathForge

In 2025, four classmates and I studied a sound we knew from school. What makes chalk scraping a board so annoying? We modeled contact area and related it to a measure of annoyance. Even after fitting a curve, a question remained. How much could one measurement change the answer?

In my later voting paper, I asked how many voters would need to switch to fixed alternative ballots to change an election result. I found two examples in which the same three rules appear in opposite orders of robustness. The definition of a measure determines what we can conclude from it.

Those projects help explain what I want students to do here. Choose something to measure, question a result and leave an experiment another person can check. My work with AI on tensor problems added a further question about the limits of a proof.

## My combinatorial work

Before sharing my notes with AI, I counted the 511 nonempty boards and the six permutation boards. I defined a collision as a pair of marks sharing a row or column. I proved that on an n × n board with exactly n marks, zero collisions characterize permutation matrices.

I then counted the 18 ways to place two marks in different rows and columns on a 3 × 3 board. I noticed that the two occupied rows and columns form a rectangle. Does it include the top-left corner, even when that square is empty? I counted eight cases where it does and ten where it doesn’t.

AI wrote the search code, found the counterexample on boards 10 and 20, checked the scores and helped draft the matrix-rank arguments. I have not independently proved the rank step. See the [contribution record](CONTRIBUTIONS.md#pattern-investigation) and [updated journal](docs/journal.md) for the division of work. Earlier PDF and app editions predate this correction.

## Two open invitations

[Read the exact rules and data](docs/invitations.md) · [Open a public observation](https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml)

- **Voting.** The paper gives two of six strict rankings. Can you construct a third? Try the three- or four-voter editor in **Voting** on the home page. Explain why your smallest set of changed ballots really is minimal.
- **Chalk and sound.** Remove one group of measurements. Does the fitted minimum stay strictly inside the original range? Report one counterexample or check the discrepancy between our printed equation and a fresh fit.

Open [MathForge.html](MathForge.html) and scroll to **What makes a good measure?** Both labs work offline. You can attach your inputs and result to a private journal entry before deciding what to share.

The two papers predate these classroom activities. AI helped develop the follow-up questions, interactive proofs and code. The [source notes](docs/invitations.md) identify the authors and pages behind each activity. The original papers are not bundled here.

## My Research Journal

**[Two squares, no collisions. Why did the score change?](docs/journal.md)**

I wanted a student who had never studied matrices to be able to challenge a result about rank. Boards 10 and 20 have two marks each. Neither has a collision. Why does one score 9 and the other 8?

[Read the illustrated entry](docs/My-Research-Journal.pdf) or open **My Research Journal** in [MathForge.html](MathForge.html). Try a prediction, switch among all 18 two-mark examples and follow the [elementary proof](docs/journal.md#elementary-proof). The entry credits AI assistance and identifies the step that still needs an argument. Choose **Write your own entry** to record a different attempt privately.

## From binary patterns to permutations

Find three squares on a 3 × 3 board with no two in the same row or column. How many different arrangements can you construct? What changes on a 4 × 4 board?

The **Investigate the pattern** link in [the offline edition](MathForge.html) opens a counting lab. Download the HTML file and open it in your browser. The permanent site may still serve the previous edition until redeployment. Save an argument or a failed conjecture in My Notebook. The original four levels, custom lesson editor, proof trees and research workspaces remain available.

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

## Three parts of the investigation

| Part | What you can do | Status |
| --- | --- | --- |
| [Count pairs](docs/six.md#count) | Relate collision-free boards to permutations. Try a proof in both directions. | Proof exercise |
| [Learn matrix rank](docs/six.md#learn) | Compare two boards with the same cell count and collision count. | Finite computation with a reproducible counterexample |
| [Explore further](docs/six.md#explore) | Explain why the six permutations score 6. Can another board score less than 8? | [Worked proof for permutations](docs/journal.md#why-the-six-permutations-score-6). Excluding the other boards still relies on enumeration. |

The [experiment script](experiments/six.mjs) checks all 511 nonempty first masks. The [research notes](docs/six.md) separate these observations from the advanced AI-assisted arguments.

Pattern searches save the tested claim, the matching boards with their scores and your observation together. Open **My Notebook → Binary patterns** to replay the comparison. Choose **Journal entry** to reflect privately or **Use in research note** to prepare a workshop draft. Only the separate submission step sends a note for review.

## How to Contribute

**I welcome observations, counterexamples, unfinished proofs and failed approaches.** A useful note gives the next person something precise to check. No coding experience is needed.

1. Open [Why exactly six?](https://mathforge-proof-lab.vercel.app/#research/challenge). Three of the six patterns are shown. Try to find another, or test a rule that you think they share.
2. Select **Write an explanation**. Describe your prediction, the board you tested, what happened and one remaining question. Credit any help you used.
3. Choose **Preview note → Export JSON**. To submit, [open the workshop](https://mathforge-proof-studio.halvedbramble512.chatgpt.site/#research/write), choose **Draft options → Import JSON**, sign in, preview the note and select **Send for review** after confirming permission.

The public lab saves work in your browser. Exporting a file leaves it on your device. Only the workshop sends notes to the editorial queue.

Prefer an open discussion? [Post a public mathematical observation on GitHub](https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml). For lesson ideas, corrections and a worked example, see [CONTRIBUTING.md](CONTRIBUTING.md).

## Two ideas I’d like to take further

I proposed the approaches below and talked them through with an OpenAI model. Both investigations began outside MathForge. One question kept coming up. Did the statement checked in Lean still match the question we started with?

- **[CircleCore](https://mathforge-proof-lab.vercel.app/#research/circlecore).** I suggested trying to prove the disk inequality directly. The remaining case is called `HighOverlapCore`. Can the two rank constraints rule out a point that the numerical bounds alone allow?
- **[Three-Cut](https://mathforge-proof-lab.vercel.app/#frontier).** I suggested trying arithmetic tensor geometry. The reduction to two cuts stands on its own. The cancellation estimate still assumes `Directional72`. Can you prove a useful bound without that assumption, even in a special case?

The AI developed the advanced derivations and wrote the Lean formalizations. I haven’t independently checked every step. [Read the research record](https://mathforge-proof-lab.vercel.app/#research/background) or [see who contributed what](CONTRIBUTIONS.md).

I’m still learning the mathematics behind tensor ranks and the estimates used here. I’ll return to these proofs when I can work through the arguments on my own. I think both ideas are worth pursuing, and I’d love to see where others can take them.

[Share a calculation, a missing step or a counterexample](https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml). Please include your assumptions so someone else can check your idea.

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
| August 2025 | Team paper on chalk, contact area and annoyance. |
| September 2026 | I began thinking about AI-assisted mathematical exploration. This date is from memory. |
| September 27, 2026 | Manuscript on fixed-alternative voting robustness. |
| By December 27, 2026 | The Three-Cut investigation had produced partial results in a restricted model. |
| By December 28, 2026 | The CircleCore investigation had isolated a remaining case. The lab had grown from individual experiments into four learning levels, notebooks and lesson authoring. The first working version is undated. |
| December 28, 2026 (Pacific time, December 29 UTC) | I published the documentation and source archive on GitHub. |

## Run locally

Download this repository using **Code → Download ZIP**, extract it and run `python3 -m http.server 8000 --directory site` from the repository root. Visit http://localhost:8000. The static edition supports local experiments and exports. [Technical documentation](docs/TECHNICAL.md)


For supervised collaboration, see [Research Rooms](ROOMS.md). For the separate editorial workshop, see [the workshop guide](workshop/README.md).
