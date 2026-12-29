# How AI and I worked on MathForge

For instructions on sharing your own work, see [How to contribute](CONTRIBUTING.md).

My background is in Olympiad mathematics. I use examples, counting arguments and counterexamples to explore a problem. I am learning how matrix rank, outer products and tensor representations connect to those questions.

For CircleCore and Three-Cut, I proposed the approaches and discussed them with an OpenAI model. I asked whether the Lean statements matched the original questions and which steps needed extra assumptions. The AI developed the advanced derivations and wrote the formalizations. I have not independently verified all of that mathematics.

## Two earlier research projects

I am one of five authors of the chalk study with Maximilian Ng, Joshua Cheung, Haoyang Dong and Jizheng Li. The model and data are credited to the team. I am the sole listed author of the voting manuscript.

I chose to turn these projects into public invitations. AI proposed the six-order extension and the leave-one-group-out challenge, implemented both simulators, and helped write this account. AI adapted the argument in Proposition 2 of the voting manuscript into an interactive proof and drafted the exercise on averaging repeated measurements. The new fit and comparison are follow-up calculations. See [the original attributions and experimental conditions](docs/invitations.md).

## CircleCore

I proposed attacking CircleCore directly. If we could prove the disk inequality on its own, we could avoid rebuilding the full theory of arithmetic tensor geometry. I asked for the remaining gap to be stated explicitly.

AI derived the advanced bounds using the one-vertex compression estimate of Zhu, Ren and Liu, then formalized the covered cases and the reduction to HighOverlapCore in Lean. The general case remains open in this work.

## The Three-Cut Problem

I suggested exploring arithmetic tensor geometry and questioned whether the argument actually settled the original problem. In reviewing revisions, I asked which steps Lean checked and which still required an external result.

AI developed the advanced averaging and rank estimates and wrote the Lean formalization. The three-to-two reduction stands on its own. The cancellation bound still assumes Directional72. Whether the approximation exists at (1, 1, 3.6) remains unresolved here.

The classroom derivation and the formalized reduction use different averaging arguments.

## Where I paused

I’m still learning the mathematics behind tensor ranks and the estimates used here. I’ll return to these proofs when I can work through the arguments on my own. I think both ideas are worth pursuing, and I’d love to see where others can take them.

[Share a step others can check](https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml).

## Platform design

I conceived MathForge, designed the learning sequence and directed each round of revisions. AI designed the user interface and wrote the website code. We developed the two arguments outside MathForge. I then chose to bring the unfinished steps into the lab so students could test ideas and contribute.

## Pattern investigation

I chose to start the project with combinatorics and to separate proof exercises from computational evidence. AI suggested the row and column collision counts, identified the permutation pattern in the enumeration, flagged the missing score of 7 and wrote the comparison code and notebook prompts. AI also helped prepare these documents.

I asked for an elementary proof and for a journal that records how a guess fails. AI identified the corner condition, checked all 18 cases, drafted the counting and elimination arguments and wrote the implementation. [My Research Journal](docs/journal.md) is an AI-assisted retrospective. The worked proof explains the two-mark cases and the scores of the six permutations. I have not recorded an independent proof of the rank step. The remaining lower bound for the other boards rests on enumeration in this project.

For future entries, distinguish the original prediction, the calculation, any hints or code supplied by others, and the argument the author can justify. Record failed attempts with the first step that remains uncertain.
