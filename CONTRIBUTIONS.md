# How AI and I worked on MathForge

For instructions on sharing your own work, see [How to contribute](CONTRIBUTING.md).

I approached both projects using the linear algebra and proof techniques I knew. My role included checking what the stated assumptions allowed us to conclude. AI developed the more advanced arguments and wrote the Lean formalizations.

I also proposed most of the later revisions. I asked AI to compare the Lean statements with the original definitions and to identify exactly where each proof still relied on an assumption.

## CircleCore

I proposed attacking CircleCore directly. If we could prove the disk inequality on its own, we could avoid rebuilding the full theory of arithmetic tensor geometry. I asked for the remaining gap to be stated explicitly.

AI derived the advanced bounds using the one-vertex compression estimate of Zhu, Ren and Liu, then formalized the covered cases and the reduction to HighOverlapCore in Lean. The general case remains open in this work.

## The Three-Cut Problem

I suggested exploring arithmetic tensor geometry and questioned whether the argument actually settled the original problem. In reviewing revisions, I asked which steps Lean checked and which still required an external result.

AI developed the advanced averaging and rank estimates and wrote the Lean formalization. The three-to-two reduction stands on its own. The cancellation bound still assumes Directional72. Whether the approximation exists at (1, 1, 3.6) remains unresolved here.

The classroom derivation and the formalized reduction use different averaging arguments.

## Platform design

I conceived MathForge, designed the learning sequence and directed each round of revisions. AI designed the user interface and wrote the website code. We developed the two arguments outside MathForge. I then chose to bring the unfinished steps into the lab so students could test ideas and contribute.

## Documentation and reproduction

AI helped revise this documentation and produced the one-move example and verification script. The script reuses the lab's rank calculation and checks the finite experiment. It is separate from the Lean development.

## Current investigation

The [rank notebook](docs/six.md) assumes a second course in linear algebra. This describes its intended audience. AI identified the permutation pattern in the search output, highlighted the missing score of 7, checked the distribution using SymPy and drafted the exercises. The notebook leaves the structural proofs to the reader.

For future entries, distinguish the original prediction, the calculation, any hints or code supplied by others, and the argument the author can justify. Record failed attempts with the first step that remains uncertain.
