# MathForge

**An interactive mathematics lab — from exploration to conjecture to proof.**

[Launch MathForge](https://mathforge-proof-lab.vercel.app/) · [Watch the 77-second guide](https://mathforge-proof-lab.vercel.app/guide.mp4) · [Download source](MathForge-GitHub-Ready.zip)

[![MathForge contribution workspace](docs/images/guide-2.jpg)](https://mathforge-proof-lab.vercel.app/)

## See it in action

[![Watch the narrated lesson-building demonstration](docs/images/demo.jpg)](https://mathforge-proof-lab.vercel.app/guide.mp4)

[Watch the tree lesson (1:17)](https://mathforge-proof-lab.vercel.app/guide.mp4) · [Watch the square example (0:50)](https://mathforge-proof-lab.vercel.app/contribute.mp4)

The images are frames from the recorded MathForge walkthrough.

## Why I started MathForge

I wanted to see how far I could get with open mathematical problems well beyond my current knowledge. With AI assistance, I explored tensor problems and ideas from arithmetic tensor geometry. I repeatedly asked whether the Lean statements matched the original questions and where additional assumptions entered an argument.

That experience inspired MathForge: a place where learners can experiment, develop conjectures, identify gaps and leave a precise question for someone else. The original research attempts took place outside the platform.

## Development timeline

The dates below distinguish the initial concept, documented research milestones, platform development and public release. The September entry is my retrospective account, not a GitHub commit record.

| Period | Milestone |
| --- | --- |
| September 2026 | **Initial concept.** My idea for MathForge began when I encountered OpenAI's collection of more than 700 documents. I started thinking about how AI could help me explore mathematics beyond my current level. |
| By December 27, 2026 | **Three-Cut research.** I directed an AI-assisted investigation of the equal four-cycle tensor problem, developing partial results in a restricted model while leaving the general conjecture open. |
| By December 28, 2026 | **CircleCore research.** I pursued a direct approach and directed revisions to the argument. AI developed advanced derivations and Lean formalizations, including a reduction to the unresolved HighOverlapCore case. |
| By December 28, 2026 | **First platform and successive iterations.** I turned the research experience into an interactive proof lab, directing its evolution from individual experiments to four learning levels, research workspaces, configurable experiments, notebooks, proof trees and contribution workflows. AI designed the interface and implemented the code. The exact date of the first working version is not established here. |
| December 28, 2026 (Pacific time; December 29 UTC) | **Public GitHub release.** The repository was created and the project documentation and source archive were published. This marks public release on GitHub, not the beginning of the project. |

## Explore the lab

| Level | Interactive experience |
| --- | --- |
| Foundations | [Explore shared edges and counting](https://mathforge-proof-lab.vercel.app/#start) |
| Olympiad | [Explore optimization and proof](https://mathforge-proof-lab.vercel.app/#balance) |
| Undergraduate | [Explore rank and compression](https://mathforge-proof-lab.vercel.app/#compression) |
| Research | [Investigate CircleCore](https://mathforge-proof-lab.vercel.app/#research/circlecore) and [Three-Cut](https://mathforge-proof-lab.vercel.app/#frontier) |

## Create and contribute

![Lesson-building walkthrough](docs/images/guide-25.jpg)

Bring your own question. Configure mathematical objects, measurements, constraints and hints; preview an experiment and record evidence. The collaborative edition accepts submissions for review. The static edition supports local drafts and export.

![Experiment walkthrough](docs/images/guide-45.jpg)

[Build an investigation](https://mathforge-proof-lab.vercel.app/#contribute) · [Collaborative edition](https://mathforge-proof-studio.halvedbramble512.chatgpt.site/)

## Research: progress, not a claim of completion

CircleCore and Three-Cut are two research investigations. The Lean development establishes partial results and reduces a remaining case to HighOverlapCore. Neither the full direct proof nor the separate three-cut question is claimed solved. [Explore the remaining gap](https://mathforge-proof-lab.vercel.app/#research/background) or [try the challenge](https://mathforge-proof-lab.vercel.app/#research/challenge).

## How I directed the project

I conceived the platform, set its educational goals and directed successive iterations: from individual experiments to four learning levels, then research workspaces, open-ended lesson authoring and contribution tools. AI designed the UI and implemented the website code under my direction. In the mathematical work, I proposed research directions and most later revisions; AI developed advanced derivations and Lean formalizations. See [CONTRIBUTIONS.md](CONTRIBUTIONS.md) for the detailed division of work.

## Source and documentation

Download and extract [the complete project](MathForge-GitHub-Ready.zip). Open `site/index.html` or run `python3 -m http.server 8000 --directory site` from the extracted MathForge directory. The archive includes source, Lean files, videos, historical experiments and the collaborative edition. See [technical documentation](docs/TECHNICAL.md) for details.
