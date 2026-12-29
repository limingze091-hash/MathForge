# MathForge

A proof lab for curious minds. Change a mathematical object, test a conjecture and decide what a proof would still need to show.

[Public lab](https://mathforge-proof-lab.vercel.app/) · [CircleCore](https://mathforge-proof-lab.vercel.app/#circlecore) · [Proof record](https://mathforge-proof-lab.vercel.app/#proof)

## Why I started MathForge

I wanted to see how far I could get with a problem that was well beyond the mathematics I knew. With help from AI, I began exploring open questions about tensors and experimenting with ideas from arithmetic tensor geometry.

I kept coming back to two questions. Did the statement in Lean say exactly what the original problem asked? And if an argument worked only under an extra assumption, where did we first need it?

Those questions changed what I wanted to build. I wanted another student to be able to take one step into a difficult problem, test an idea and leave a precise question for the next person. The original proof attempts took place outside MathForge. The lab grew out of trying to make that experience accessible to others.

## How I directed the project

I set the educational goals and directed each iteration. AI designed the user interface and wrote the website code. Three decisions shaped the lab.

- **Start with something a student can change.** I asked for experiments where students could discover a proof before reading it. In the [tree lesson](https://mathforge-proof-lab.vercel.app/#example/tree), attach a leaf and count what changes. Now remove an interior vertex instead. Which assumption did you lose?
- **Show where an argument stops.** I expanded the lab from guided problems to four levels, from foundations through Olympiad and undergraduate mathematics to open research. I asked for partial results, assumptions and remaining gaps to appear together.
- **Let contributors bring their own questions.** The first editor tied authors to a few examples. I asked for a blank starting point, configurable objects and a way to branch from an unfinished idea. [Build a lesson](https://mathforge-proof-lab.vercel.app/#contribute) or [watch the guide](https://mathforge-proof-lab.vercel.app/guide.mp4).

I proposed the direct approach to CircleCore and most of the later revisions to our arguments. AI developed the more advanced derivations and wrote the Lean formalizations. [Our contribution record](../CONTRIBUTIONS.md) describes the two investigations separately. Both leave open questions.

## Pattern lab

The home grid and #patterns work offline. The 2–5 grids calculate row and column pairs directly. For 3 × 3, the UI reads a 511-entry table generated from the exact matrix model in site/math.mjs. Run node experiments/check-patterns.mjs to compare every entry with the model and verify collision counts. The experiment uses fixed parameters. The original research lab still supports changing them.

My Notebook links to local pattern notes. A search attaches the claim, parameters and both boards or the number of successful checks to the observation. Inspecting either result preserves the pair. Editing a cell or changing the claim starts a fresh trial. Earlier single-board observations remain readable. Use **Use in research note** on a saved nonempty 3 × 3 observation to create a workshop draft. Its first board is attached, and both boards are described in the reasoning field. A personal archive is separate from workshop JSON.

The home grid and challenge merge previous discoveries from both local progress keys. Only a manual solution or an already recorded discovery advances the collection. Completing all three missing boards also makes the three examples available. A completed challenge leads to an explanation prompt.

## My Research Journal

- `#journal` opens the public retrospective. `#journal/proof` opens the worked proof and all 18 rectangles.
- `#journal/write` is the private seven-question editor. Drafts and saved entries use `mathforge:reflection:1` in browser storage. Download Markdown before changing devices or clearing storage. Nothing is posted. Browser storage can differ across file paths and origins.
- `#research/journal` keeps existing matrix trials under the name **Rank trials**. It uses the original storage key.
- `node experiments/check-journal.mjs` tests the page logic with isolated event targets, storage, evidence transfer and exact rank computations. It does not test browser layout or verify a Lean proof.
- Include `journal.js` and `My-Research-Journal.pdf` in both site and workshop assets. The offline build embeds it, the rank model and the experiment pages. Rebuild the release with `python3 -B offline.py MathForge.html`.

## Try the lab

1. On **Explore**, change the figure in the corner of any of the four illustrations. Open that level to try your example. Choose **All investigations** to filter the full directory by level.
2. In **Foundations**, switch teams. Compare the numbers of shared edges and possible messages. Use **Record a trial** to explain what changed.
3. In **My Notebook**, reopen the saved observation. In a longer investigation such as **The Windmill**, move from **Workspace** to **Evidence** and **Proof desk**. Reveal a hint only when you need one.
4. Under **Research**, choose CircleCore or the Three-Cut Problem. The CircleCore page leads to **Why exactly six?** and to the precise gap in the argument. The short scalar experiment, the small rank model and the formal proof files have separate pages.
5. **Contribute** offers two routes. Design a lesson for another student, or attach a reproducible experiment to a research note. Only the collaborative edition accepts submissions. The static edition supports local drafts, preview and export.

| View | Route |
| --- | --- |
| Explore | `#home` |
| Filtered investigation directory | `#catalog`, `#catalog/olympiad` |
| Four short experiments | `#start`, `#balance`, `#compression`, `#circlecore` |
| Research projects | `#research/home` |
| CircleCore project page | `#research/circlecore` |
| Three-Cut Problem | `#frontier` |
| Contribution choices | `#participate` |
| Lesson editor | `#contribute` |
| My Notebook | `#notebook` |
| Field guide and early experiments | `#guide`, `#archive` |

The new notebook reads the previous storage keys on the same site, device and browser profile. The two hosting domains and a downloaded file have separate local storage. Save copies of important notes before changing devices or opening a different offline file. Posts in the online review queue stay on the server.

## Adding another research project

The directory uses the `projects` list in `site/atlas.js`. Add a project entry with its route, title, label, introduction, illustration, color and action. Register its view or link to an existing investigation. Mirror the changes in `workshop/public/` and rebuild the offline edition. The lesson editor accepts contributions for review. Listing a new project is a separate editorial decision.

## Open invitation

[Why exactly six?](https://mathforge-proof-lab.vercel.app/#research/challenge) starts with a 3 × 3 grid. Use the one-page invitation in the extracted source archive to open the collaborative edition, or print it and draw on the blank grids.

We fixed the second grid at the top-left square and set its weight to 2²². An AI-assisted search during development checked all 511 nonempty first grids. Six attained the minimum score of 6. The page shows three and carries over your collected boards. Find any remaining ones, explain why your rule works, or identify the first step you cannot justify. A proof for this small family would leave the general HighOverlapCore problem unresolved in this project.

The lab lets you replay a board, inspect both matrices, compare ranks, record a trial and export a note. The distribution and its code are reproducible. The journal stays in the browser. Only the hosted workshop accepts submissions. Use the invitation to reach it, then import a JSON note if you started in the static edition.

- **#research/challenge** opens the puzzle.
- **#research** has four stages from counting to an attempt at generalization.
- **#research/background** separates earlier proof work from the experiment, states the exact assumptions and links to the Lean record.
- **#research/write** is the research editor. **#research/notes** in the live workshop lists public notes.

## A three-minute investigation

1. **Foundations**. Change one edge, then switch teams. With two choices per edge the number of possible shared strings changes from 4 to 16. Explain why internal labels disappear from the count.
2. **Olympiad training**. Look for the minimum of 32/k + 2k. Subtract 16 and look for a square. The catalogue also has three full IMO investigations.
3. **Undergraduate**. Keep d = 8, r = 2 and m = 32. Set k = 4 and derive the cosine bound 1/2. Change m. Does the same k still give the best bound?
4. **Research**. Compare Test point, Ruled out and Outside. The default squared distance is 3.825. The disk has squared radius 4. Why does this fail to produce a counterexample? Save one trial with a proposed extra condition.

The tour teaches parts of the argument. The full labs support guided and independent work, saved evidence and proof writing.

## Run

Open `site/index.html` directly, or run `python3 -m http.server 8000 --directory site` and visit http://localhost:8000/. No dependencies are needed for the public site. Regenerate a portable single-file edition with `python3 offline.py`. The Vercel configuration publishes only site/. The archive of earlier work is separate.

- `site/` includes the English research note, Lean source, verification transcript, project download and local contribution editor. The shared navigation and discovery map live in `atlas.js` and `atlas.css`. The four introductory experiments live in `journey.js`. The research experiment lives in `openlab.js`. Notes stay on this device. Export a copy before switching browsers.
- `research/` is the unpacked Lean project. Its README explains how to check the combined source and 14 extensions.
- `workshop/` contains the hosted edition's authoring interface, moderation handler, SQL migrations and tests. See its README for service requirements.
- `archive/` holds five historical experiments and four English guides for earlier versions.
- `python3 -B check.py` checks the downloads, example calculations, scripts and roles with Python 3 and Node 24.

## Research scope

The Lean development proves partial results and reduces the remaining case to HighOverlapCore. The full direct proof and the separate three-cut question are not solved here. The one-vertex compression method follows Zhu, Ren and Liu, [Sharp Two-Cut Trade-offs and Three-Cut Separations for Restricted Partition Rank](https://arxiv.org/pdf/2612.31998v1), Lemma 6.3. Corollary 7.2 and Section 8.4 concern distinct questions. See [the founder’s account of the collaboration](../CONTRIBUTIONS.md). No research priority is claimed.

## Build an investigation

Open #contribute. Begin with a question of your own. An existing draft stays in your browser. Use Start blank to replace it after exporting any work you want to keep. Inline math uses a small LaTeX subset inside dollar signs. Unsupported commands remain visible as source.

Under Experiment, choose a tool. Guided mode supplies editable starting values. Mathematical mode adds readouts and a move constraint. Research mode adds action buttons for numeric values and optional Lean text. Source is displayed for inspection only. Never include private files. Only a reviewed submission can appear in the public workshop.

### Two experiments to try

* Choose Graph. Start with 4: 1-2, 1-3, 1-4. Enter Degree sum = 2*E as a measurement. Remove the center and compare with removing a leaf. Use the capture button to start learners with a graph you drew. See #example/tree for an induction activity or import Tree.json through Examples & files.
* Choose Custom variables and formulas. In Research mode enter n 1 20 3 as the setup, Triangular = n*(n+1)/2 as a measurement and Grow: n = n+1 as an action. Try a second measurement Double = n*(n+1). Save two trials. Explain the relationship by drawing a rectangle.

A graph has up to 16 vertices. The plane supports 1–8 points. Matrices are 2 by 2. Sequences have up to 30 terms. Use up to six slider variables. Charts sample numerically. A measurement is evidence, not proof. For objects outside these tools, use Open notebook with your own materials. Scripts are never executed from lessons.

Run node tests/builder.mjs from workshop to check all six tools and the lesson file round trip in both editions. The static editor is embedded in site/index.html. The collaborative editor uses workshop/lab/studio.js and workshop/lab/fields.json.

## Local tools

Open **Tools** from the top bar. **Algebra** uses the bundled Nerdamer 2.1.0 distribution in a short-lived worker. Select Expand, Factor, Simplify, Differentiate, Integrate or Solve. Check all restrictions and roots separately. **Matrices** computes exact rank, determinant, transpose and products on integer matrices up to 8 × 8. The smaller editable 2 × 2 matrix in the lesson builder remains available.

**Proof tree** stores up to 150 steps privately on this device. Select any saved step to branch from it. Use Export tree to share a JSON file. Import appends an independent copy. Sharing this file also shares all ideas in it. Lesson previews can copy a trial or a proposed argument into a step. Nothing is submitted automatically.

Under **Contribute → Experiment**, choose the plane. Move the orange points, choose Medians and keep the preview values. Drag another vertex to see the common point move. The circle and median constructions use the first three points. Under Custom variables or Function, use Add a slider to create one visually.

### Optional local verification

Use only trusted Lean code. With Lean installed on your path, run node check-lean.mjs /absolute/path/to/lesson.json or pass a .lean file. For a self-contained Lean runtime, use the separate MathForge-Lean.zip instead and follow its instructions. The web page never runs Lean source. Neither option certifies that a formalization states the intended problem. For CircleCore, see research/README.md.

## Contribute video

Open Contribute and choose Watch Contribute guide for a 77-second narrated tree lesson. The player includes English captions, an expandable transcript and the earlier square example. Both videos are embedded in the standalone HTML.
