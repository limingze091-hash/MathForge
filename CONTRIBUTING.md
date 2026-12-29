# Contributing to MathForge

For **Voting** or **Chalk and sound**, use [these invitations](docs/invitations.md). Choose **Copy reproducible result** and paste your record into the GitHub observation form. These records are separate from the workshop JSON files.

Start with one board, one claim or one confusing step. You can contribute without solving the full problem.

## Choose where your work goes

| Goal | Route | Who can see it? |
| --- | --- | --- |
| Experiment privately | [Public lab](https://mathforge-proof-lab.vercel.app/#research/challenge) → Write an explanation → Export JSON | Your browser and anyone you give the file to |
| Submit a research note | [Workshop](https://mathforge-proof-studio.halvedbramble512.chatgpt.site/#research/write) → Draft options → Import JSON | You and the editor until approval, then public |
| Discuss a result | [New mathematical observation](https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml) | Public immediately |
| Report a bug or suggest a correction | [New issue](https://github.com/limingze091-hash/MathForge/issues/new) | Public immediately |

Use a pen name or leave the workshop byline blank. GitHub displays your account name. Keep names of classmates, school details, contact information and private drafts out of public submissions.

## From an experiment to a note

After a search in **Investigate the pattern**, write what you noticed and select **Save observation**. The result stays attached when you inspect either board. Changing the board manually starts a different trial. For the two-board example, the workshop attaches the first board and records both board IDs, scores and settings in the reasoning field.

- **Journal entry** adds this evidence to a private seven-question draft. Choose **Save entry** to keep a snapshot or **Export draft as Markdown** for your own copy.
- **Use in research note** opens a separate draft for a nonempty 3 × 3 board. Finish the reasoning, open question and credit fields. Then follow the steps below. A personal journal export and a pattern archive have different formats from the workshop note.

## A worked note

**Type** · Counterexample to a local claim

**What did you notice or try?** I tested the claim that any two masks with the same number of filled squares have the same score.

**How can someone check it?** Open [84](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.84.1.4194304) and [81](https://mathforge-proof-lab.vercel.app/#research/lab/2.3.81.1.4194304). Keep the second mask fixed at the top-left cell with weight 2²². Each first mask has three cells. The ranks change from (2, 4) to (2, 8), giving scores 6 and 10. This pair disproves the claim.

**What remains?** Both boards still have one filled cell in each row. What happens if we also require one in each column?

**Contribution and assistance** · This documentation example was generated with AI and checked against the lab's exact rank calculation. For your submission, explain what you did and credit collaborators, sources and AI assistance.

## Send a note for review

1. On the challenge page choose **Write an explanation**. From an individual experiment use **Start a note**. Check that the board matches your claim.
2. Complete the four fields above. Preview the note and export the JSON. Keep a local copy.
3. In the workshop import it through **Draft options → Import JSON**. If you wrote the note in the workshop, skip the transfer.
4. Sign in, check **Preview note**, confirm publication permission if appropriate and select **Send for review**. Check **My Notebook → My research submissions** for status. Editorial review does not certify a proof.
5. To extend a published observation, cite its link, state what you kept fixed and describe one change. A failed attempt is useful if you identify the first unsupported step.

## Contribute a lesson or correction

For a lesson, use [the lesson editor](https://mathforge-proof-lab.vercel.app/#contribute). Include a question, a changeable object, a measurement and a hint. Export the lesson and use **Contribute → Open lesson editor → Examples & files** in the workshop to import it. Lesson files and research notes use different formats.

For a correction, include the page link, the exact statement or action, the expected result and what you observed. A small reproducible example is especially helpful. The application source is distributed as an archive. For code changes, identify the file inside the archive and describe the proposed fix in an issue.
