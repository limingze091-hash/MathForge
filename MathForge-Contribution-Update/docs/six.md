# Reproduce the six-pattern experiment

Run `node experiments/six.mjs` from the repository root with Node.js 24. No packages are required. [Inspect the script](../experiments/six.mjs).

Number the cells from 0 to 8 in row order, starting at the upper left. A selected cell contributes 2 raised to its cell number to the mask ID. For example, board 84 selects cells 2, 4 and 6.

The script varies the first mask from 1 to 511. The second mask is 1 and its weight is 4,194,304. It uses the lab's integer elimination routine to compute two ranks and adds them. This reproduces the calculation with the same algorithm, so a separate implementation would be a useful cross-check.

<details>
<summary>Expected output and follow-up question</summary>

The minimum is 6 at masks 84, 98, 140, 161, 266 and 273. Each has exactly one selected cell in every row and column. There are exactly 3! such arrangements, so this describes the full set for the tested inputs.

Can you explain the ranks for these arrangements without enumerating the other masks? That would explain their score. Excluding every competing arrangement is a separate step.

</details>

[Contribute a check or an argument](../CONTRIBUTING.md)
