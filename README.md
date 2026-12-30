# Balanced Steinhaus triangles modulo 16

**Han Yifan and ChatGPT (AI system)**

[Read the paper (PDF)](Molluzzo16.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/) · [Certificates](certificates.json) · [Verification log](lean/verification.log)

## Result

Starting with a word of length $n$, add adjacent entries modulo 16 to make each successive row. The triangle is balanced when all 16 residues occur equally often.

For every positive integer $n$, such a word exists exactly when $n$ is congruent to 0 or 31 modulo 32. Each residue then occurs $n(n+1)/32$ times. The paper gives six explicit families and proves that the finite checks cover every admissible length.

For one infinite array with a balanced progression of initial triangles, the minimum common period is 192 when the bound on both delays is at most 3, and 96 when it is at least 4. The paper attributes the first range to prior work. The Lean development checks both ranges from the definitions.

## Construct a top row

For an admissible $n$, choose the record with $r = 1 + ((n-1) \bmod 96)$ in [certificates.json](certificates.json). Read each hexadecimal character as one residue and retain all leading zeros. Concatenate the head, enough characters from the repeated block to fill the middle, and the tail. For example, at length 159 choose the record for 63, take its 28-character head and 127 characters from the repeated block, then append `0d2a`.

## Reproduce the checks

Run the standalone verifier with Node.js. It uses adjacent sums and a separate binomial expansion, compares their answers and prints `PASS`.

```sh
node verify.js
```

For a formal check, use Lean 4.24.0. Enter [lean](lean/) and run `.\check.ps1` on Windows or `sh check.sh` on a POSIX system. See the [proof guide](lean/README.md) for the statements, scripts and verification assumptions. The two primary theorems are [molluzzo16_topRow](lean/Molluzzo16.lean) and [least_period16](lean/Results.lean). The explicit finite output is verified by [Explicit16.frequency](lean/Conclusions.lean).

## Contributions

Han Yifan selected the problem and directed the investigation. ChatGPT (OpenAI Codex) carried out the certificate search, developed the proofs, drafted the text and produced the Lean formalization. Separate AI sessions checked the arguments and recomputed the data.

## License

Copyright © 2026 Han Yifan. The paper, formalization, verifier and data are distributed under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE) to the extent of the author's rights. Section 2 defines the exclusion for Anthropic and related parties and the provisions for independent users. This is a source-available license. The text is based on the [fixed MITNC-1.0 release](https://github.com/the-shop/mitnc/blob/5230ebdd3ca877695d18482a0c079fd1074df595/LICENSE).

SPDX-License-Identifier: LicenseRef-MITNC-1.0
