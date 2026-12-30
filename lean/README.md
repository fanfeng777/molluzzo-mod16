# Balanced Steinhaus triangles modulo 16

This is the proof companion to the paper. The proofs use Lean 4.24.0 with Init and Std. The directory contains source files, reproducibility scripts and the verification record. It needs no Mathlib checkout, certificate generator, JavaScript engine or downloaded data.

## Reproduce

Enter the directory containing this file. Use the version pinned in `lean-toolchain`. With Lean on the path, run one of the following.

**PowerShell**

```powershell
.\check.ps1
```

With a portable Lean installation the command accepts an absolute executable path.

```powershell
.\check.ps1 -Lean 'E:\path\to\lean-4.24.0-windows\bin\lean.exe'
```

**POSIX shell**

```sh
sh check.sh
```

The default output directory is `.build`. To select a fresh location use the PowerShell argument `-BuildDir` or set `BUILD_DIR` in the shell. The supplied verification log was produced on Windows. The POSIX script uses the same module order and has not been run here.

The expected last line is `PASS`, preceded by `Kernel replay and dependency audit passed.` Check the Lean version and the audit messages. The reference log is [verification.log](verification.log). [SHA256SUMS](SHA256SUMS) records the 20 Lean sources, two scripts and the toolchain pin. It covers the inputs to the verification. For example, on a system with GNU coreutils run `sha256sum -c SHA256SUMS` before rebuilding.

## Statements to inspect

| Claim | Location |
| --- | --- |
| Finite triangular domain, local recurrence and equivalence to an actual word of type `Fin n → Fin 16` | [Definition.lean](Definition.lean), `balanced_iff_topRow` |
| Existence iff a positive side is 0 or 31 modulo 32 | [Molluzzo16.lean](Molluzzo16.lean), `molluzzo16_topRow` |
| Equivalent divisibility criterion, unique progression and exact counts for the prescribed finite word itself | [Conclusions.lean](Conclusions.lean), `molluzzo16_divisibility`, `Explicit16.unique_index`, `Explicit16.top`, `Explicit16.frequency` |
| Fixed ends, the three-coordinate formula and propagation of the finite period tests | [Ends.lean](Ends.lean), `Ends.H_triangle`, `Ends.H_center`, `Ends.test_vertical` |
| Representative partition, multiplicities, thresholds and the sum of the fibers in the paper | [Formula.lean](Formula.lean), [Summation.lean](Summation.lean), `Ends.count_by_representatives` |
| Second difference by a separate two-shift argument, quadratic formula and propagation | [Second.lean](Second.lean), [EndCount.lean](EndCount.lean), `Ends.count_second`, `Ends.formula`, `Ends.progression` |
| Reduction to the prefix case and the linear contribution from each suffix line | [PrefixRelation.lean](PrefixRelation.lean), `Ends.prefix_split`, `Ends.suffix_second`, `Ends.prefix_second` |
| Triangular sums and an additional third-difference identity | [Counting.lean](Counting.lean), `tri_third` |
| Packed arithmetic, cellwise correctness, square and triangle counts, soundness of the certificate test | [Packed.lean](Packed.lean), [Checks.lean](Checks.lean), [Criterion.lean](Criterion.lean) |
| Six explicit records and the auxiliary 192-letter record | [Records.lean](Records.lean), `Codes.cert31` through `Codes.cert192` |
| Exact table, 1,832 period comparisons for the six main records and further counts at steps 2 and 3 | [Audit.lean](Audit.lean), `Tables16.all_rows`, `Tables16.total_checks` |
| Minimum common period for one balanced progression | [PeriodLower.lean](PeriodLower.lean), [ShortDelay.lean](ShortDelay.lean), [Results.lean](Results.lean), `least_period16` |
| Reductions of the six families to explicit prior words for every progression index, the mod-8 truncation, and the 192-letter comparison | [Reductions.lean](Reductions.lean), [Results.lean](Results.lean), [Conclusions.lean](Conclusions.lean), namespace `Earlier` |

For every positive admissible side `n`, the chosen word has exactly `n*(n+1)/32` copies of each residue in its triangle. The equality is also stated with the denominator cleared. In the two-ended records for 63 and 64 the suffix moves as the length increases. The theorem does not assert that all these words are prefixes of a single infinite word.

For a fixed nonnegative delay bound `d`, `Common16 p d` quantifies over one infinite array and an arbitrary starting side `b ≥ 0`. It requires balanced triangles at every `b+p*t` and period `p>0` in each direction once its respective index is at least `d`. The minimum over these choices is 192 for `d ≤ 3` and 96 otherwise. Both bounds were proved inside this project. The word for the 192 upper bound is derived from Lin, Table S15 at parameter zero, and its entries and periodicity are checked directly.

## What the check establishes

The finite certificates use `decide +kernel`. The proof connects packed computations to the ordinary recursive cell counts, including the bounds that prevent carries and wraparound. No native decision procedure or assumption about a separately compiled search program occurs in the proof dependencies. The printed JavaScript provides another way of computing the finite tests.

The script first checks 19 proof modules with warnings treated as errors. The twentieth Lean file, [ReplayProject.lean](ReplayProject.lean), is a diagnostic program. It loads the project declarations and asks Lean to replay them into a separate environment based on Init and Std. It checks for unexpected imports, project axioms, missing named endpoints, missing theorem declarations and missing transitive dependencies. It computes the union of the axioms of all project theorems and rejects any outside `propext`, `Quot.sound` and `Classical.choice`.

The reference run replayed 1,115 safe declarations, including 908 theorem declarations. This number includes automatic lemmas. The 15 excluded declarations listed in the log are compiler-generated `_unsafe_rec` implementations. The proof-level recursive definitions and all project theorems were checked. Each of the seven finite certificate equalities uses only `propext`.

The replay uses the same Lean kernel as the initial check. The Lean implementation, its standard environment, and the machine running it are part of the trusted setup. This project does not verify Lean itself. The correspondence between the mathematical statements and the prose, the bibliographic attributions and any claim of historical priority require separate review. The comparisons in `Earlier` refer to the explicit sequences transcribed into Lean. No result assumes that the literature search was exhaustive.
