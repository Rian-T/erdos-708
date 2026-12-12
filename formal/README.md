# Erdős 708 in Lean

[Main file](Erdos708.lean) · [Statement checks](tests/Statement.lean) · [Provenance](SOURCES.md) · [Local verification](VERIFICATION.txt)

For any finite set A of n distinct positive integers at most X, any interval of X consecutive integers contains a subset of at most 2n elements whose product is a multiple of the product of A. The empty source, intervals crossing zero and negative intervals are included. The [credits](SOURCES.md) describe the AI contributions and the code adapted from earlier work.

## Reproduce

Use Git, Python 3.10+ and elan. Run these commands in this directory.

```sh
python3 restore.py
lake exe cache get
python3 verify.py --replay
```

The first command verifies the nine adapted files if present. On a fresh clone it reconstructs them from a pinned Git checkout. The Mathlib cache command is for initial setup. With the sources and dependencies present, a normal strict build is simply `lake --wfail build`. The basic check `python3 verify.py` also elaborates the six explicit type tests and compares all six axiom reports.

The replay option requires the complete pinned toolchain with the bundled checker binaries. It exports the dependency closure of the six results, verifies that the named theorems are present and that the only axioms are propext, Classical.choice and Quot.sound, then invokes all six checkers. It creates a temporary export of about 110 MB. Review the script before running it on a third-party copy. These are local command-line checks, with no Linux sandbox or remote attestation.

## Claims

| Lean declaration | Meaning |
| --- | --- |
| erdos708 | Positive interval starting at m, length max A, bound 2n |
| erdos708_int | Integer interval of any length X bounding the source |
| erdos708_eps | Strict bound for each positive n and each positive epsilon |
| Erdos708.attained | The infimum defining g is attained |
| Erdos708.erdos_708.variants.two_n | For every n, g(n) ≤ 2n |
| Erdos708.erdos_708 | The eventual epsilon inequality |

## Reading order

1. Cycles and Convolution prove the recursion for every choice of prime and the submultiset divisor identity. Growth proves the two one-prime inequalities.
2. Paid supplies the parity correction to the upstream sieve. HalfSample bounds the fair average by a two-price compression argument. Guard proves that omitting positions preserves the guarded top coefficient. Compare adds the singleton excess. Interval proves the comparison over actual integers.
3. Matching and Sites build disjoint assignments by Hall's theorem. Dual gives a compact minimax argument. Rounding preserves positive integer residuals while removing sites. Cover combines the dual and the two margins via Closing.
4. Repair proves divisibility by the full interval and the one-unit shortfall bound. Erdos708 constructs the final sets and proves the claims above.

The Python code is a build and verification driver. The proof itself is in Lean. No numerical experiment is a premise.

## Additional checks

From this directory, after a successful build, run

```sh
python3 tests/compare_fc.py
python3 tests/small_cases.py
```

The first script downloads the [pinned proposal](https://github.com/google-deepmind/formal-conjectures/blob/6933d7724cac36e49cf9d49e8863f6652ed52c00/FormalConjectures/ErdosProblems/708.lean#L224) and checks its Git blob identifier before extracting four definitions and two target types. You can pass a local copy of that file as its only argument. Lean elaborates the definitions and targets with Mathlib alone, then checks the proofs against them in a separate module. The test also checks the direct bound and attainment of the minimum. As a negative control, changing the target to $g(n) \le n$ must produce a type mismatch.

The second script compares exhaustive search with a gcd-based dynamic program on 26,598 inputs. It checks all subsets of $\{1,\ldots,X\}$ for $0\le X\le9$ and interval starts from $-10$ to $15$. It checks the cardinality, distinctness, membership and divisibility of both witnesses.
