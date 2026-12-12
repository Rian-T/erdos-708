# Credits and related work

## How this project came together

I chose the problem, shared leads and directed the work. The mathematical argument, Lean development, manuscript and local checks were produced by AI. I have not personally verified the mathematics.

* Earlier exploration involved Claude, Gemini and OpenAI Codex with GPT Astra 6.2. Claude and Gemini explored matching and covering formulations. Claude also reviewed intermediate arguments. The Astra 6.2 work included the parity correction for distinct prime divisors.
* GPT Astra 6.3 in Codex brought the matching argument, the price-dependent rounding estimate and the prime-power construction together in a complete draft. The draft used random permutation cycles and included some Lean lemmas.
* The subsequent OpenAI Codex (GPT-6) work recast the cycle calculation as a recursive multiset identity, completed the Lean formalization, wrote the English text and ran the checks. The model names here describe the local work only.

## Mathematical sources

* Pál Erdős and János Surányi, [Megjegyzések egy versenyfeladathoz](https://www.renyi.hu/~p_erdos/1959-07.pdf) (1959), introduced the problem and gave the classical lower bound. Paul Erdős discusses the two upper bounds in [Some of my forgotten problems in number theory](https://doi.org/10.46298/hrj.1992.125) (1992), pp. 34–35.
* [Haoyu Chen](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) developed explicit bounds, including the long-interval case, and the weighted hinge formulation in Conjecture 7.1. The present comparison retains two extra terms for forced sites and rounding.
* [C. Bergström](https://doi.org/10.5281/zenodo.24342717) studied cofactor removal, rank rounding and shifted-interval duality. See the [companion repository](https://github.com/pathscale/erdos-708-asymptotic) and [finite certificates](https://github.com/pathscale/erdos-708-certificate).
* [begcdn](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f) gave the asymptotic upper bound in Lean. The half-sample divisor sieve and parts of the duality argument here draw directly on that work. The matching step uses Philip Hall’s marriage theorem.

## Upstream Lean code

The proof builds on [begcdn, An asymptotic upper bound for the Erdős–Surányi function](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f), commit bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f, originally using Lean 4.33.1. That project credits OpenAI Codex and treats the asymptotic bound. Its final theorem is never imported or assumed here.

* HalfDivisorSieve, HalfSieveCoefficients, HalfSampleHinge, HalfSampleRows, HalfSampleCertificate, HalfRowCoefficients, HalfCertificateCoefficients and DivisorIntervalTransfer are adaptations of the like-named modules. We ported the needed portions to the newer module system, trimmed unused material and updated proofs for the pinned Mathlib.
* Dual uses parts of CoverDuality and FractionalRounding. It exposes the non-full-site condition and the perturbation lemmas. Rounding proves the stronger price-dependent bound.
* Paid develops a previous local argument on distinct prime divisors, retaining the parity correction for the more general multiset setting. Closing and HalfSample also incorporate earlier local proof work.
* The remaining modules implement the multiset law and divisor identity, guards, exact transfer with two margins, matching and reservation, integral rounding, forced cover, repairs and assembly.

Upstream ownership is unchanged. No project-wide license is asserted for third-party material. This repository uses [restore.py](restore.py) to fetch the pinned files and reproduce the nine adapted modules locally. With a checkout available, pass its path via the `--source` option. The line ranges and hashes in [upstream.json](upstream.json) fix both inputs and results.

## Other work on the same bound

These links record work available when this repository was prepared. I make no priority claim. The descriptions below follow the linked authors’ accounts. The checks in this repository cover only the proof here.

* [John Tripodo](https://github.com/jjtripodo-lgtm/erdos-708-unrestricted/tree/4d3cbb35f8f42a0c0bc2720d5f7fafd251a838aa) posted a manuscript and Lean proof of the same uniform $2n$ bound on 12 December 2026, before this repository went public. His project uses a finite arithmetic certificate followed by induction. See also his [coefficient-six bound](https://github.com/jjtripodo-lgtm/erdos-708-h6), [coprime blocks](https://github.com/jjtripodo-lgtm/erdos-708-sharp-blocks) and [small cases](https://github.com/jjtripodo-lgtm/erdos-708-g4-g5).
* [DenisUkranian](https://github.com/DenisUkranian/erdos-708-research/tree/312cc19f871f36a9d379fa8df360a399ad61457c) reports earlier finite and density results and a draft of the stronger $2n-1$ bound for positive $n$. The linked revision describes which parts have been formalized and which remain conditional.
* [Manuel Tröger](https://github.com/wtfmanu/erdos-708-asymptotic-solution) gives a two-slot argument for sufficiently large widths. [zsc907](https://github.com/zsc907/Erdos_708_solution) discusses an asymptotic approach and [further reductions](https://github.com/zsc907/Erdos_708_strong_conjecture).

## Further references

* Related covering and matching approaches include [VividhDesign’s Hall search](https://github.com/VividhDesign/erdos-708-hall-search), [redlydi’s prime-power covers](https://github.com/redlydi/Erdos708-Research), [AlphaChad5000’s binary hinge and matching examples](https://github.com/AlphaChad5000/erdos-708) and [Ziming Wang’s interval divisor covers](https://github.com/science-prince/erdos-708-interval-divisor-covers).
* For other upper bounds see [Hanul Lee](https://aixiv.online/pdf/2612.02211), [Charles Backman](https://github.com/Fink692/erdos-708-4425), [nil-commits](https://github.com/nil-commits/erdos708-9n-upper-bound) and [huqingzhen8-lgtm](https://github.com/huqingzhen8-lgtm/erdos-708-asymptotic-bounds). Further small-case formalizations include [IronCodeTrade](https://github.com/IronCodeTrade/erdos-708-g4-g5-lean), [nil-commits](https://github.com/nil-commits/erdos708-g6-lean4) and [huqingzhen8-lgtm](https://github.com/huqingzhen8-lgtm/erdos-708-g7).

## Statement and verification

Thomas Bloom’s [Erdős Problems](https://www.erdosproblems.com/708) and its [discussion](https://www.erdosproblems.com/forum/thread/708) give the context for the size convention. See also [Erdős Problem a Day](https://erdosproblemaday.com/problem/708) and the [community catalogue](https://github.com/teorth/erdosproblems).

The definitions in [Erdos708.lean](Erdos708.lean) follow the at-most convention in [pathscale’s Formal Conjectures proposal 8104](https://github.com/google-deepmind/formal-conjectures/pull/8104). The comparison script reads the [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/6933d7724cac36e49cf9d49e8863f6652ed52c00/FormalConjectures/ErdosProblems/708.lean#L224), copyright 2026 The Formal Conjectures Authors, [Apache 2.0](https://github.com/google-deepmind/formal-conjectures/blob/main/LICENSE). The project proves that the minimum is attained and that $2n$ suffices directly. The classical lower bound is outside the formalization.

Thanks to the [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) communities and to the authors of the proof checkers listed in the [verification record](VERIFICATION.txt). Please open an issue for a missing reference or an attribution correction.
