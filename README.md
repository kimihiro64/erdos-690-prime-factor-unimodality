# Erdos problem 690

For a positive integer n, list its distinct prime divisors in increasing
order. Fix a positive index k and a prime p. The set of integers with p in
position k has a natural density. As p increases through the primes, this
density first weakly increases and then weakly decreases exactly when
k is 1, 2 or 3.

## Statements under comparison

[Challenge.lean](Challenge.lean) defines density by taking the limit of the
proportion below a moving upper endpoint. It counts positive integers divisible
by p with exactly k - 1 smaller distinct prime divisors. The mode must itself
be prime. The main theorem `classification` allows any real-valued function
with the prescribed densities at primes. Values away from primes are irrelevant.

The five statements from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/70ff9daba9339d32f1b828ba453acad1ed4defbb/FormalConjectures/ErdosProblems/690.lean)
are in the namespace `PrimeFactorUnimodality.FormalConjectures`.

* `erdos_690` answers the original yes-or-no question negatively using k = 4.
* `erdos_690.variants.hasDensity` gives existence at every prime.
* `erdos_690.variants.cambie_unimodal` gives unimodality for k = 1, 2, 3.
* `erdos_690.variants.cambie_not_unimodal` gives its failure for 4 through 20.
* `erdos_690.variants.large_k` excludes every k at least 21. The proof supplies
  an actual function of densities before applying the classification.

[Solution.lean](Solution.lean) imports the [proofs of these statements](PrimeFactorUnimodality/FormalConjectures.lean).
Periodic counting identifies an exact finite recurrence with natural density.
Uniqueness of limits fixes all values at primes. Increasing enumeration
transports the mode and the two monotonicity conditions in both directions.

## Proof and provenance

Jonas Whidden adapted [Wang and Crapis](https://arxiv.org/abs/2605.08542v1)
with OpenAI Codex. [Cambie](https://arxiv.org/abs/2501.10333) had settled
the indices through 20. The proof exhibits a descent followed by an ascent
for every k at least 4. It uses explicit witnesses through 48, finite
certificates with elementary estimates through 38,000, and a primorial
construction with an average-gap argument above that. Elementary Chebyshev
and Mertens bounds replace the sharp prime-counting input.

This branch contains the complete proof dependency closure ported to the
Lean 4.35.0 module system. The [original 4.34.0 development](https://github.com/kimihiro64/erdos-690-prime-factor-unimodality/tree/e4d234d4fe2e75fe1de504e9cd47709f75dcc11d)
includes the paper and the MathDB submission. The latter contributes the
count and mode transports. Patrick White and Claude at Erdos Problem a Day
provided [the verification bridge](https://github.com/pw/erdosproblemaday-verification/blob/cc23c03465899ef6e784fc1b5316805ba9fb913b/690/whidden-classification-lean-rebuilt/Bridge690.lean)
for reuse. Their [review](https://erdosproblemaday.com/submission/pt3gyd)
covers the earlier development and their bridge. This version uses local
names, ASCII notation and explicit binders for the problem statements and
[the density definitions](https://github.com/google-deepmind/formal-conjectures/blob/70ff9daba9339d32f1b828ba453acad1ed4defbb/FormalConjecturesForMathlib/Data/Set/Density.lean)
from the Formal Conjectures Authors. Vendored PrimeNumberTheoremAnd modules
retain their provenance. The source licence is [Apache-2.0](LICENSE).

Run `lake build Challenge Solution` with the committed manifest.
The Palomar preflight uses [comparator.json](comparator.json) with fixed
definitions, six theorem names and only the three standard Lean axioms.
