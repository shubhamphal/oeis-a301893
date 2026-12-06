# Saddle-Point Deficit and Unconditional Disproof of the Primorial Record Conjecture for OEIS A301893

Lean 4 formalization and companion AMS LaTeX paper unconditionally disproving Conjecture 2 of [OEIS A301893](https://oeis.org/A301893) (*Numbers m that set records for the ratio A010846(m)/A000005(m)*, authored by Michael De Vlieger on March 28, 2018) and establishing a self-contained analytic and arithmetic theory of regular-to-divisor ratio records, including the complete unconditional resolution of Conjecture 1 for `omega(m) <= 4` and arbitrary-`omega` nonsquarefree exclusion theorems.

## Main Results

Importing solely `Mathlib.NumberTheory.Bertrand` (without the Prime Number Theorem, complex analysis, or computational-reflection tactics), all 15 exported theorems live in `OeisA301893.lean` under the namespace `OeisA301893`:

- **Zero-PNT primorial saddle point, sharp `Theta(i / (log i)^2)` deficit, and disproof of Conjecture 2** (`chebyshev_theta_two_sided_sandwich`, `smoothCount_rankin_tilted_chebyshev_and_convexity`, `primorial_saddle_point_asymptotics`, `primorial_ratio_stretched_exponential_deficit`, `primorial_deficit_matching_upper_bound_and_finiteness`, `not_a301893_primorial_conjecture`): proves that the unique saddle point `beta_i > 0` solving `smoothMean (firstPrimes i) beta_i = log (primorial i)` obeys `2 + (11/10) / log p_i <= p_i ^ beta_i <= 2 + (5/2) / log p_i` for large `i`, constructs prime-truncated squarefree witnesses `m = primorial (i - k) * q < primorial i` beating `primorial i` by at least `exp(c * i / (log i)^2)`, matches this with a `C * i / (log i)^2` upper bound, and concludes that `{i : Nat | IsA301893 (primorial i)}` is finite and Conjecture 2 of OEIS A301893 is false.
- **Global `log 2` record envelope and OEIS A363061 asymptotics** (`global_record_envelope_and_primorial_regular_asymptotics`): proves `log (maxRegularDivisorRatio X) / (log X / log (log X)) -> log 2` with `O(1 / log (log X))` error, along with the corresponding asymptotic laws for `regularDivisorRatio (primorial i)` and `primorialRegularCount i` ([OEIS A363061](https://oeis.org/A363061)).
- **Support compression, simplex bounds, fixed-`omega` finiteness, and initial records** (`regularCount_support_recurrence_and_compression`, `smoothCount_simplex_bounds_and_fixed_omega_finiteness`, `a301893_initial_classification_and_small_primorials`): establishes prime-deletion and prime-compression monotonicity, two-sided weighted lattice-simplex bounds, finiteness of every fixed-`omega` stratum `{m | IsA301893 m /\ omega(m) = k}`, infinitude of A301893, the exact initial set on `[1, 210]` (15 terms), membership of `primorial i` for `i in {0, 2, 3, 4, 5, 6}` (with `primorial 1 = 2` excluded), and the exact values `A363061(0..6)`.
- **Unconditional `omega(m) <= 4` and arbitrary-`omega` nonsquarefree theorems toward Conjecture 1** (`a301893_nonsquarefree_omega_le_two`, `a301893_nonsquarefree_omega_three`, `a301893_nonsquarefree_omega_four_and_combined`, `a301893_nonsquarefree_large_prime_exclusion`, `a301893_nonsquarefree_primorial_multiples_and_high_multiplicity`): proves that `{18, 150}` are the only nonsquarefree terms of A301893 with `omega(m) <= 4`, and excludes large-prime extensions `B * p ^ a` (`a >= 2`) and `B * p` (`B` nonsquarefree), nonsquarefree primorial multiples `b * primorial i` with `log b <= c_0 * p_i / (log p_i)^2` (so only finitely many `p * primorial i` with `p | primorial i` lie in A301893), and all large `m` with `divisorCount m >= 2 ^ omega(m) * exp(C_0 * sqrt(log m / log (log m)))`.

## Repository Layout

- `OeisA301893.lean` -- complete self-contained Lean 4 formalization (15 public definitions, 15 exported theorems, zero `sorry`, zero custom axioms).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution separation and configuration for independent kernel and comparator verification across all 15 theorems (axioms restricted to `propext`, `Quot.sound`, and `Classical.choice`).
- `paper/oeis_a301893.tex`, `paper/oeis_a301893.pdf` -- companion 29-page AMS LaTeX paper.
- `formalization.yaml` -- structured metadata for the [Palomar formalization registry](https://submit.palomar-registry.org/).

## Verification

With Lean `v4.35.0-rc2` (see `lean-toolchain`) and `lake`:

```sh
lake exe cache get
lake build
./scripts/check-lean-sources.py Challenge.lean Solution.lean OeisA301893.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (see `LICENSE`).
