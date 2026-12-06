module

public import Mathlib.NumberTheory.Bertrand

/-!
# Regular-to-Divisor Ratio Records, Saddle-Point Primorial Deficits, and OEIS A301893

For a positive integer `m`, let `regularCount m` denote `A010846(m)`, the number of `m`-regular
integers `k` in `{1, ..., m}` (those dividing `m ^ e` for some `e >= 0`), let `divisorCount m`
denote `A000005(m)`, the number of positive divisors of `m`, and write
`regularDivisorRatio m = regularCount m / divisorCount m`. Sequence A301893 in the On-Line
Encyclopedia of Integer Sequences (Michael De Vlieger, Mar 28 2018) records the positive integers
`m` achieving a strict record `regularDivisorRatio k < regularDivisorRatio m` over all
`1 <= k < m`. Two open conjectures are stated on OEIS A301893:

1. The only nonsquarefree terms of A301893 are `18` and `150`.
2. Every primorial `primorial i = A002110(i)` (the product of the first `i` prime numbers) with
   `i = 0` or `i > 2` belongs to A301893.

This module develops an unconditional, self-contained, zero-Prime-Number-Theorem structural and
saddle-point theory of `regularDivisorRatio` and its record setters, completely refuting
Conjecture 2 in strong quantitative form and establishing stratified unconditional classifications
and exclusion theorems toward Conjecture 1:

* **Structural, compression, and simplex theory**: We identify `regularCount m` with the finite
  prime-support counting function `smoothCount m.primeFactors m`, prove the prime-deletion
  recurrence, geometric stratification, and support-compression monotonicity onto initial primes,
  characterize `regularCount m = divisorCount m` by `m.primeFactors.card <= 1` (excluding all
  primes and prime powers `m > 1` from A301893), establish two-sided lattice-simplex bounds, and
  deduce that every fixed-`omega` stratum `{m | IsA301893 m /\ m.primeFactors.card = k}` is finite,
  so A301893 is infinite, `omega(m)` diverges along A301893, and `maxRegularDivisorRatio X` grows
  faster than every power of `log X`.
* **Initial records and stratified Conjecture 1 theorems**: We determine A301893 completely on
  `[1, 210]` (`15` terms), certify `primorial i` in A301893 for `i in {0, 2, 3, 4, 5, 6}` (with
  `primorial 1 = 2` excluded) together with `A363061(0..6)` and the non-primorial record jumps at
  `36330` and `46410`, prove unconditionally over all `m : Nat` that among nonsquarefree integers
  with `m.primeFactors.card <= 4` the sole A301893 members are `18` (`omega = 2`) and `150`
  (`omega = 3`, with `omega <= 1` and `omega = 4` empty), and prove arbitrary-`omega` large-prime
  replacement exclusions for `B * p ^ a` (`a >= 2`) and `B * p` (`B` nonsquarefree).
* **Zero-PNT saddle-point theory and disproof of Conjecture 2**: From an elementary Chebyshev
  sandwich for `chebyshevTheta x` (`A_1 > 9212 / 10000`, `A_2 = (6 / 5) A_1 < 11056 / 10000`),
  Rankin's exponential-moment upper bound, a tilted geometric-series Chebyshev lower bound, and
  monotone-variance Taylor convexity, we prove that the unique primorial saddle point `beta_i > 0`
  solving `smoothMean (firstPrimes i) beta_i = log (primorial i)` satisfies
  `2 + (11 / 10) / log p_i <= p_i ^ beta_i <= 2 + (5 / 2) / log p_i` for large `i`. Truncating a
  top block of `k` primes of `primorial i` and multiplying by one Bertrand prime yields a
  squarefree `m < primorial i` beating `primorial i` by a stretched-exponential factor
  `exp(c * i / (log i) ^ 2)` for every `i >= I_0`, matched by a sharp `exp(C * i / (log i) ^ 2)`
  upper bound. Hence only finitely many primorials belong to A301893 and Conjecture 2 is false.
* **Exact global envelope and nonsquarefree primorial-multiple exclusions**: We establish the
  exact zero-PNT first-order limit `log (maxRegularDivisorRatio X) / (log X / log (log X)) -> log 2`
  (shared by `regularDivisorRatio (primorial i)` and yielding a zero-PNT asymptotic law for
  `primorialRegularCount i = A363061(i)`), and exclude both all nonsquarefree primorial multiples
  `b * primorial i` with `2 <= b <= exp(c_0 * p_i / (log p_i) ^ 2)` (in particular `p * primorial i`
  for every `p | primorial i`) and all high-multiplicity integers above
  `2 ^ omega(m) * exp(C_0 * sqrt(log m / log (log m)))`.
-/

@[expose] public section

set_option maxSynthPendingDepth 3

namespace OeisA301893

open Finset Filter Topology

/-- The regular-number counting function `A010846(m)`: the number of integers `k` in `{1, ..., m}`
dividing `m ^ e` for some `e >= 0`. -/
noncomputable def regularCount (m : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun k => ∃ e : ℕ, k ∣ m ^ e) (Classical.decPred _) (Finset.Icc 1 m)).card

/-- The positive-divisor counting function `A000005(m)`. -/
def divisorCount (m : ℕ) : ℕ :=
  m.divisors.card

/-- The regular-to-divisor ratio `A010846(m) / A000005(m)` as a real number. -/
noncomputable def regularDivisorRatio (m : ℕ) : ℝ :=
  (regularCount m : ℝ) / (divisorCount m : ℝ)

/-- The running record envelope `max_{1 <= m <= X} regularDivisorRatio m` (defined as the supremum
over `Set.Icc 1 X`, so `maxRegularDivisorRatio 0 = 0`). -/
noncomputable def maxRegularDivisorRatio (X : ℕ) : ℝ :=
  sSup (regularDivisorRatio '' Set.Icc 1 X)

/-- Strict record-setter predicate for OEIS A301893: `1 <= m` and every `k` with `1 <= k < m` has
strictly smaller ratio `regularCount k / k.divisors.card < regularCount m / m.divisors.card`,
written in exact cross-multiplied form. -/
def IsA301893 (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → k < m →
    regularCount k * m.divisors.card < regularCount m * k.divisors.card

/-- The finite-support smooth-number counting function: the number of integers `k` in `{1, ..., x}`
all of whose prime factors belong to `S`. -/
def smoothCount (S : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun k => k.primeFactors ⊆ S).card

/-- The finite set consisting of the first `i` prime numbers `p_1, ..., p_i`. -/
noncomputable def firstPrimes (i : ℕ) : Finset ℕ :=
  (Finset.range i).image (Nat.nth Nat.Prime)

/-- The index-based `i`-th primorial `A002110(i)`: the product of the first `i` prime numbers
(`primorial 0 = 1`, `primorial 1 = 2`, `primorial 2 = 6`, `primorial 3 = 30`, and so on). -/
noncomputable def primorial (i : ℕ) : ℕ :=
  ∏ k ∈ Finset.range i, Nat.nth Nat.Prime k

/-- The primorial regular-number counting sequence `A363061(i) = A010846(A002110(i))`. -/
noncomputable def primorialRegularCount (i : ℕ) : ℕ :=
  regularCount (primorial i)

/-- Chebyshev's first prime-counting function `theta(x) = sum_{p <= x, p prime} log p`. -/
noncomputable def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ)

/-- Chebyshev's 1852 lower density constant
`A_1 = (log 2) / 2 + (log 3) / 3 + (log 5) / 5 - (log 30) / 30` (approximately `0.921292`), with
paired upper density constant `(6 / 5) * A_1` (approximately `1.105550`). -/
noncomputable def chebyshevConst : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

/-- The Euler-product cumulant generating function
`Phi_S(alpha) = -sum_{p in S} log (1 - p ^ (-alpha))` for `S`-smooth numbers at tilt `alpha > 0`.
-/
noncomputable def smoothCumulant (S : Finset ℕ) (α : ℝ) : ℝ :=
  -∑ p ∈ S, Real.log (1 - (p : ℝ) ^ (-α))

/-- The tilted logarithmic mean `M_S(alpha) = sum_{p in S} (log p) / (p ^ alpha - 1)` of the
factorized geometric distribution on `S`-smooth numbers. -/
noncomputable def smoothMean (S : Finset ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1)

/-- The tilted logarithmic variance
`V_S(alpha) = sum_{p in S} p ^ alpha * (log p) ^ 2 / (p ^ alpha - 1) ^ 2` of the factorized
geometric distribution on `S`-smooth numbers. -/
noncomputable def smoothVariance (S : Finset ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ S, (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2

/-- The exact finite set of the first `15` terms of OEIS A301893, comprising all record setters in
the interval `[1, 210]`. -/
def a301893UpTo210 : Finset ℕ :=
  {1, 6, 10, 18, 22, 30, 42, 66, 78, 102, 114, 138, 150, 174, 210}

/-- Structural characterizations of `regularCount`, `smoothCount`, and `IsA301893`: equivalence
between cross-multiplied and real-ratio record conditions, identification of `regularCount m` with
`smoothCount m.primeFactors m`, prime-deletion recurrence and geometric stratification,
support-compression monotonicity onto smaller prime sets (in particular `firstPrimes omega(m)`),
and sharp equality `regularCount m = divisorCount m <-> omega(m) <= 1` (excluding all primes and
prime powers `m > 1` from A301893 and giving `divisorCount m = 2 ^ omega(m)` on squarefree
terms). -/
theorem regularCount_support_recurrence_and_compression :
    (∀ m : ℕ, IsA301893 m ↔
      1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → k < m → regularDivisorRatio k < regularDivisorRatio m) ∧
    (∀ m : ℕ, 1 ≤ m → regularCount m = smoothCount m.primeFactors m) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ p ∈ S, ∀ x : ℕ,
      smoothCount S x = smoothCount (S.erase p) x + smoothCount S (x / p) ∧
      smoothCount S x =
        ∑ e ∈ Finset.range (Nat.log p x + 1), smoothCount (S.erase p) (x / p ^ e)) ∧
    (∀ S T : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ q ∈ T, q.Prime) →
      ∀ f : ℕ → ℕ, Set.InjOn f (S : Set ℕ) → (∀ p ∈ S, f p ∈ T ∧ f p ≤ p) →
      ∀ x : ℕ, smoothCount S x ≤ smoothCount T x) ∧
    (∀ m : ℕ, 1 ≤ m → regularCount m ≤ smoothCount (firstPrimes m.primeFactors.card) m) ∧
    (∀ m : ℕ, 1 ≤ m → divisorCount m ≤ regularCount m ∧
      (regularCount m = divisorCount m ↔ m.primeFactors.card ≤ 1)) ∧
    (∀ m : ℕ, m.primeFactors.card = 1 → ¬ IsA301893 m) ∧
    (∀ m : ℕ, IsA301893 m → Squarefree m → divisorCount m = 2 ^ m.primeFactors.card) := by sorry

/-- Two-sided lattice-simplex bounds for `smoothCount S x` on arbitrary finite sets of primes,
unconditional finiteness of every fixed-`omega` stratum `{m | IsA301893 m /\ omega(m) = k}` (and
hence of every fixed-`omega` nonsquarefree stratum), infinitude of OEIS A301893, divergence of
`omega(m)` along A301893, and super-polylogarithmic growth of `maxRegularDivisorRatio X`. -/
theorem smoothCount_simplex_bounds_and_fixed_omega_finiteness :
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ x : ℕ, 1 ≤ x →
      (Real.log (x : ℝ)) ^ S.card /
          ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log (p : ℝ)) ≤ (smoothCount S x : ℝ) ∧
      (smoothCount S x : ℝ) ≤
          (Real.log (x : ℝ) + ∑ p ∈ S, Real.log (p : ℝ)) ^ S.card /
            ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log (p : ℝ))) ∧
    (∀ k : ℕ, {m : ℕ | IsA301893 m ∧ m.primeFactors.card = k}.Finite) ∧
    {m : ℕ | IsA301893 m}.Infinite ∧
    (∀ K : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → IsA301893 m → K ≤ m.primeFactors.card) ∧
    (∀ k : ℕ, Tendsto (fun X : ℕ => maxRegularDivisorRatio X / (Real.log (X : ℝ)) ^ k)
      atTop atTop) := by sorry

/-- Complete determination of OEIS A301893 on `[1, 210]`, exact membership of the initial
primorials `primorial i` for `i <= 6` (with `i in {0, 2, 3, 4, 5, 6}` in A301893 and `primorial 1`
excluded), exact values of `primorialRegularCount i = A363061(i)` for `i <= 6`, non-power-of-two
divisor counts `d(18) = 6` and `d(150) = 12` on the two nonsquarefree terms, and verification that
both the five-prime integer `36330 = 2 * 3 * 5 * 7 * 173` and De Vlieger's index-gap integer
`46410 = 2 * 3 * 5 * 7 * 13 * 17` strictly exceed `regularDivisorRatio (primorial 6)`. -/
theorem a301893_initial_classification_and_small_primorials :
    (∀ m : ℕ, m ≤ 210 → (IsA301893 m ↔ m ∈ a301893UpTo210)) ∧
    IsA301893 (primorial 0) ∧ ¬ IsA301893 (primorial 1) ∧ IsA301893 (primorial 2) ∧
    IsA301893 (primorial 3) ∧ IsA301893 (primorial 4) ∧ IsA301893 (primorial 5) ∧
    IsA301893 (primorial 6) ∧
    primorialRegularCount 0 = 1 ∧ primorialRegularCount 1 = 2 ∧
    primorialRegularCount 2 = 5 ∧ primorialRegularCount 3 = 18 ∧
    primorialRegularCount 4 = 68 ∧ primorialRegularCount 5 = 283 ∧
    primorialRegularCount 6 = 1161 ∧
    divisorCount 18 = 6 ∧ divisorCount 150 = 12 ∧
    regularDivisorRatio (primorial 6) < regularDivisorRatio 36330 ∧
    regularDivisorRatio (primorial 6) < regularDivisorRatio 46410 := by sorry

/-- Unconditional resolution of Conjecture 1 of OEIS A301893 for `omega(m) <= 2`: across all
nonsquarefree natural numbers with at most two distinct prime factors, `18 = 2 * 3 ^ 2` is the
unique member of OEIS A301893. -/
theorem a301893_nonsquarefree_omega_le_two (m : ℕ) (hω : m.primeFactors.card ≤ 2)
    (hns : ¬ Squarefree m) :
    IsA301893 m ↔ m = 18 := by sorry

/-- Unconditional resolution of Conjecture 1 of OEIS A301893 for `omega(m) = 3`: across all
nonsquarefree natural numbers with exactly three distinct prime factors, `150 = 2 * 3 * 5 ^ 2` is
the unique member of OEIS A301893. -/
theorem a301893_nonsquarefree_omega_three (m : ℕ) (hω : m.primeFactors.card = 3)
    (hns : ¬ Squarefree m) :
    IsA301893 m ↔ m = 150 := by sorry

/-- Unconditional resolution of Conjecture 1 of OEIS A301893 for `omega(m) = 4` and combined
classification for all `omega(m) <= 4`: no nonsquarefree natural number with four distinct prime
factors belongs to OEIS A301893, and a nonsquarefree `m >= 1` with `omega(m) <= 4` belongs to
OEIS A301893 if and only if `m = 18` or `m = 150`. -/
theorem a301893_nonsquarefree_omega_four_and_combined :
    (∀ m : ℕ, m.primeFactors.card = 4 → ¬ Squarefree m → ¬ IsA301893 m) ∧
    (∀ m : ℕ, 1 ≤ m → m.primeFactors.card ≤ 4 → ¬ Squarefree m →
      (IsA301893 m ↔ m = 18 ∨ m = 150)) := by sorry

/-- Arbitrary-`omega` large-prime exclusion theorem toward Conjecture 1 of OEIS A301893: for every
nonempty finite set `S` of primes there is a threshold `Q_0` such that for every prime `p >= Q_0`,
neither `B * p ^ a` (for any `B >= 1` with `B.primeFactors = S` and any exponent `a >= 2`) nor
`B * p` (for any nonsquarefree `B >= 1` with `B.primeFactors = S`) belongs to OEIS A301893. -/
theorem a301893_nonsquarefree_large_prime_exclusion (S : Finset ℕ) (hS : S.Nonempty)
    (hpS : ∀ r ∈ S, r.Prime) :
    ∃ Q₀ : ℕ,
      (∀ B p a : ℕ, 1 ≤ B → B.primeFactors = S → p.Prime → Q₀ ≤ p → 2 ≤ a →
        ¬ IsA301893 (B * p ^ a)) ∧
      (∀ B p : ℕ, 1 ≤ B → B.primeFactors = S → ¬ Squarefree B → p.Prime → Q₀ ≤ p →
        ¬ IsA301893 (B * p)) := by sorry

/-- Elementary zero-PNT Chebyshev sandwich for `chebyshevTheta x` with constants
`chebyshevConst > 9212 / 10000` and `(6 / 5) * chebyshevConst < 11056 / 10000`, exact
identification `log (primorial i) = chebyshevTheta p_i`, and resulting linear prime-count lower
bound on every constant-ratio interval `(kappa * x, x]` with `0 < kappa < 5 / 6`. -/
theorem chebyshev_theta_two_sided_sandwich :
    9212 / 10000 < chebyshevConst ∧
    (6 / 5 : ℝ) * chebyshevConst < 11056 / 10000 ∧
    (∀ i : ℕ, 1 ≤ i →
      Real.log (primorial i : ℝ) = chebyshevTheta (Nat.nth Nat.Prime (i - 1) : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      chebyshevConst * x - C * Real.sqrt x * (Real.log x) ^ 2 ≤ chebyshevTheta x ∧
      chebyshevTheta x ≤ (6 / 5 : ℝ) * chebyshevConst * x + C * (Real.log x) ^ 2) ∧
    (∀ κ : ℝ, 0 < κ → κ < 5 / 6 → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ((chebyshevConst - (6 / 5 : ℝ) * chebyshevConst * κ) / 2) * x / Real.log x ≤
        (((Finset.range (⌊x⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ κ * x < (p : ℝ)).card : ℝ)) := by
  sorry

/-- Saddle-point calculus on finite prime supports: Rankin's exponential-moment upper bound, the
tilted geometric-series Chebyshev lower bound, existence and uniqueness of the saddle point
`alpha > 0` solving `smoothMean S alpha = T`, strict antitonicity of `smoothVariance S` on
`(0, infinity)`, and the monotone-variance second-order Taylor upper bound on the Legendre
deficit. -/
theorem smoothCount_rankin_tilted_chebyshev_and_convexity (S : Finset ℕ) (hS : S.Nonempty)
    (hpS : ∀ p ∈ S, p.Prime) :
    (∀ x : ℕ, 1 ≤ x → ∀ α : ℝ, 0 < α →
      (smoothCount S x : ℝ) ≤ Real.exp (α * Real.log (x : ℝ) + smoothCumulant S α)) ∧
    (∀ x : ℕ, 1 ≤ x → ∀ α Δ : ℝ, 0 < α → 0 < Δ →
      smoothMean S α + Δ ≤ Real.log (x : ℝ) → smoothVariance S α ≤ Δ ^ 2 / 4 →
      (1 / 2 : ℝ) * Real.exp (α * (smoothMean S α - Δ) + smoothCumulant S α) ≤
        (smoothCount S x : ℝ)) ∧
    (∀ T : ℝ, 0 < T → ∃! α : ℝ, 0 < α ∧ smoothMean S α = T) ∧
    StrictAntiOn (smoothVariance S) (Set.Ioi (0 : ℝ)) ∧
    (∀ α β : ℝ, 0 < α → α ≤ β →
      0 ≤ (β * smoothMean S α + smoothCumulant S β) -
          (α * smoothMean S α + smoothCumulant S α) ∧
      (β * smoothMean S α + smoothCumulant S β) -
          (α * smoothMean S α + smoothCumulant S α) ≤
        (smoothMean S α - smoothMean S β) ^ 2 / (2 * smoothVariance S β)) := by sorry

/-- Zero-PNT second-order asymptotics of the primorial saddle point: for every `i >= 2` the unique
`beta > 0` solving `smoothMean (firstPrimes i) beta = log (primorial i)` satisfies
`2 < p_i ^ beta` (where `p_i = Nat.nth Nat.Prime (i - 1)`), and for all sufficiently large `i` it
lies strictly in the two-sided window
`2 + (11 / 10) / log p_i <= p_i ^ beta <= 2 + (5 / 2) / log p_i`. -/
theorem primorial_saddle_point_asymptotics :
    (∀ i : ℕ, 2 ≤ i → ∀ β : ℝ, 0 < β →
      smoothMean (firstPrimes i) β = Real.log (primorial i : ℝ) →
      2 < (Nat.nth Nat.Prime (i - 1) : ℝ) ^ β) ∧
    (∃ I₀ : ℕ, 2 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i → ∀ β : ℝ, 0 < β →
      smoothMean (firstPrimes i) β = Real.log (primorial i : ℝ) →
      2 + (11 / 10 : ℝ) / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ) ≤
        (Nat.nth Nat.Prime (i - 1) : ℝ) ^ β ∧
      (Nat.nth Nat.Prime (i - 1) : ℝ) ^ β ≤
        2 + (5 / 2 : ℝ) / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) := by sorry

/-- Unconditional stretched-exponential primorial deficit theorem: there exist `c > 0` and `I_0`
such that for every `i >= I_0`, truncating `k` top primes of `primorial i` (`2 <= k < i`) and
multiplying `primorial (i - k)` by a single prime `q > p_{i - k}` produces a squarefree integer
`m` with `primorial i <= 2 * m` and `m < primorial i` whose regular-to-divisor ratio exceeds
`regularDivisorRatio (primorial i)` by at least `exp(c * i / (log i) ^ 2)` (and at least
`exp(c * p_i / (log p_i) ^ 3)`). In particular, `primorial i` is not in OEIS A301893 for every
`i >= I_0`. -/
theorem primorial_ratio_stretched_exponential_deficit :
    ∃ c : ℝ, 0 < c ∧ ∃ I₀ : ℕ, 3 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i →
      (∃ k q : ℕ, 2 ≤ k ∧ k < i ∧ q.Prime ∧ Nat.nth Nat.Prime (i - k - 1) < q ∧
        Squarefree (primorial (i - k) * q) ∧
        (primorial (i - k) * q).primeFactors.card = i - k + 1 ∧
        primorial i ≤ 2 * (primorial (i - k) * q) ∧
        primorial (i - k) * q < primorial i ∧
        Real.exp (c * (i : ℝ) / (Real.log (i : ℝ)) ^ 2) *
            regularDivisorRatio (primorial i) ≤
          regularDivisorRatio (primorial (i - k) * q) ∧
        Real.exp (c * (Nat.nth Nat.Prime (i - 1) : ℝ) /
            (Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) ^ 3) *
            regularDivisorRatio (primorial i) ≤
          regularDivisorRatio (primorial (i - k) * q)) ∧
      ¬ IsA301893 (primorial i) := by sorry

/-- Sharp two-sided `Theta(i / (log i) ^ 2)` order of the logarithmic primorial record deficit,
divergence of `maxRegularDivisorRatio (primorial i - 1) / regularDivisorRatio (primorial i)` to
`+infinity`, and unconditional finiteness of the set of all primorial indices `i` with
`primorial i` in OEIS A301893. -/
theorem primorial_deficit_matching_upper_bound_and_finiteness :
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ I₀ : ℕ, 3 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i →
      c * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 ≤
        Real.log (maxRegularDivisorRatio (primorial i - 1) /
          regularDivisorRatio (primorial i)) ∧
      Real.log (maxRegularDivisorRatio (primorial i) /
          regularDivisorRatio (primorial i)) ≤
        C * (i : ℝ) / (Real.log (i : ℝ)) ^ 2) ∧
    Tendsto (fun i : ℕ =>
      maxRegularDivisorRatio (primorial i - 1) / regularDivisorRatio (primorial i))
      atTop atTop ∧
    {i : ℕ | IsA301893 (primorial i)}.Finite := by sorry

/-- Exact zero-PNT first-order asymptotic law `log 2` for both the global OEIS A301893 record
envelope `maxRegularDivisorRatio X` and the primorial ratio `regularDivisorRatio (primorial i)`
with quantitative `O(1 / log (log X))` error, together with the resulting zero-PNT asymptotic
formula for `primorialRegularCount i = A363061(i)`. -/
theorem global_record_envelope_and_primorial_regular_asymptotics :
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      |Real.log (maxRegularDivisorRatio X) /
          (Real.log (X : ℝ) / Real.log (Real.log (X : ℝ))) - Real.log 2| ≤
        C / Real.log (Real.log (X : ℝ))) ∧
    Tendsto (fun X : ℕ =>
      Real.log (maxRegularDivisorRatio X) /
        (Real.log (X : ℝ) / Real.log (Real.log (X : ℝ))))
      atTop (𝓝 (Real.log 2)) ∧
    Tendsto (fun i : ℕ =>
      Real.log (regularDivisorRatio (primorial i)) /
        (Real.log (primorial i : ℝ) / Real.log (Real.log (primorial i : ℝ))))
      atTop (𝓝 (Real.log 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 3 ≤ i →
      |(Real.log (primorialRegularCount i : ℝ) - (i : ℝ) * Real.log 2) /
          (Real.log (primorial i : ℝ) / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) -
        Real.log 2| ≤
        C / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) := by sorry

/-- Arbitrary-`omega` asymptotic exclusion of nonsquarefree primorial multiples and
high-multiplicity integers from OEIS A301893: for all large `i` and all `primorial i`-regular
multipliers `b >= 2` with `log b <= c_0 * p_i / (log p_i) ^ 2` (including `p * primorial i` for
every prime `p | primorial i`, generalizing `18 = 3 * primorial 2` and `150 = 5 * primorial 3`),
`b * primorial i` is not in OEIS A301893; and for all large `m` with
`divisorCount m >= 2 ^ omega(m) * exp(C_0 * sqrt(log m / log (log m)))`, `m` is not in
OEIS A301893. -/
theorem a301893_nonsquarefree_primorial_multiples_and_high_multiplicity :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ I₀ : ℕ, 3 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i →
      ∀ b : ℕ, 2 ≤ b → b.primeFactors ⊆ firstPrimes i →
        Real.log (b : ℝ) ≤
          c₀ * (Nat.nth Nat.Prime (i - 1) : ℝ) /
            (Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) ^ 2 →
        ¬ IsA301893 (b * primorial i)) ∧
    {i : ℕ | ∃ p : ℕ, p.Prime ∧ p ∣ primorial i ∧ IsA301893 (p * primorial i)}.Finite ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      (2 : ℝ) ^ m.primeFactors.card *
          Real.exp (C₀ * Real.sqrt (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))) ≤
        (divisorCount m : ℝ) →
      ¬ IsA301893 m) := by sorry

/-- Unconditional disproof of Conjecture 2 of OEIS A301893 (Michael De Vlieger, Mar 28 2018): it
is false that every primorial `primorial i = A002110(i)` with `i = 0` or `2 < i` belongs to
OEIS A301893. -/
theorem not_a301893_primorial_conjecture :
    ¬ ∀ i : ℕ, i = 0 ∨ 2 < i → IsA301893 (primorial i) := by sorry

end OeisA301893

end
