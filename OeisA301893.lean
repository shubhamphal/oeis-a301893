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

private theorem pA0 {n : ℕ} (hn : 1 ≤ n) : 0 < n.divisors.card :=
  card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩

private theorem pA1 (m : ℕ) : IsA301893 m ↔
    1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → k < m → regularDivisorRatio k < regularDivisorRatio m := by
  refine and_congr_right fun hm => forall₃_congr fun k hk _ => ?_
  rw [regularDivisorRatio, regularDivisorRatio, divisorCount, divisorCount,
    div_lt_div_iff₀ (Nat.cast_pos.mpr (pA0 hk)) (Nat.cast_pos.mpr (pA0 hm))]
  exact_mod_cast Iff.rfl

private theorem pA2 {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (∃ e : ℕ, k ∣ m ^ e) ↔ k.primeFactors ⊆ m.primeFactors := by
  refine ⟨fun ⟨_, hd⟩ p hp => ?_, fun hs => ⟨k, ?_⟩⟩
  · rcases Nat.mem_primeFactors.mp hp with ⟨hp, hpk, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow (dvd_trans hpk hd), by omega⟩
  · rw [← Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero k (by omega))]; intro p
    by_cases h0 : k.factorization p = 0
    · simp [h0]
    · rcases Nat.mem_primeFactors.mp
        (hs (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr h0)) with ⟨hp, hd, hm0⟩
      have h1 := (hp.dvd_iff_one_le_factorization hm0).mp hd
      have := Nat.lt_pow_self (n := k.factorization p) hp.one_lt
      have := Nat.le_of_dvd hk (Nat.ordProj_dvd k p)
      simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact le_trans (by omega) (Nat.le_mul_of_pos_right k h1)

private theorem pA3 {m : ℕ} (hm : 1 ≤ m) :
    regularCount m = smoothCount m.primeFactors m := by
  unfold regularCount smoothCount; congr 1; ext k; simp only [mem_filter, mem_Icc]
  exact and_congr_right fun hk => pA2 hm hk.1

private theorem pA4 (S : Finset ℕ) : smoothCount S 0 = 0 := by simp [smoothCount]

private theorem pA5 {x : ℕ} (hx : 1 ≤ x) : smoothCount ∅ x = 1 := by
  unfold smoothCount; rw [show ((Icc 1 x).filter fun k : ℕ => k.primeFactors ⊆ ∅) = {1} from by
    ext k; simp only [mem_filter, mem_Icc, subset_empty, Nat.primeFactors_eq_empty, mem_singleton]
    omega]; rfl

private theorem pA6 {S T : Finset ℕ} (h : S ⊆ T) (x : ℕ) :
    smoothCount S x ≤ smoothCount T x :=
  card_le_card (monotone_filter_right _ fun _ _ hk => Subset.trans hk h)

private theorem pA7 (S : Finset ℕ) {x y : ℕ} (h : x ≤ y) :
    smoothCount S x ≤ smoothCount S y :=
  card_le_card (monotone_filter_left _ (Icc_subset_Icc_right h))

private theorem pA8 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p ∈ S) (x : ℕ) :
    smoothCount S x = smoothCount (S.erase p) x + smoothCount S (x / p) := by
  have pp := hS p hp; set A := (Icc 1 x).filter (·.primeFactors ⊆ S)
  have h1 : (A.filter (¬ p ∣ ·)) = (Icc 1 x).filter (·.primeFactors ⊆ S.erase p) := by
    ext k; simp only [A, mem_filter, mem_Icc, subset_erase, Nat.mem_primeFactors, and_assoc]
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun ⟨_, e, _⟩ => d e⟩,
      fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun e => d ⟨pp, e, by omega⟩⟩⟩
  have h2 : smoothCount S (x / p) = (A.filter (p ∣ ·)).card :=
    card_bij (fun t _ => p * t) (fun t ht => by
      rcases mem_filter.mp ht with ⟨tI, ts⟩; rcases mem_Icc.mp tI with ⟨t1, t2⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pp.pos t1,
        mul_comm t p ▸ (Nat.le_div_iff_mul_le pp.pos).mp t2⟩, ?_⟩, dvd_mul_right p t⟩
      rw [Nat.primeFactors_mul pp.ne_zero (by omega), pp.primeFactors]
      exact union_subset (singleton_subset_iff.mpr hp) ts)
      (fun _ _ _ _ => mul_left_cancel₀ pp.ne_zero) fun _ hk => by
        rcases mem_filter.mp hk with ⟨kA, t, rfl⟩
        rcases mem_filter.mp kA with ⟨kI, ks⟩; rcases mem_Icc.mp kI with ⟨k1, k2⟩
        exact ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => by simp [h] at k1,
          (Nat.le_div_iff_mul_le pp.pos).mpr (mul_comm p t ▸ k2)⟩,
          Subset.trans (Nat.primeFactors_mono (dvd_mul_left t p) (by omega)) ks⟩, rfl⟩
  rw [show smoothCount S x = A.card from rfl, ← card_filter_add_card_filter_not (p ∣ ·) (s := A),
    add_comm, h1, h2]; rfl

private theorem pA9 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p ∈ S)
    (x : ℕ) : smoothCount S x =
      ∑ e ∈ range (Nat.log p x + 1), smoothCount (S.erase p) (x / p ^ e) := by
  have hit : ∀ n, smoothCount S x = (∑ e ∈ range n, smoothCount (S.erase p) (x / p ^ e)) +
      smoothCount S (x / p ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pA8 S hS hp, Nat.div_div_eq_div_mul, ← pow_succ, add_assoc]
  rw [hit (Nat.log p x + 1),
    Nat.div_eq_zero_iff.mpr (Or.inr (Nat.lt_pow_succ_log_self (hS p hp).one_lt x)), pA4,
    add_zero]

private theorem pA10 {S : Finset ℕ} {k : ℕ} (hk : k ≠ 0) (hs : k.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ k.factorization p = k := by
  rw [← prod_subset hs fun p _ hp => by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp; simp [hp],
    ← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hk

private theorem pA11 {S T : Finset ℕ} (_ : ∀ p ∈ S, p.Prime) (hT : ∀ q ∈ T, q.Prime)
    (f : ℕ → ℕ) (hi : Set.InjOn f (S : Set ℕ)) (hf : ∀ p ∈ S, f p ∈ T ∧ f p ≤ p) (x : ℕ) :
    smoothCount S x ≤ smoothCount T x := by
  have hfp : ∀ p ∈ S, (f p).Prime := fun p hp => hT _ (hf p hp).1
  let g : ℕ → ℕ := fun k => ∏ p ∈ S, f p ^ k.factorization p
  have hfa : ∀ k, ∀ p ∈ S, (g k).factorization (f p) = k.factorization p := fun k p hp => by
    rw [Nat.factorization_prod fun r hr => pow_ne_zero _ (hfp r hr).ne_zero, sum_apply',
      sum_eq_single p (fun r hr ne => ?_) fun h => absurd hp h]
    · simp [(hfp p hp).factorization]
    · rw [(hfp r hr).factorization_pow]
      exact Finsupp.single_eq_of_ne fun e => ne (hi hr hp e.symm)
  refine card_le_card_of_injOn g (fun k hk => ?_) fun k₁ h₁ k₂ h₂ e => ?_
  · rcases mem_filter.mp hk with ⟨hkI, hks⟩; rcases mem_Icc.mp hkI with ⟨k1, k2⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨one_le_prod' fun p hp => Nat.one_le_pow _ _ (hfp p hp).pos,
      le_trans (prod_le_prod' fun p hp => Nat.pow_le_pow_left (hf p hp).2 _)
        (le_trans (pA10 (by omega) hks).le k2)⟩, fun q hq => ?_⟩
    rcases Nat.mem_primeFactors.mp hq with ⟨qp, qd, _⟩
    rcases qp.prime.exists_mem_finset_dvd qd with ⟨p, hp, pw⟩
    exact ((Nat.prime_dvd_prime_iff_eq qp (hfp p hp)).mp (qp.dvd_of_dvd_pow pw)).symm ▸ (hf p hp).1
  · simp only [mem_coe, mem_filter, mem_Icc] at h₁ h₂
    rw [← pA10 (by omega) h₁.2, ← pA10 (by omega) h₂.2]
    exact prod_congr rfl fun p hp => by rw [← hfa k₁ p hp, ← hfa k₂ p hp, e]

private theorem pA12 {i q : ℕ} (hq : q ∈ firstPrimes i) : q.Prime := by
  rcases mem_image.mp hq with ⟨k, _, rfl⟩; exact Nat.prime_nth_prime k

private theorem pA13 (i : ℕ) : (firstPrimes i).card = i := by
  rw [firstPrimes, card_image_of_injective _
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective, card_range]

private theorem pA14 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (x : ℕ) :
    smoothCount S x ≤ smoothCount (firstPrimes S.card) x := by
  let idx : ℕ → ℕ := fun p => (S.filter (· < p)).card
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : ∀ {p q}, p ∈ S → p < q → idx p < idx q := fun hp pq => card_lt_card
    ⟨fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, lt_trans (mem_filter.mp hr).2 pq⟩,
      fun hs => (lt_irrefl _) (mem_filter.mp (hs (mem_filter.mpr ⟨hp, pq⟩))).2⟩
  refine pA11 hS (fun _ => pA12) (fun p => Nat.nth Nat.Prime (idx p))
    (fun p hp q hq e => ?_) (fun p hp => ⟨mem_image.mpr ⟨idx p, mem_range.mpr (card_lt_card
      ⟨filter_subset _ S, fun hs => (lt_irrefl p) (mem_filter.mp (hs hp)).2⟩), rfl⟩, ?_⟩) x
  · rcases lt_trichotomy p q with h | rfl | h
    · exact absurd e (hm (hlt hp h)).ne
    · rfl
    · exact absurd e (hm (hlt hq h)).ne'
  · refine le_trans (hm.monotone ?_) (Nat.nth_count (hS p hp)).le
    rw [Nat.count_eq_card_filter_range]
    exact card_le_card fun r hr =>
      mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hr).2, hS r (mem_filter.mp hr).1⟩

private theorem pA15 {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  set S := n.primeFactors
  rw [show ∏ p ∈ S, (n.factorization p + 1) = ∏ p ∈ S, (range (n.factorization p + 1)).card
    from by simp, ← card_pi]
  refine card_bij (fun d _ p _ => d.factorization p)
    (fun d hd => mem_pi.mpr fun p _ => mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp hd).1)
        hn).mpr (Nat.mem_divisors.mp hd).1 p))) (fun d₁ h₁ d₂ h₂ e => ?_) fun e he => ?_
  · rcases Nat.mem_divisors.mp h₁ with ⟨v1, _⟩; rcases Nat.mem_divisors.mp h₂ with ⟨v2, _⟩
    rw [← pA10 (ne_zero_of_dvd_ne_zero hn v1) (Nat.primeFactors_mono v1 hn),
      ← pA10 (ne_zero_of_dvd_ne_zero hn v2) (Nat.primeFactors_mono v2 hn)]
    exact prod_congr rfl fun p hp => congr_arg (p ^ ·) (congr_fun (congr_fun e p) hp)
  · refine ⟨∏ p ∈ S.attach, p.1 ^ e p.1 p.2, Nat.mem_divisors.mpr ⟨?_, hn⟩,
      funext fun p => funext fun hp => ?_⟩
    · rw [← pA10 (k := n) hn Subset.rfl, ← prod_attach S]
      exact prod_dvd_prod_of_dvd _ _ fun p _ =>
        Nat.pow_dvd_pow p.1 (Nat.lt_succ_iff.mp (mem_range.mp (mem_pi.mp he p.1 p.2)))
    · rw [Nat.factorization_prod fun q _ =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero, sum_apply',
        sum_eq_single ⟨p, hp⟩ (fun r _ hr => ?_) fun h => absurd (mem_attach _ _) h]
      · simp [(Nat.prime_of_mem_primeFactors hp).factorization]
      · rw [(Nat.prime_of_mem_primeFactors r.2).factorization_pow]
        exact Finsupp.single_eq_of_ne fun h => hr (Subtype.ext h.symm)

private theorem pA16 {m : ℕ} (hm : 1 ≤ m) : divisorCount m ≤ regularCount m ∧
    (regularCount m = divisorCount m ↔ m.primeFactors.card ≤ 1) := by
  have hm0 : m ≠ 0 := by omega
  rw [pA3 hm]; unfold divisorCount smoothCount
  set R := (Icc 1 m).filter fun k : ℕ => k.primeFactors ⊆ m.primeFactors
  have hsub : m.divisors ⊆ R := fun k hk => by
    have hd := (Nat.mem_divisors.mp hk).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hm, Nat.le_of_dvd hm hd⟩,
      Nat.primeFactors_mono hd hm0⟩
  refine ⟨card_le_card hsub, ⟨fun heq => ?_, fun _ => congr_arg card (Subset.antisymm ?_ hsub)⟩⟩
  · by_contra hgt
    rcases one_lt_card.mp (show 1 < m.primeFactors.card by omega) with ⟨p₁, h₁, p₂, h₂, ne⟩
    have ⟨p, q, pm, qm, pq⟩ : ∃ p q, p ∈ m.primeFactors ∧ q ∈ m.primeFactors ∧ p < q :=
      (lt_or_gt_of_ne ne).elim (⟨p₁, p₂, h₁, h₂, ·⟩) (⟨p₂, p₁, h₂, h₁, ·⟩)
    have hp := Nat.prime_of_mem_primeFactors pm; set a := m.factorization p
    have hc := ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors qm)).mpr pq.ne).pow_left a
    have hkl : p ^ (a + 1) ≤ m := pow_succ p a ▸ le_trans (Nat.mul_le_mul_left _ pq.le)
      (Nat.le_of_dvd hm (hc.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m p)
        (Nat.dvd_of_mem_primeFactors qm)))
    have hkm : p ^ (a + 1) ∈ R := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hkl⟩, by
      rw [Nat.primeFactors_pow p a.succ_ne_zero, hp.primeFactors]
      exact singleton_subset_iff.mpr pm⟩
    refine (card_lt_card ⟨hsub, fun hr => ?_⟩).ne' heq
    exact absurd ((hp.pow_dvd_iff_le_factorization hm0).mp (Nat.mem_divisors.mp (hr hkm)).1)
      (by omega)
  · intro k hk; rcases mem_filter.mp hk with ⟨hkI, hks⟩; rcases mem_Icc.mp hkI with ⟨k1, k2⟩
    refine Nat.mem_divisors.mpr ⟨?_, hm0⟩
    rcases m.primeFactors.card.eq_zero_or_pos with c0 | _
    · rcases Nat.primeFactors_eq_empty.mp (subset_empty.mp (card_eq_zero.mp c0 ▸ hks))
        with rfl | rfl <;> [omega; exact one_dvd m]
    · rcases card_eq_one.mp (show m.primeFactors.card = 1 by omega) with ⟨p, mp⟩
      have em := pA10 hm0 mp.le; have ek := pA10 (by omega) (mp ▸ hks)
      rw [prod_singleton] at em ek; rw [← ek, ← em]
      exact Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right
        (Nat.prime_of_mem_primeFactors (mp ▸ mem_singleton_self p)).one_lt).mp (by rwa [ek, em]))

private theorem pA17 {m p : ℕ} (hs : Squarefree m) (hp : p ∈ m.primeFactors) :
    m.factorization p = 1 := by
  rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hd, hm0⟩
  have := (hpp.dvd_iff_one_le_factorization hm0).mp hd
  by_contra h; exact hpp.not_isUnit (hs p (sq p ▸ dvd_trans
    (Nat.pow_dvd_pow p (show 2 ≤ _ by omega)) (Nat.ordProj_dvd m p)))

private theorem pA18 {m : ℕ} (hs : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  rw [pA15 hs.ne_zero, prod_congr rfl fun p hp => by rw [pA17 hs hp], prod_const]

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
    (∀ m : ℕ, IsA301893 m → Squarefree m → divisorCount m = 2 ^ m.primeFactors.card) := by
  refine ⟨pA1, fun _ => pA3,
    fun S hS _ hp x => ⟨pA8 S hS hp x, pA9 S hS hp x⟩, fun _ _ => pA11,
    fun m hm => pA3 hm ▸ pA14 _ (fun _ => Nat.prime_of_mem_primeFactors) m,
    fun _ => pA16, fun m hω hm => ?_, fun _ _ => pA18⟩
  have hne : m ≠ 1 := fun h => by simp [h] at hω
  have hlt := hm.2 1 le_rfl (by have := hm.1; omega)
  rw [pA3 le_rfl, Nat.primeFactors_one, pA5 le_rfl, (pA16 hm.1).2.mpr hω.le,
    show (1 : ℕ).divisors.card = 1 by simp] at hlt
  unfold divisorCount at hlt; omega

private theorem pA19 (k : ℕ) {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    (k + 1 : ℝ) * (u - v) * v ^ k ≤ u ^ (k + 1) - v ^ (k + 1) ∧
    u ^ (k + 1) - v ^ (k + 1) ≤ (k + 1 : ℝ) * (u - v) * u ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : u ^ (k + 1 + 1) - v ^ (k + 1 + 1) =
        u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1) := by ring
    have h1 := le_trans (mul_le_mul_of_nonneg_left ih.1 hv)
      (mul_le_mul_of_nonneg_right hvu (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu (k + 1))))
    have h2 := mul_le_mul_of_nonneg_left ih.2 (le_trans hv hvu)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu (k + 1)) (sub_nonneg.mpr hvu)
    have e1 : ((k + 1 : ℕ) + 1 : ℝ) * (u - v) * v ^ (k + 1) =
        v * ((k + 1 : ℝ) * (u - v) * v ^ k) + (u - v) * v ^ (k + 1) := by push_cast; ring
    have e2 : ((k + 1 : ℕ) + 1 : ℝ) * (u - v) * u ^ (k + 1) =
        u * ((k + 1 : ℝ) * (u - v) * u ^ k) + (u - v) * u ^ (k + 1) := by push_cast; ring
    exact ⟨by linarith, by linarith⟩

private theorem pA20 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < (S.card.factorial : ℝ) * ∏ p ∈ S, Real.log (p : ℝ) :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (prod_pos fun p hp => Real.log_pos (Nat.one_lt_cast.mpr (hS p hp).one_lt))

private theorem pA21 {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) :
    ((insert q S).card.factorial : ℝ) * ∏ p ∈ insert q S, Real.log (p : ℝ) =
      (S.card + 1 : ℝ) * Real.log (q : ℝ) * ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log p) := by
  rw [card_insert_of_notMem hq, Nat.factorial_succ, prod_insert hq]; push_cast; ring

private theorem pA22 {y : ℝ} (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d) :
    ⌊y / (d : ℝ)⌋₊ = ⌊y⌋₊ / d := by
  have dr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine le_antisymm ((Nat.le_div_iff_mul_le hd).mpr (Nat.le_floor ?_)) (Nat.le_floor ?_)
  · rw [Nat.cast_mul]; exact (le_div_iff₀ dr).mp (Nat.floor_le (div_nonneg hy dr.le))
  · rw [le_div_iff₀ dr, ← Nat.cast_mul]
    exact le_trans (Nat.cast_le.mpr (Nat.div_mul_le_self _ d)) (Nat.floor_le hy)

private theorem pA23 (S : Finset ℕ) : (∀ p ∈ S, p.Prime) → ∀ y : ℝ, 1 ≤ y → (Real.log y) ^
    S.card / ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log p) ≤ smoothCount S ⌊y⌋₊ := by
  induction S using Finset.induction_on with
  | empty => intro _ _ hy; simp [pA5 (Nat.le_floor (by exact_mod_cast hy))]
  | insert q S' hq ih =>
    intro hS y hy
    have qp := hS q (mem_insert_self q S')
    have hS' : ∀ p ∈ S', p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    set k := S'.card; set x := ⌊y⌋₊; set E := Nat.log q x; set lq := Real.log (q : ℝ)
    set D := (k.factorial : ℝ) * ∏ p ∈ S', Real.log p
    have hlq : 0 < lq := Real.log_pos (Nat.one_lt_cast.mpr qp.one_lt)
    have hD : 0 < D := pA20 hS'
    have hk1 : (0 : ℝ) < k + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have hx1 : 1 ≤ x := Nat.le_floor (by exact_mod_cast hy)
    have hqy : ∀ {e}, e ≤ E → (q : ℝ) ^ e ≤ y := fun he =>
      le_trans (by exact_mod_cast Nat.pow_le_of_le_log (by omega) he) (Nat.floor_le (by linarith))
    let a : ℕ → ℝ := fun e => Real.log y - e * lq
    have han : ∀ {e}, e ≤ E → 0 ≤ a e := fun {e} he => sub_nonneg.mpr
      (Real.log_pow (q : ℝ) e ▸ Real.log_le_log (pow_pos (Nat.cast_pos.mpr qp.pos) e) (hqy he))
    have haE : a E ≤ lq := by
      have hl := Real.log_le_log (by linarith) (show y < (q : ℝ) ^ (E + 1) by
        exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self qp.one_lt x)).le
      rw [Real.log_pow] at hl; push_cast at hl; dsimp only [a]; linarith
    have hp1 : a 0 ^ (k + 1) - a E ^ (k + 1) ≤ ∑ e ∈ range E, (k + 1 : ℝ) * lq * a e ^ k := by
      rw [← sum_range_sub' (fun e => a e ^ (k + 1)) E]
      refine sum_le_sum fun e he => ?_
      have hd : a e - a (e + 1) = lq := by dsimp only [a]; push_cast; ring
      exact hd ▸ (pA19 k (han (mem_range.mp he)) (by linarith)).2
    have hp2 : a E ^ (k + 1) ≤ (k + 1 : ℝ) * lq * a E ^ k := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right
        (le_trans haE (le_mul_of_one_le_left hlq.le (by linarith))) (pow_nonneg (han le_rfl) k)
    have hsb : a 0 ^ (k + 1) ≤ (k + 1 : ℝ) * lq * ∑ e ∈ range (E + 1), a e ^ k := by
      rw [sum_range_succ, mul_add, mul_sum]; linarith
    rw [pA21 hq, card_insert_of_notMem hq, div_le_iff₀ (mul_pos (mul_pos hk1 hlq) hD),
      show Real.log y = a 0 by simp [a], pA9 _ hS (mem_insert_self q S') x,
      erase_insert hq, Nat.cast_sum, sum_mul]
    refine le_trans hsb ?_; rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    have qp' : (0 : ℝ) < (q : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr qp.pos) e
    have h := ih hS' _ ((one_le_div qp').mpr (hqy (Nat.lt_succ_iff.mp (mem_range.mp he))))
    rw [← Nat.cast_pow (α := ℝ), pA22 (by linarith) (pow_pos qp.pos e), Nat.cast_pow,
      Real.log_div (by linarith) qp'.ne', Real.log_pow, div_le_iff₀ hD] at h
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hk1.le hlq.le); linarith

private theorem pA24 (S : Finset ℕ) : (∀ p ∈ S, p.Prime) → ∀ x : ℕ, 1 ≤ x →
    (smoothCount S x : ℝ) ≤ (Real.log (x : ℝ) + ∑ p ∈ S, Real.log p) ^ S.card /
      ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log p) := by
  induction S using Finset.induction_on with
  | empty => intro _ _ hx; simp [pA5 hx]
  | insert q S' hq ih =>
    intro hS x hx
    have qp := hS q (mem_insert_self q S')
    have hS' : ∀ p ∈ S', p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    set k := S'.card; set E := Nat.log q x; set lq := Real.log (q : ℝ)
    set L := ∑ p ∈ S', Real.log (p : ℝ); set D := (k.factorial : ℝ) * ∏ p ∈ S', Real.log p
    have hlq : 0 < lq := Real.log_pos (Nat.one_lt_cast.mpr qp.one_lt)
    have hD : 0 < D := pA20 hS'
    have hL : 0 ≤ L := sum_nonneg fun p hp => Real.log_nonneg (Nat.one_le_cast.mpr (hS' p hp).pos)
    have hk1 : (0 : ℝ) < k + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    let b : ℕ → ℝ := fun e => Real.log (x : ℝ) - e * lq + L
    have hbn : ∀ {e}, e ≤ E → 0 ≤ b e := fun {e} he => by
      have hl := Real.log_le_log (pow_pos (Nat.cast_pos.mpr qp.pos) e)
        (show (q : ℝ) ^ e ≤ x by exact_mod_cast Nat.pow_le_of_le_log (by omega) he)
      rw [Real.log_pow] at hl; dsimp only [b]; linarith
    have bs : ∀ e, b (e + 1) + lq = b e := fun _ => by dsimp only [b]; push_cast; ring
    have hsb : ∑ e ∈ range (E + 1), (k + 1 : ℝ) * lq * b e ^ k ≤ (b 0 + lq) ^ (k + 1) := by
      have ht := sum_range_sub' (fun e => (b e + lq) ^ (k + 1)) (E + 1)
      have hs : ∑ e ∈ range (E + 1), (k + 1 : ℝ) * lq * b e ^ k ≤
          ∑ e ∈ range (E + 1), ((b e + lq) ^ (k + 1) - (b (e + 1) + lq) ^ (k + 1)) :=
        sum_le_sum fun e he => by
          rw [bs]; simpa only [add_sub_cancel_left] using (pA19 k
            (hbn (Nat.lt_succ_iff.mp (mem_range.mp he))) (le_add_of_nonneg_right hlq.le)).1
      linarith [show 0 ≤ (b (E + 1) + lq) ^ (k + 1) from (bs E).symm ▸ pow_nonneg (hbn le_rfl) _]
    rw [pA21 hq, card_insert_of_notMem hq, le_div_iff₀ (mul_pos (mul_pos hk1 hlq) hD),
      show Real.log (x : ℝ) + ∑ p ∈ insert q S', Real.log p = b 0 + lq from by
        rw [sum_insert hq]; simp only [b, Nat.cast_zero, zero_mul, sub_zero, lq, L]; ring,
      pA9 _ hS (mem_insert_self q S') x, erase_insert hq, Nat.cast_sum, sum_mul]
    refine le_trans (sum_le_sum fun e he => ?_) hsb
    have d1 := Nat.div_pos (Nat.pow_le_of_le_log (by omega) (Nat.lt_succ_iff.mp (mem_range.mp he)))
      (pow_pos qp.pos e)
    have qp' : (0 : ℝ) < (q : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr qp.pos) e
    have hl := Real.log_le_log (Nat.cast_pos.mpr d1) ((le_div_iff₀ qp').mpr
      (show ((x / q ^ e : ℕ) : ℝ) * q ^ e ≤ x by exact_mod_cast Nat.div_mul_le_self x (q ^ e)))
    rw [Real.log_div (Nat.cast_pos.mpr hx).ne' qp'.ne', Real.log_pow] at hl
    have ht : (smoothCount S' (x / q ^ e) : ℝ) * D ≤ b e ^ k := (le_div_iff₀ hD).mp
      (le_trans (ih hS' _ d1) (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr d1)) hL)
        (by dsimp only [b]; linarith) k) hD.le))
    have := mul_le_mul_of_nonneg_left ht (mul_nonneg hk1.le hlq.le); linarith

private theorem pA25 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (x : ℕ) (hx : 1 ≤ x) :
    (Real.log (x : ℝ)) ^ S.card / ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log p) ≤
      smoothCount S x ∧
    (smoothCount S x : ℝ) ≤ (Real.log (x : ℝ) + ∑ p ∈ S, Real.log p) ^ S.card /
      ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log p) :=
  ⟨by simpa only [Nat.floor_natCast] using pA23 S hS x (Nat.one_le_cast.mpr hx),
    pA24 S hS x hx⟩

private theorem pA26 {n : ℕ} (h : ∀ p : ℕ, p.Prime → ¬ p * p ∣ n) : Squarefree n :=
  fun d hd => by_cases (fun e : d = 1 => e ▸ isUnit_one) fun h1 =>
    let ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd h1
    absurd (dvd_trans (mul_dvd_mul pd pd) hd) (h p hp)

private theorem pA27 {a b : ℕ} (hc : a.Coprime b) (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a * b) := by
  have s : ∀ {x y p}, Nat.Coprime x y → Squarefree x → Nat.Prime p → p ∣ x → p * p ∣ x * y →
      False := fun c sx hp px d => by
    have u := hp.coprime_iff_not_dvd.mpr fun py => hp.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd px py)
    exact hp.not_isUnit (sx _ ((u.mul_left u).dvd_of_dvd_mul_right d))
  exact pA26 fun p hp d => (hp.prime.dvd_mul.mp (dvd_trans (dvd_mul_left p p) d)).elim
    (fun px => s hc ha hp px d) fun py => s hc.symm hb hp py (mul_comm a b ▸ d)

private theorem pA28 (j : ℕ) :
    1 ≤ primorial j ∧ (primorial j).primeFactors = firstPrimes j ∧ Squarefree (primorial j) := by
  induction j with
  | zero => simp [primorial, firstPrimes]
  | succ j ih =>
    rcases ih with ⟨p1, pf, sf⟩; have qp := Nat.prime_nth_prime j
    have nm : Nat.nth Nat.Prime j ∉ firstPrimes j := fun hm => by
      rcases mem_image.mp hm with ⟨i, hi, e⟩
      have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e
      exact absurd (mem_range.mp hi) (by omega)
    have hc := (qp.coprime_iff_not_dvd.mpr fun v =>
      nm (pf ▸ Nat.mem_primeFactors.mpr ⟨qp, v, by omega⟩)).symm
    have hs : primorial (j + 1) = primorial j * Nat.nth Nat.Prime j := prod_range_succ _ j
    refine ⟨hs ▸ Nat.mul_pos p1 qp.pos, ?_, hs ▸ pA27 hc sf qp.squarefree⟩
    rw [hs, Nat.primeFactors_mul (by omega) qp.ne_zero, pf, qp.primeFactors]
    simp [firstPrimes, range_add_one]

private theorem pA29 (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ m ≥ M₀,
    ∃ n, 1 ≤ n ∧ n < m ∧ c * (Real.log (m : ℝ)) ^ (k + 1) ≤ regularDivisorRatio n := by
  set S := firstPrimes (k + 1); set P := primorial (k + 1)
  rcases pA28 (k + 1) with ⟨hP1, hPpf, hPsf⟩
  have hSp : ∀ r ∈ S, r.Prime := fun _ => pA12
  have hSc : S.card = k + 1 := pA13 (k + 1)
  set D := (S.card.factorial : ℝ) * ∏ r ∈ S, Real.log r
  have hD : 0 < D := pA20 hSp
  refine ⟨(1 / 2 : ℝ) ^ (k + 1) / (D * 2 ^ (k + 2)),
    div_pos (by norm_num) (mul_pos hD (by norm_num)),
    max 16 (2 * P * (Nat.nth Nat.Prime (k + 1) + 1) + 2),
    le_trans (by norm_num) (le_max_left _ _), fun m hm => ?_⟩
  have z0 : 16 ≤ m := le_trans (le_max_left _ _) hm
  have hmP := le_trans (le_max_right _ _) hm
  set n₀ := (m - 1) / (2 * P)
  have hn0 : Nat.nth Nat.Prime (k + 1) + 1 ≤ n₀ :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  rcases Nat.exists_prime_lt_and_le_two_mul n₀ (by omega) with ⟨q, qp, nq, q2⟩
  set n := P * q; have hn1 : 1 ≤ n := Nat.mul_pos hP1 qp.pos
  have hnm : n < m := by
    have : 2 * P * n₀ ≤ m - 1 := Nat.mul_div_le (m - 1) (2 * P)
    have : n ≤ 2 * P * n₀ := by rw [mul_comm 2 P, mul_assoc]; exact Nat.mul_le_mul_left P q2
    omega
  have hm2 : m ≤ 2 * n := by
    have h1 : m - 1 < (n₀ + 1) * (2 * P) :=
      (Nat.div_lt_iff_lt_mul (show 0 < 2 * P by omega)).mp n₀.lt_succ_self
    have h2 : (n₀ + 1) * (2 * P) ≤ 2 * n := by
      rw [show 2 * n = P * (2 * q) by ring, show (n₀ + 1) * (2 * P) = P * (2 * (n₀ + 1)) by ring]
      exact Nat.mul_le_mul_left P (by omega)
    omega
  have qn : q ∉ S := fun h => by
    rcases mem_image.mp h with ⟨i, hi, e⟩
    have : q < Nat.nth Nat.Prime (k + 1) :=
      e ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hi); omega
  have cp := (qp.coprime_iff_not_dvd.mpr fun v => qn (by
    have h : q ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨qp, v, by omega⟩
    rwa [show P.primeFactors = S from hPpf] at h)).symm
  have npf : n.primeFactors = insert q S := by
    rw [Nat.primeFactors_mul (by omega) qp.ne_zero, hPpf, qp.primeFactors, union_comm,
      singleton_union]
  have hrn : (Real.log (n : ℝ)) ^ (k + 1) / D ≤ regularCount n := le_trans
    (hSc ▸ (pA25 S hSp n hn1).1)
    (Nat.cast_le.mpr (pA3 hn1 ▸ npf ▸ pA6 (subset_insert q S) n))
  have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega))
    (show (m : ℝ) ≤ (n : ℝ) ^ 2 by exact_mod_cast (show m ≤ n ^ 2 by nlinarith))
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  refine ⟨n, hn1, hnm, ?_⟩
  rw [regularDivisorRatio, divisorCount, pA18 (pA27 cp hPsf qp.squarefree), npf,
    card_insert_of_notMem qn, hSc, Nat.cast_pow, Nat.cast_ofNat,
    show (1 / 2 : ℝ) ^ (k + 1) / (D * 2 ^ (k + 2)) * (Real.log (m : ℝ)) ^ (k + 1) =
      (((1 / 2 : ℝ) * Real.log m) ^ (k + 1) / D) / 2 ^ (k + 2) from by
      rw [mul_pow, div_div, div_mul_eq_mul_div]]
  exact div_le_div_of_nonneg_right (le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))))
    (by linarith) _) hD.le) hrn) (by norm_num)

private theorem pA30 (m : ℕ) : regularDivisorRatio m ≤ regularCount m := by
  rcases m.eq_zero_or_pos with rfl | hm <;>
    [simp [regularDivisorRatio, divisorCount];
     exact div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (pA0 hm))]

private theorem pA31 {T : ℝ} {m : ℕ} (h : ⌊Real.exp T⌋₊ + 1 ≤ m) : T < Real.log m :=
  Real.log_exp T ▸ Real.log_lt_log (Real.exp_pos T)
    (lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast h))

private theorem pA32 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {m : ℕ} (hm : 1 ≤ m)
    (hL : ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log m) :
    (smoothCount S m : ℝ) ≤ (2 : ℝ) ^ S.card /
      ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log p) * (Real.log m) ^ S.card := by
  refine le_trans (pA24 S hS m hm) ?_
  rw [← mul_div_right_comm, ← mul_pow]
  have h0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  have h1 : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
    sum_nonneg fun p hp => Real.log_nonneg (Nat.one_le_cast.mpr (hS p hp).pos)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (pA20 hS).le

private theorem pA33 (k : ℕ) : {m : ℕ | IsA301893 m ∧ m.primeFactors.card = k}.Finite := by
  rcases pA29 k with ⟨c, hc, M₀, hM0, hcp⟩
  set S := firstPrimes k; have hSp : ∀ p ∈ S, p.Prime := fun _ => pA12
  have hSc : S.card = k := pA13 k
  set L := ∑ p ∈ S, Real.log (p : ℝ); set D := (S.card.factorial : ℝ) * ∏ p ∈ S, Real.log p
  set T := max L ((2 : ℝ) ^ k / D / c)
  refine (Set.finite_lt_nat (max M₀ (⌊Real.exp T⌋₊ + 1))).subset fun m ⟨hi, hω⟩ => ?_
  change m < _; by_contra hge
  have hm1 : max M₀ (⌊Real.exp T⌋₊ + 1) ≤ m := by omega
  have hm0 := le_trans (le_max_left _ _) hm1
  have hTl := pA31 (le_trans (le_max_right _ _) hm1)
  have hlp : 0 < Real.log (m : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (lt_of_lt_of_le one_lt_two (le_trans hM0 hm0)))
  have h1 : regularCount m ≤ smoothCount S m := by
    rw [pA3 hi.1]
    simpa only [hω] using pA14 m.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) m
  have hrm : regularDivisorRatio m ≤ (2 : ℝ) ^ k / D * (Real.log m) ^ k :=
    le_trans (le_trans (pA30 m) (Nat.cast_le.mpr h1))
      (by simpa only [D, hSc] using pA32 S hSp hi.1 (lt_of_le_of_lt (le_max_left _ _) hTl).le)
  rcases hcp m hm0 with ⟨n, hn1, hnm, hcn⟩; rw [pow_succ'] at hcn
  have := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hTl))
    (pow_pos hlp k)
  linarith [((pA1 m).mp hi).2 n hn1 hnm]

private theorem pA34 {X : ℕ} (hX : 1 ≤ X) : ∃ m ∈ Icc 1 X, IsA301893 m ∧
    ∀ k ∈ Icc 1 X, regularDivisorRatio k ≤ regularDivisorRatio m := by
  rcases exists_max_image (Icc 1 X) regularDivisorRatio ⟨1, mem_Icc.mpr ⟨le_rfl, hX⟩⟩
    with ⟨b, hb, hmx⟩
  let M := (Icc 1 X).filter fun m => regularDivisorRatio b ≤ regularDivisorRatio m
  rcases mem_filter.mp (min'_mem M ⟨b, mem_filter.mpr ⟨hb, le_rfl⟩⟩) with ⟨hmI, hbm⟩
  refine ⟨_, hmI, (pA1 _).mpr ⟨(mem_Icc.mp hmI).1, fun k h1 hk => lt_of_lt_of_le
    (lt_of_not_ge fun h => not_lt_of_ge (min'_le M k (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h1, le_trans hk.le (mem_Icc.mp hmI).2⟩, h⟩)) hk) hbm⟩,
    fun k hk => le_trans (hmx k hk) hbm⟩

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
      atTop atTop) := by
  refine ⟨pA25, pA33, fun hf => ?_, fun K => ?_, fun k => ?_⟩
  · set B := hf.toFinset.sup id + 1
    rcases exists_max_image (Icc 1 B) regularDivisorRatio ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      with ⟨b, _, hbm⟩
    rcases pA29 0 with ⟨c, hc, M₀, _, hcp⟩
    set T := regularDivisorRatio b / c; set X := max (max M₀ (B + 1)) (⌊Real.exp T⌋₊ + 1)
    rcases hcp X (le_trans (le_max_left _ _) (le_max_left _ _)) with ⟨n, hn1, hnX, hcn⟩
    rcases pA34 (X := X) (by omega) with ⟨m, _, hi, hmx⟩
    simp only [zero_add, pow_one] at hcn
    linarith [(div_lt_iff₀ hc).mp (pA31 (T := T) (m := X) (le_max_right _ _)),
      hbm m (mem_Icc.mpr ⟨hi.1, Nat.le_succ_of_le (le_sup (f := id) (hf.mem_toFinset.mpr hi))⟩),
      hmx n (mem_Icc.mpr ⟨hn1, hnX.le⟩)]
  · have hf := (finite_toSet (range K)).biUnion fun k _ => pA33 k
    refine ⟨hf.toFinset.sup id + 1, fun m hm hi => ?_⟩; by_contra hlt
    have : m ≤ hf.toFinset.sup id := le_sup (f := id) (hf.mem_toFinset.mpr
      (Set.mem_iUnion₂.mpr ⟨_, mem_range.mpr (by omega), hi, rfl⟩)); omega
  · rcases pA29 k with ⟨c, hc, M₀, hM0, hcp⟩
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop M₀] with X hX
    rcases hcp X hX with ⟨n, hn1, hnX, hcn⟩
    rw [le_div_iff₀ (pow_pos (Real.log_pos (Nat.one_lt_cast.mpr
      (lt_of_lt_of_le one_lt_two (le_trans hM0 hX)))) k)]
    change c * Real.log (X : ℝ) * (Real.log X) ^ k ≤ _; rw [mul_assoc, ← pow_succ']
    exact le_trans hcn (le_csSup ((Set.finite_Icc 1 X).image regularDivisorRatio).bddAbove
      ⟨n, ⟨hn1, hnX.le⟩, rfl⟩)

private def pA35 (g : ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ | _ + 1, 0 => 0
  | f + 1, x => g x + pA35 g p f (x / p)

private def pA36 (f : ℕ) : List ℕ → ℕ → ℕ
  | [], 0 => 0
  | [], _ + 1 => 1
  | [2], x => pA35 (fun _ => 1) 2 f x
  | p :: ps, x => pA35 (pA36 f ps) p f x

private def pA37 (ps : List ℕ) : Prop := ps.Pairwise (· > ·) ∧ ∀ p ∈ ps, p.Prime

private theorem pA38 {S : Finset ℕ} {p : ℕ} (hS : ∀ r ∈ S, r.Prime) (hp : p.Prime)
    (hpS : p ∉ S) (g : ℕ → ℕ) : ∀ f x, (∀ y, 1 ≤ y → y ≤ x → smoothCount S y = g y) →
      x < 2 ^ f → smoothCount (insert p S) x = pA35 g p f x
  | 0, x, _, hx => by rw [show x = 0 by simp only [pow_zero] at hx; omega, pA4]; rfl
  | _ + 1, 0, _, _ => pA4 _
  | f + 1, n + 1, hg, hx => by
    have lt : (n + 1) / p < 2 ^ f := by
      have : (n + 1) / p ≤ (n + 1) / 2 := Nat.div_le_div_left hp.two_le (by norm_num)
      rw [pow_succ'] at hx; omega
    rw [pA8 _ (fun r hr => (mem_insert.mp hr).elim (· ▸ hp) (hS r)) (mem_insert_self p S),
      erase_insert hpS, hg _ (by omega) le_rfl, pA38 hS hp hpS g f _
        (fun y h1 hy => hg y h1 (le_trans hy (Nat.div_le_self _ _))) lt]; rfl

private theorem pA39 (f : ℕ) : ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, p.Prime) → ∀ x < 2 ^ f,
    smoothCount ps.toFinset x = pA36 f ps x
  | [], _, _, 0, _ => pA4 ∅
  | [], _, _, _ + 1, _ => pA5 (by omega)
  | p :: ps, nd, pr, x, hx => by
    rcases List.nodup_cons.mp nd with ⟨np, nd'⟩
    have hp := pr p List.mem_cons_self
    have hps : ∀ r ∈ ps, r.Prime := fun r hr => pr r (List.mem_cons_of_mem p hr)
    by_cases h2 : p = 2 ∧ ps = []
    · rcases h2 with ⟨rfl, rfl⟩
      exact pA38 (by simp) hp (notMem_empty 2) _ f x (fun _ h1 _ => pA5 h1) hx
    · rw [List.toFinset_cons, pA38 (fun r hr => hps r (List.mem_toFinset.mp hr)) hp
        (np ∘ List.mem_toFinset.mp) (pA36 f ps) f x
        (fun y _ hy => pA39 f ps nd' hps y (lt_of_le_of_lt hy hx)) hx]
      rcases ps with _ | ⟨_, _⟩
      · rcases p with _ | _ | _ | _ <;> [rfl; rfl; exact absurd ⟨rfl, rfl⟩ h2; rfl]
      · simp [pA36]

private def pA40 : List ℕ → Bool
  | [] => true
  | p :: ps => ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 173] : List ℕ).contains p &&
      ps.all (Nat.blt · p) && pA40 ps

private theorem pA41 : ∀ {ps : List ℕ}, pA40 ps = true → pA37 ps
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | _ :: _, h => by
    simp only [pA40, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false, Nat.blt_eq] at h
    rcases pA41 h.2 with ⟨pw, pr⟩
    exact ⟨List.pairwise_cons.mpr ⟨h.1.2, pw⟩, fun q hq => (List.mem_cons.mp hq).elim
      (· ▸ by rcases h.1.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> norm_num) (pr q)⟩

private def pA42 : List ℕ → List ℕ → ℕ × ℕ
  | [], _ => (1, 1)
  | p :: qs, es =>
    (p ^ (es.headD 0 + 1) * (pA42 qs es.tail).1, (es.headD 0 + 2) * (pA42 qs es.tail).2)

private theorem pA43 (ps es : List ℕ) (f m r d : ℕ)
    (h : (pA40 ps && Nat.beq (pA42 ps es).1 m && Nat.beq (pA42 ps es).2 d &&
      Nat.blt m (2 ^ f) && Nat.beq (pA36 f ps m) r) = true) :
    regularCount m = r ∧ m.divisors.card = d := by
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  rcases h with ⟨⟨⟨⟨hb, rfl⟩, rfl⟩, hf⟩, hr⟩
  have ok := pA41 hb; have nd := ok.1.imp ne_of_gt
  have aux : ∀ qs ks : List ℕ, qs.Nodup → (∀ p ∈ qs, p.Prime) → 0 < (pA42 qs ks).1 ∧
      (pA42 qs ks).1.primeFactors = qs.toFinset ∧
      (pA42 qs ks).1.divisors.card = (pA42 qs ks).2 := fun qs => by
    induction qs with
    | nil => simp [pA42]
    | cons p qs ih =>
      intro ks hq pr; rcases List.nodup_cons.mp hq with ⟨np, hq'⟩
      have hp := pr p List.mem_cons_self; set e := ks.headD 0
      rcases ih ks.tail hq' (fun q h => pr q (List.mem_cons_of_mem p h)) with ⟨pos, pf, dc⟩
      have pe0 : p ^ (e + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
      have pn : p ∉ qs.toFinset := np ∘ List.mem_toFinset.mp
      have pf' : (p ^ (e + 1) * (pA42 qs ks.tail).1).primeFactors = insert p qs.toFinset := by
        rw [Nat.primeFactors_mul pe0 pos.ne', Nat.primeFactors_pow p e.succ_ne_zero,
          hp.primeFactors, pf, singleton_union]
      dsimp only [pA42]
      refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero pe0) pos, by rw [List.toFinset_cons]; exact pf', ?_⟩
      rw [pA15 (mul_ne_zero pe0 pos.ne'), pf', prod_insert pn, ← dc, pA15 pos.ne', pf]
      have z : (pA42 qs ks.tail).1.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ pf ▸ pn)
      simp only [Nat.factorization_mul pe0 pos.ne', Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization, Finsupp.single_eq_same,
        mul_one, z, add_zero]
      exact congr_arg _ (prod_congr rfl fun q hq => by
        rw [Finsupp.single_eq_of_ne fun h : q = p => pn (h ▸ hq), mul_zero, zero_add])
  rcases aux ps es nd ok.2 with ⟨pos, pf, dc⟩
  exact ⟨by rw [pA3 pos, pf, pA39 f ps nd ok.2 _ hf, hr], dc⟩

private theorem pA44 : primorial 0 = 1 ∧ primorial 1 = 2 ∧ primorial 2 = 6 ∧
    primorial 3 = 30 ∧ primorial 4 = 210 ∧ primorial 5 = 2310 ∧ primorial 6 = 30030 := by
  have c : ∀ p i, Nat.count Nat.Prime p = i → p.Prime → primorial (i + 1) = primorial i * p :=
    fun _ _ h hp => by rw [primorial, prod_range_succ, ← h, Nat.nth_count hp]; rfl
  have c0 : Nat.count Nat.Prime 2 = 0 := by norm_num [Nat.count_succ]
  have c1 : Nat.count Nat.Prime 3 = 1 := by norm_num [Nat.count_succ, c0]
  have c2 : Nat.count Nat.Prime 5 = 2 := by norm_num [Nat.count_succ, c1]
  have c3 : Nat.count Nat.Prime 7 = 3 := by norm_num [Nat.count_succ, c2]
  have c4 : Nat.count Nat.Prime 11 = 4 := by norm_num [Nat.count_succ, c3]
  have c5 : Nat.count Nat.Prime 13 = 5 := by norm_num [Nat.count_succ, c4]
  simp only [c 2 0 c0 (by norm_num), c 3 1 c1 (by norm_num), c 5 2 c2 (by norm_num),
    c 7 3 c3 (by norm_num), c 11 4 c4 (by norm_num), c 13 5 c5 (by norm_num)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pA45 {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k.primeFactors.card) :
    primorial i ≤ k := by
  have aux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → ∀ m ≤ T.card, primorial m ≤ ∏ p ∈ T, p := by
    intro T hT m; induction m generalizing T with
    | zero => intro _; exact one_le_prod' fun p hp => (hT p hp).pos
    | succ m ih =>
      intro hm; have ne : T.Nonempty := card_pos.mp (by omega); have rT := max'_mem T ne
      have hc : m ≤ Nat.count Nat.Prime (T.max' ne) := by
        rw [Nat.count_eq_card_filter_range]; have := card_erase_of_mem rT
        exact le_trans (by omega) (card_le_card fun u hu => mem_filter.mpr ⟨mem_range.mpr
          (lt_of_le_of_ne (le_max' T u (mem_of_mem_erase hu)) (mem_erase.mp hu).1),
          hT u (mem_of_mem_erase hu)⟩)
      rw [primorial, prod_range_succ, ← mul_prod_erase T (fun x => x) rT, mul_comm (T.max' ne)]
      exact Nat.mul_le_mul (ih _ (fun u hu => hT u (mem_of_mem_erase hu))
        (by rw [card_erase_of_mem rT]; omega)) (le_trans
          ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hc)
          (Nat.nth_count (hT _ rT)).le)
  refine le_trans (aux _ (fun _ => Nat.prime_of_mem_primeFactors) i hi) ?_
  conv_rhs => rw [← pA10 (k := k) (by omega) Subset.rfl]
  exact prod_le_prod' fun p hp => Nat.le_self_pow (Nat.pos_iff_ne_zero.mp
    (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
      (Nat.dvd_of_mem_primeFactors hp))) p

private theorem pA46 {q : ℕ} (hq : q.Prime) : 2 ≤ q ∧ q ≠ 4 ∧ q ≠ 6 ∧ q ≠ 8 ∧ q ≠ 9 ∧
    q ≠ 10 ∧ q ≠ 12 ∧ q ≠ 14 ∧ q ≠ 15 ∧ q ≠ 16 ∧ q ≠ 18 := by
  have n : ∀ c : ℕ, ¬ c.Prime → q ≠ c := fun _ hc e => hc (e ▸ hq)
  exact ⟨hq.two_le, n 4 (by norm_num), n 6 (by norm_num), n 8 (by norm_num), n 9 (by norm_num),
    n 10 (by norm_num), n 12 (by norm_num), n 14 (by norm_num), n 15 (by norm_num),
    n 16 (by norm_num), n 18 (by norm_num)⟩

private def pA47 : List ℕ → List ℕ → Prop
  | [], [] => True
  | a :: as, b :: bs => a ≤ b ∧ pA47 as bs
  | _, _ => False

private theorem pA48 {ss ts : List ℕ} (hs : pA37 ss) (ht : pA37 ts)
    (hle : pA47 ts ss) (x : ℕ) : smoothCount ss.toFinset x ≤ smoothCount ts.toFinset x := by
  have aux : ∀ a b : List ℕ, a.Nodup → b.Nodup → pA47 b a → ∃ f : ℕ → ℕ,
      Set.InjOn f a.toFinset ∧ ∀ p ∈ a.toFinset, f p ∈ b.toFinset ∧ f p ≤ p := fun a => by
    induction a with
    | nil => intro _ _ _ _; exact ⟨id, by simp, by simp⟩
    | cons v as ih =>
      intro b ha hb h; rcases b with _ | ⟨u, bs⟩; · exact h.elim
      rcases ih bs (List.nodup_cons.mp ha).2 (List.nodup_cons.mp hb).2 h.2 with ⟨f, fi, ff⟩
      have ub : u ∉ bs.toFinset := (List.nodup_cons.mp hb).1 ∘ List.mem_toFinset.mp
      refine ⟨fun p => if p = v then u else f p, fun p₁ h₁ p₂ h₂ e => ?_, fun p hp => ?_⟩
      · simp only [mem_coe, List.toFinset_cons, mem_insert] at h₁ h₂; dsimp only at e
        split_ifs at e with e1 e2 e2
        · rw [e1, e2]
        · exact absurd (e ▸ (ff _ (h₂.resolve_left e2)).1) ub
        · exact absurd (e.symm ▸ (ff _ (h₁.resolve_left e1)).1) ub
        · exact fi (h₁.resolve_left e1) (h₂.resolve_left e2) e
      · simp only [List.toFinset_cons, mem_insert] at hp ⊢; split_ifs with ep
        · exact ⟨Or.inl rfl, ep ▸ h.1⟩
        · exact ⟨Or.inr (ff p (hp.resolve_left ep)).1, (ff p (hp.resolve_left ep)).2⟩
  rcases aux ss ts (hs.1.imp ne_of_gt) (ht.1.imp ne_of_gt) hle with ⟨f, fi, ff⟩
  exact pA11 (fun _ h => hs.2 _ (List.mem_toFinset.mp h))
    (fun _ h => ht.2 _ (List.mem_toFinset.mp h)) f fi ff x

private theorem pA49 {k : ℕ} : ∀ {n}, k.primeFactors.card = n →
    ∃ ps : List ℕ, ps.length = n ∧ pA37 ps ∧ k.primeFactors = ps.toFinset := by
  suffices ∀ (S : Finset ℕ) (m : ℕ), (∀ p ∈ S, p.Prime) → S.card = m →
      ∃ ps : List ℕ, ps.length = m ∧ pA37 ps ∧ S = ps.toFinset from
    fun {n} h => this _ n (fun _ => Nat.prime_of_mem_primeFactors) h
  intro S m; induction m generalizing S with
  | zero => intro _ h; exact ⟨[], rfl, ⟨List.Pairwise.nil, by simp⟩, by simp [card_eq_zero.mp h]⟩
  | succ m ih =>
    intro hS hm; have ne : S.Nonempty := card_pos.mp (by omega); have hq := max'_mem S ne
    rcases ih (S.erase (S.max' ne)) (fun p hp => hS p (mem_of_mem_erase hp))
      (by rw [card_erase_of_mem hq]; omega) with ⟨ps, hl, ⟨pw, pp⟩, se⟩
    refine ⟨S.max' ne :: ps, by simp [hl], ⟨List.pairwise_cons.mpr ⟨fun p hp => ?_, pw⟩,
      fun p hp => (List.mem_cons.mp hp).elim (· ▸ hS _ hq) (pp p)⟩,
      by rw [List.toFinset_cons, ← se, insert_erase hq]⟩
    have pe : p ∈ S.erase (S.max' ne) := se ▸ List.mem_toFinset.mpr hp
    exact lt_of_le_of_ne (le_max' S p (mem_of_mem_erase pe)) (mem_erase.mp pe).1

private theorem pA50 : ∀ {ps : List ℕ}, ps.Nodup → ∏ p ∈ ps.toFinset, p = ps.prod
  | [], _ => rfl
  | _ :: _, h => by
    rcases List.nodup_cons.mp h with ⟨np, nd⟩
    rw [List.toFinset_cons, prod_insert (np ∘ List.mem_toFinset.mp), pA50 nd, List.prod_cons]

private theorem pA51 {k : ℕ} (hs : Squarefree k) {ps : List ℕ} (hok : pA37 ps)
    (he : k.primeFactors = ps.toFinset) : k = ps.prod := by
  rw [← pA10 hs.ne_zero he.le,
    prod_congr rfl fun p hp => by rw [pA17 hs (he ▸ hp), pow_one],
    pA50 (hok.1.imp ne_of_gt)]

private theorem pA52 {k : ℕ} (hk : 1 ≤ k) {ps : List ℕ} (hps : pA37 ps)
    (hpf : k.primeFactors = ps.toFinset) (ts : List ℕ) (hle : pA47 ts ps) (f : ℕ) {u : ℕ}
    (hku : k ≤ u) (hb : (pA40 ts && Nat.blt u (2 ^ f)) = true) :
    regularCount k ≤ pA36 f ts u := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at hb; have ht := pA41 hb.1
  rw [pA3 hk, hpf, ← pA39 f ts (ht.1.imp ne_of_gt) ht.2 u hb.2]
  exact le_trans (pA48 hps ht hle k) (pA7 _ hku)

private theorem pA53 {k q : ℕ} {ps : List ℕ} (hs : Squarefree k) (hps : pA37 (q :: ps))
    (hpf : k.primeFactors = (q :: ps).toFinset) (q₀ : ℕ) (ts : List ℕ)
    (hle : pA47 (q₀ :: ts) (q :: ps)) (f w : ℕ) {u : ℕ} (hku : k ≤ u) (hbw : ps.prod ≤ w)
    (hb : (pA40 (q₀ :: ts) && Nat.blt u (2 ^ f) && Nat.blt w (2 ^ f)) = true) :
    regularCount k ≤ pA36 f ts u + pA36 f (q₀ :: ts) w := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at hb; have ht0 := pA41 hb.1.1
  have ht : pA37 ts :=
    ⟨(List.pairwise_cons.mp ht0.1).2, fun _ h => ht0.2 _ (List.mem_cons_of_mem _ h)⟩
  have hp' : pA37 ps :=
    ⟨(List.pairwise_cons.mp hps.1).2, fun _ h => hps.2 _ (List.mem_cons_of_mem _ h)⟩
  have nd := hps.1.imp ne_of_gt
  rw [pA3 (Nat.pos_of_ne_zero hs.ne_zero), hpf, List.toFinset_cons, pA8 _
    (fun p hp => hps.2 p (List.mem_toFinset.mp (by rwa [List.toFinset_cons])))
    (mem_insert_self q _), erase_insert ((List.nodup_cons.mp nd).1 ∘ List.mem_toFinset.mp),
    show k / q = ps.prod from by
      rw [pA51 hs hps hpf, List.prod_cons,
        Nat.mul_div_cancel_left _ (hps.2 q List.mem_cons_self).pos], ← List.toFinset_cons,
    ← pA39 f ts (ht.1.imp ne_of_gt) ht.2 u hb.1.2,
    ← pA39 f _ (ht0.1.imp ne_of_gt) ht0.2 w hb.2]
  exact Nat.add_le_add (le_trans (pA48 hp' ht hle.2 k) (pA7 _ hku))
    (le_trans (pA48 hps ht0 hle ps.prod) (pA7 _ hbw))

private theorem pA54 {k : ℕ} (hk : 1 ≤ k) (hns : ¬ Squarefree k) :
    3 * 2 ^ (k.primeFactors.card - 1) ≤ k.divisors.card ∧
    ((k.divisors.card = 3 * 2 ^ (k.primeFactors.card - 1) ∧
        ∃ p ∈ k.primeFactors, k = (∏ r ∈ k.primeFactors, r) * p) ∨
      (2 ^ (k.primeFactors.card + 1) ≤ k.divisors.card ∧ 4 * ∏ r ∈ k.primeFactors, r ≤ k)) := by
  have hk0 : k ≠ 0 := by omega
  set S := k.primeFactors; set a := fun r => k.factorization r - 1
  have h1 : ∀ r ∈ S, 1 ≤ k.factorization r := fun r hr =>
    ((Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization hk0).mp
      (Nat.dvd_of_mem_primeFactors hr)
  set R := ∏ r ∈ S, r; set Q := ∏ r ∈ S, r ^ a r
  have hkRQ : k = R * Q := by
    rw [← prod_mul_distrib, prod_congr rfl fun r hr => by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (h1 r hr)], pA10 hk0 Subset.rfl]
  have hQa : ∀ r ∈ S, Q.factorization r = a r := fun r hr => by
    rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero,
      sum_apply', sum_eq_single r (fun q hq ne => ?_) fun h => absurd hr h]
    · simp [(Nat.prime_of_mem_primeFactors hr).factorization]
    · rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
      exact Finsupp.single_eq_of_ne ne.symm
  have hQ0 : Q ≠ 0 := fun h => hk0 (by simp [hkRQ, h])
  have hQ2 : 2 ≤ Q := by
    suffices Q ≠ 1 by omega
    intro h; refine hns (pA26 fun p hp hd => ?_)
    have := (hp.pow_dvd_iff_le_factorization hk0).mp (sq p ▸ hd)
    have := hQa p (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_left p p) hd, hk0⟩)
    simp [h, a] at this; omega
  have hp := Nat.minFac_prime (n := Q) (by omega); have pd := Nat.minFac_dvd Q
  set p := Q.minFac
  have pS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, hkRQ ▸ dvd_mul_of_dvd_right pd R, hk0⟩
  have ce := card_erase_of_mem pS; have sc1 : 1 ≤ S.card := card_pos.mpr ⟨p, pS⟩
  have pa : 1 ≤ a p := hQa p pS ▸ (hp.dvd_iff_one_le_factorization hQ0).mp pd
  have dc : k.divisors.card = (a p + 2) * ∏ r ∈ S.erase p, (a r + 2) := by
    rw [pA15 hk0, prod_congr rfl fun r hr =>
      show k.factorization r + 1 = a r + 2 by have := h1 r hr; dsimp only [a]; omega,
      ← mul_prod_erase S _ pS]
  have pg : ∀ T : Finset ℕ, 2 ^ T.card ≤ ∏ r ∈ T, (a r + 2) := fun T => by
    rw [← prod_const]; exact prod_le_prod' fun _ _ => by omega
  have pge : 2 ^ (S.card - 1) ≤ ∏ r ∈ S.erase p, (a r + 2) := ce ▸ pg _
  refine ⟨dc ▸ Nat.mul_le_mul (by omega) pge, ?_⟩
  by_cases hQp : Q.Prime
  · have ep : p = Q := (Nat.prime_dvd_prime_iff_eq hp hQp).mp pd
    refine Or.inl ⟨?_, Q, ep ▸ pS, hkRQ⟩
    rw [dc, ← hQa p pS, ep, hQp.factorization_self, prod_congr rfl fun r hr => by
      rw [← hQa r (mem_of_mem_erase hr), hQp.factorization,
        Finsupp.single_eq_of_ne (mem_erase.mp hr).1], prod_const, ← ep, ce]
  · rcases pd with ⟨U, hU⟩
    have hU2 : 2 ≤ U := by
      have : U ≠ 1 := fun h => hQp (by simpa [hU, h] using hp)
      have : U ≠ 0 := fun h => hQ0 (by simp [hU, h]); omega
    refine Or.inr ⟨?_, by
      rw [hkRQ, mul_comm R, hU]; exact Nat.mul_le_mul_right R (Nat.mul_le_mul hp.two_le hU2)⟩
    have hq := Nat.minFac_prime (n := U) (by omega); have qd := Nat.minFac_dvd U
    by_cases eq : U.minFac = p
    · have : 2 ≤ a p := hQa p pS ▸ (hp.pow_dvd_iff_le_factorization hQ0).mp
        (by rw [sq, hU]; exact mul_dvd_mul_left p (eq ▸ qd))
      rw [show S.card + 1 = 2 + (S.card - 1) by omega, pow_add, dc]
      exact Nat.mul_le_mul (by omega) pge
    · have qQ : U.minFac ∣ Q := hU ▸ dvd_mul_of_dvd_right qd p
      have qe : U.minFac ∈ S.erase p :=
        mem_erase.mpr ⟨eq, Nat.mem_primeFactors.mpr ⟨hq, hkRQ ▸ dvd_mul_of_dvd_right qQ R, hk0⟩⟩
      have : 1 ≤ a U.minFac :=
        hQa _ (mem_of_mem_erase qe) ▸ (hq.dvd_iff_one_le_factorization hQ0).mp qQ
      have : 2 ≤ S.card := by have := card_pos.mpr ⟨_, qe⟩; omega
      have h2 := card_erase_of_mem qe ▸ pg ((S.erase p).erase U.minFac)
      rw [ce, show S.card - 1 - 1 = S.card - 2 by omega] at h2
      rw [show S.card + 1 = 3 + (S.card - 2) by omega, pow_add, dc, ← mul_prod_erase _ _ qe]
      have := Nat.mul_le_mul (show 3 ≤ a p + 2 by omega)
        (Nat.mul_le_mul (show 3 ≤ a U.minFac + 2 by omega) h2); omega

private theorem pA55 {a b : ℕ} {r : List ℕ} (h : List.Pairwise (· > ·) (a :: b :: r)) :
    b < a ∧ List.Pairwise (· > ·) (b :: r) :=
  ⟨(List.pairwise_cons.mp h).1 b List.mem_cons_self, (List.pairwise_cons.mp h).2⟩

private theorem pA56 {k : ℕ} (h : k.primeFactors.card = 2) :
    ∃ a b, a < b ∧ pA37 [b, a] ∧ k.primeFactors = ([b, a] : List ℕ).toFinset := by
  rcases pA49 h with ⟨_ | ⟨b, _ | ⟨a, _ | _⟩⟩, l, ok, pf⟩ <;> simp at l
  exact ⟨a, b, (pA55 ok.1).1, ok, pf⟩

private theorem pA57 {k : ℕ} (h : k.primeFactors.card = 3) : ∃ a b c,
    a < b ∧ b < c ∧ pA37 [c, b, a] ∧ k.primeFactors = ([c, b, a] : List ℕ).toFinset := by
  rcases pA49 h with ⟨_ | ⟨c, _ | ⟨b, _ | ⟨a, _ | _⟩⟩⟩, l, ok, pf⟩ <;> simp at l
  exact ⟨a, b, c, (pA55 (pA55 ok.1).2).1, (pA55 ok.1).1, ok, pf⟩

private theorem pA58 {k : ℕ} (h : k.primeFactors.card = 4) : ∃ a b c d, a < b ∧ b < c ∧
    c < d ∧ pA37 [d, c, b, a] ∧ k.primeFactors = ([d, c, b, a] : List ℕ).toFinset := by
  rcases pA49 h with ⟨_ | ⟨d, _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | _⟩⟩⟩⟩, l, ok, pf⟩ <;> simp at l
  rcases pA55 ok.1 with ⟨h1, w⟩; rcases pA55 w with ⟨h2, w⟩
  exact ⟨a, b, c, d, (pA55 w).1, h2, h1, ok, pf⟩

private theorem pA59 {k : ℕ} (h : k.primeFactors.card = 5) : ∃ a b c d e,
    a < b ∧ b < c ∧ c < d ∧ d < e ∧ pA37 [e, d, c, b, a] ∧
      k.primeFactors = ([e, d, c, b, a] : List ℕ).toFinset := by
  rcases pA49 h with
    ⟨_ | ⟨e, _ | ⟨d, _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | _⟩⟩⟩⟩⟩, l, ok, pf⟩ <;> simp at l
  rcases pA55 ok.1 with ⟨h1, w⟩; rcases pA55 w with ⟨h2, w⟩; rcases pA55 w with ⟨h3, w⟩
  exact ⟨a, b, c, d, e, (pA55 w).1, h3, h2, h1, ok, pf⟩

private theorem pA60 {r d r₀ d₀ b c : ℕ} (hr : r ≤ b) (hd : c ≤ d) (h : b * d₀ < r₀ * c) :
    r * d₀ < r₀ * d :=
  lt_of_le_of_lt (Nat.mul_le_mul_right d₀ hr) (lt_of_lt_of_le h (Nat.mul_le_mul_left r₀ hd))

private def pA61 (f u r₀ d₀ b₂ : ℕ) : Bool :=
  Nat.blt u (2 ^ f) && Nat.blt b₂ (2 ^ f) && Nat.blt 35 (2 ^ f) &&
  Nat.ble (u + 1) ((b₂ + 1) * (b₂ + 1)) && Nat.blt d₀ r₀ &&
  Nat.blt ((pA36 f [2] u + pA36 f [3, 2] b₂) * d₀) (r₀ * 4) &&
  Nat.blt (pA36 f [3, 2] u * d₀) (r₀ * 6) &&
  Nat.blt ((pA36 f [3, 2] u + pA36 f [5, 3, 2] 6) * d₀) (r₀ * 8) &&
  Nat.blt ((pA36 f [5, 2] u + pA36 f [7, 5, 2] 15) * d₀) (r₀ * 8) &&
  Nat.blt ((pA36 f [7, 2] u + pA36 f [11, 7, 2] 35) * d₀) (r₀ * 8) &&
  Nat.blt (pA36 f [13, 11, 2] u * d₀) (r₀ * 8) && Nat.blt (41 * d₀) (r₀ * 12) &&
  Nat.blt (pA36 f [7, 3, 2] u * d₀) (r₀ * 12) && Nat.blt (pA36 f [5, 3, 2] u * d₀) (r₀ * 16)

private theorem pA62 {k r₀ d₀ : ℕ} (f u b₂ : ℕ) (hk1 : 1 ≤ k) (hku : k ≤ u)
    (hω : k.primeFactors.card ≤ 3) (hc : pA61 f u r₀ d₀ b₂ = true) :
    regularCount k * d₀ < r₀ * k.divisors.card := by
  simp only [pA61, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
  rcases hc with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fu, fb⟩, f35⟩, sq⟩, c0⟩, c1⟩, c2⟩, e3a⟩, e3b⟩, e3c⟩, e3d⟩, c4⟩, c5⟩, c6⟩
  rcases (show k.primeFactors.card ≤ 1 ∨ k.primeFactors.card = 2 ∨
    k.primeFactors.card = 3 by omega) with h | h | h
  · have e := (pA16 hk1).2.mpr h; unfold divisorCount at e
    rw [e, mul_comm _ d₀]; exact (Nat.mul_lt_mul_right (pA0 hk1)).mpr c0
  · rcases pA56 h with ⟨p₁, p₂, _, ok, pf⟩; have g1 := pA46 (ok.2 p₁ (by simp))
    by_cases sf : Squarefree k
    · have p1b : p₁ ≤ b₂ := by
        by_contra; have := pA51 sf ok pf
        simp only [List.prod_cons, List.prod_nil, mul_one] at this
        have := Nat.mul_le_mul (show b₂ + 1 ≤ p₂ by omega) (show b₂ + 1 ≤ p₁ by omega); omega
      exact pA60 (pA53 sf ok pf 3 [2] ⟨by omega, g1.1, trivial⟩ f b₂ hku
        (by simpa using p1b) (by simp [pA40, fu, fb])) (by rw [pA18 sf, h]; norm_num) c1
    · exact pA60 (pA52 hk1 ok pf [3, 2] ⟨by omega, g1.1, trivial⟩ f hku
        (by simp [pA40, fu])) (by have := (pA54 hk1 sf).1; rw [h] at this; omega) c2
  · rcases pA57 h with ⟨p₁, p₂, p₃, _, _, ok, pf⟩
    have g1 := pA46 (ok.2 p₁ (by simp)); have g2 := pA46 (ok.2 p₂ (by simp))
    have g3 := pA46 (ok.2 p₃ (by simp))
    have fl : ∀ a b, a ≤ p₃ → b ≤ p₂ → pA47 [a, b, 2] [p₃, p₂, p₁] :=
      fun _ _ u v => ⟨u, v, g1.1, trivial⟩
    by_cases sf : Squarefree k
    · have hd : 8 ≤ k.divisors.card := by rw [pA18 sf, h]; norm_num
      by_cases e : p₂ = 3
      · exact pA60 (pA53 sf ok pf 5 [3, 2] (fl 5 3 (by omega) (by omega)) f 6 hku
          (by simp [e, show p₁ = 2 by omega]) (by simp [pA40, fu]; omega)) hd e3a
      · by_cases e5 : p₂ = 5
        · exact pA60 (pA53 sf ok pf 7 [5, 2] (fl 7 5 (by omega) (by omega)) f 15 hku
            (by simp [e5]; omega) (by simp [pA40, fu]; omega)) hd e3b
        · by_cases e7 : p₂ = 7
          · exact pA60 (pA53 sf ok pf 11 [7, 2] (fl 11 7 (by omega) (by omega)) f 35 hku
              (by simp [e7]; omega) (by simp [pA40, fu, f35])) hd e3c
          · exact pA60 (pA52 hk1 ok pf [13, 11, 2] (fl 13 11 (by omega) (by omega)) f hku
              (by simp [pA40, fu])) hd e3d
    · rcases (pA54 hk1 sf).2 with ⟨hd, p, pk, ke⟩ | ⟨hd, _⟩ <;> rw [h] at hd
      · by_cases p35 : p₃ = 5
        · have kl : k ≤ 150 := by
            have e : p₁ = 2 ∧ p₂ = 3 := by omega
            have m := List.mem_toFinset.mp (pf ▸ pk); rw [ke, pf, pA50 (ok.1.imp ne_of_gt)]
            simp only [List.mem_cons, List.not_mem_nil, or_false, List.prod_cons, List.prod_nil,
              p35, e.1, e.2] at m ⊢; omega
          exact pA60 (pA52 hk1 ok pf [5, 3, 2] (fl 5 3 (by omega) (by omega)) 8 kl rfl)
            hd.ge c4
        · exact pA60 (pA52 hk1 ok pf [7, 3, 2] (fl 7 3 (by omega) (by omega)) f hku
            (by simp [pA40, fu])) hd.ge c5
      · exact pA60 (pA52 hk1 ok pf [5, 3, 2] (fl 5 3 (by omega) (by omega)) f hku
          (by simp [pA40, fu])) hd c6

private def pA63 (f u r₀ d₀ : ℕ) : Bool :=
  Nat.blt u (2 ^ f) && Nat.blt 385 (2 ^ f) &&
  Nat.blt ((pA36 f [5, 3, 2] u + pA36 f [7, 5, 3, 2] 30) * d₀) (r₀ * 16) &&
  Nat.blt ((pA36 f [7, 3, 2] u + pA36 f [11, 7, 3, 2] 105) * d₀) (r₀ * 16) &&
  (Nat.blt ((pA36 f [11, 3, 2] u + pA36 f [13, 11, 3, 2] 385) * d₀) (r₀ * 16) ||
    Nat.blt (pA36 f [13, 11, 3, 2] u * d₀) (r₀ * 16)) &&
  Nat.blt (pA36 f [17, 13, 3, 2] u * d₀) (r₀ * 16) && Nat.blt (166 * d₀) (r₀ * 24) &&
  Nat.blt (pA36 f [11, 5, 3, 2] u * d₀) (r₀ * 24) &&
  Nat.blt (pA36 f [7, 5, 3, 2] u * d₀) (r₀ * 32)

private theorem pA64 {k r₀ d₀ : ℕ} (f u : ℕ) (hk1 : 1 ≤ k) (hku : k ≤ u)
    (hω : k.primeFactors.card = 4) (hc : pA63 f u r₀ d₀ = true) :
    regularCount k * d₀ < r₀ * k.divisors.card := by
  simp only [pA63, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨fu, f3⟩, ea⟩, eb⟩, ec⟩, ed⟩, c2⟩, c3⟩, c4⟩
  rcases pA58 hω with ⟨p₁, p₂, p₃, p₄, _, _, _, ok, pf⟩
  have g1 := pA46 (ok.2 p₁ (by simp)); have g2 := pA46 (ok.2 p₂ (by simp))
  have g3 := pA46 (ok.2 p₃ (by simp)); have g4 := pA46 (ok.2 p₄ (by simp))
  have fl : ∀ a b c, a ≤ p₄ → b ≤ p₃ → c ≤ p₂ → pA47 [a, b, c, 2] [p₄, p₃, p₂, p₁] :=
    fun _ _ _ u v w => ⟨u, v, w, g1.1, trivial⟩
  by_cases sf : Squarefree k
  · have hd : 16 ≤ k.divisors.card := by rw [pA18 sf, hω]; norm_num
    by_cases e5 : p₃ = 5
    · exact pA60 (pA53 sf ok pf 7 [5, 3, 2] (fl 7 5 3 (by omega) (by omega) (by omega))
        f 30 hku (by simp [e5, show p₁ = 2 by omega, show p₂ = 3 by omega])
        (by simp [pA40, fu]; omega)) hd ea
    · by_cases e7 : p₃ = 7
      · exact pA60 (pA53 sf ok pf 11 [7, 3, 2] (fl 11 7 3 (by omega) (by omega) (by omega))
          f 105 hku (by
            simp only [List.prod_cons, List.prod_nil, mul_one, e7]
            exact Nat.mul_le_mul_left 7 (Nat.mul_le_mul (show p₂ ≤ 5 by omega)
              (show p₁ ≤ 3 by omega))) (by simp [pA40, fu]; omega)) hd eb
      · by_cases e11 : p₃ = 11
        · have l := fl 13 11 3 (by omega) (by omega) (by omega)
          rcases ec with ec | ec
          · exact pA60 (pA53 sf ok pf 13 [11, 3, 2] l f 385 hku (by
              simp only [List.prod_cons, List.prod_nil, mul_one, e11]
              exact Nat.mul_le_mul_left 11 (Nat.mul_le_mul (show p₂ ≤ 7 by omega)
                (show p₁ ≤ 5 by omega))) (by simp [pA40, fu, f3])) hd ec
          · exact pA60 (pA52 hk1 ok pf [13, 11, 3, 2] l f hku (by simp [pA40, fu])) hd ec
        · exact pA60 (pA52 hk1 ok pf [17, 13, 3, 2]
            (fl 17 13 3 (by omega) (by omega) (by omega)) f hku (by simp [pA40, fu])) hd ed
  · have l7 := fl 7 5 3 (by omega) (by omega) (by omega)
    rcases (pA54 hk1 sf).2 with ⟨hd, p, pk, ke⟩ | ⟨hd, _⟩ <;> rw [hω] at hd
    · by_cases e7 : p₄ = 7
      · have kl : k ≤ 1470 := by
          have e : p₁ = 2 ∧ p₂ = 3 ∧ p₃ = 5 := by omega
          have m := List.mem_toFinset.mp (pf ▸ pk); rw [ke, pf, pA50 (ok.1.imp ne_of_gt)]
          simp only [List.mem_cons, List.not_mem_nil, or_false, List.prod_cons, List.prod_nil,
            e7, e.1, e.2.1, e.2.2] at m ⊢; omega
        exact pA60 (pA52 hk1 ok pf [7, 5, 3, 2] l7 11 kl rfl) hd.ge c2
      · exact pA60 (pA52 hk1 ok pf [11, 5, 3, 2]
          (fl 11 5 3 (by omega) (by omega) (by omega)) f hku (by simp [pA40, fu])) hd.ge c3
    · exact pA60 (pA52 hk1 ok pf [7, 5, 3, 2] l7 f hku (by simp [pA40, fu])) hd c4

private theorem pA65 :
    regularCount 2310 = 283 ∧ (2310 : ℕ).divisors.card = 32 ∧ IsA301893 2310 := by
  have hv := pA43 [11, 7, 5, 3, 2] [] 12 2310 283 32 rfl
  refine ⟨hv.1, hv.2, by norm_num, fun k hk1 hlt => ?_⟩; rw [hv.1, hv.2]
  have hω : k.primeFactors.card ≤ 4 := by
    by_contra; have := pA45 hk1 (show 5 ≤ _ by omega); rw [pA44.2.2.2.2.2.1] at this; omega
  rcases (show k.primeFactors.card ≤ 3 ∨ k.primeFactors.card = 4 by omega) with h | h
  · exact pA62 12 2309 48 hk1 (by omega) h rfl
  · exact pA64 12 2309 hk1 (by omega) h rfl

private theorem pA66 :
    regularCount 30030 = 1161 ∧ (30030 : ℕ).divisors.card = 64 ∧ IsA301893 30030 := by
  have hv := pA43 [13, 11, 7, 5, 3, 2] [] 15 30030 1161 64 rfl
  refine ⟨hv.1, hv.2, by norm_num, fun k hk1 hlt => ?_⟩
  rw [hv.1, hv.2]; have ku : k ≤ 30029 := by omega
  have h5 : k.primeFactors.card ≤ 5 := by
    by_contra; have := pA45 hk1 (show 6 ≤ _ by omega); rw [pA44.2.2.2.2.2.2] at this; omega
  rcases (show k.primeFactors.card ≤ 3 ∨ k.primeFactors.card = 4 ∨
    k.primeFactors.card = 5 by omega) with h | h | h
  · exact pA62 15 30029 174 hk1 ku h rfl
  · exact pA64 15 30029 hk1 ku h rfl
  · rcases pA59 h with ⟨p₁, p₂, p₃, p₄, p₅, _, _, _, _, ok, pf⟩
    have g1 := pA46 (ok.2 p₁ (by simp)); have g2 := pA46 (ok.2 p₂ (by simp))
    have g3 := pA46 (ok.2 p₃ (by simp)); have g4 := pA46 (ok.2 p₄ (by simp))
    have g5 := pA46 (ok.2 p₅ (by simp))
    by_cases sf : Squarefree k
    · have hd : 32 ≤ k.divisors.card := by rw [pA18 sf, h]; norm_num
      have fl : ∀ a b, a ≤ p₅ → b ≤ p₄ → pA47 [a, b, 5, 3, 2] [p₅, p₄, p₃, p₂, p₁] :=
        fun _ _ h1 h2 => ⟨h1, h2, by omega, by omega, g1.1, trivial⟩
      by_cases e5 : p₃ = 5
      · have e : p₁ = 2 ∧ p₂ = 3 := by omega
        by_cases e7 : p₄ = 7
        · exact pA60 (pA53 sf ok pf 11 [7, 5, 3, 2] (fl 11 7 (by omega) (by omega))
            15 210 ku (by simp [e7, e5, e.1, e.2]) rfl) hd (Nat.blt_eq.mp rfl)
        · by_cases e11 : p₄ = 11
          · exact pA60 (pA53 sf ok pf 13 [11, 5, 3, 2] (fl 13 11 (by omega) (by omega))
              15 330 ku (by simp [e11, e5, e.1, e.2]) rfl) hd (Nat.blt_eq.mp rfl)
          · by_cases e13 : p₄ = 13
            · exact pA60 (pA53 sf ok pf 17 [13, 5, 3, 2] (fl 17 13 (by omega) (by omega))
                15 390 ku (by simp [e13, e5, e.1, e.2]) rfl) hd (Nat.blt_eq.mp rfl)
            · exact pA60 (pA52 hk1 ok pf [19, 17, 5, 3, 2] (fl 19 17 (by omega) (by omega))
                15 ku rfl) hd (Nat.blt_eq.mp rfl)
      · exact pA60 (pA52 hk1 ok pf [13, 11, 7, 3, 2]
          ⟨by omega, by omega, by omega, by omega, g1.1, trivial⟩ 15 ku rfl) hd (Nat.blt_eq.mp rfl)
    · exact pA60 (c := 48) (pA52 hk1 ok pf [11, 7, 5, 3, 2]
        ⟨by omega, by omega, by omega, by omega, g1.1, trivial⟩ 15 ku rfl)
        (by have := (pA54 hk1 sf).1; rw [h] at this; exact this) (Nat.blt_eq.mp rfl)

private def pA67 : ℕ → ℕ × ℕ
  | 1 => (1, 1) | 6 => (5, 4) | 10 => (6, 4) | 18 => (10, 6) | 22 => (7, 4)
  | 30 => (18, 8) | 42 => (19, 8) | 66 => (22, 8) | 78 => (23, 8) | 102 => (25, 8)
  | 114 => (26, 8) | 138 => (27, 8) | 150 => (41, 12) | 174 => (29, 8) | 210 => (68, 16)
  | _ => (0, 0)

private def pA68 : List (ℕ × List ℕ × List ℕ) :=
  [(1, [], []), (6, [3, 2], []), (10, [5, 2], []), (18, [3, 2], [1]), (22, [11, 2], []),
   (30, [5, 3, 2], []), (42, [7, 3, 2], []), (66, [11, 3, 2], []), (78, [13, 3, 2], []),
   (102, [17, 3, 2], []), (114, [19, 3, 2], []), (138, [23, 3, 2], []), (150, [5, 3, 2], [1]),
   (174, [29, 3, 2], []), (210, [7, 5, 3, 2], [])]

private def pA69 : List ℕ := pA68.map Prod.fst

private theorem pA70 {m : ℕ} : m ∈ a301893UpTo210 ↔ m ∈ pA69 := by
  simp [a301893UpTo210, pA69, pA68]

private theorem pA71 {m : ℕ} (hm : m ∈ a301893UpTo210) :
    1 ≤ m ∧ regularCount m = (pA67 m).1 ∧ m.divisors.card = (pA67 m).2 := by
  have hc : (pA68.all fun t => Nat.ble 1 t.1 && pA40 t.2.1 &&
      Nat.beq (pA42 t.2.1 t.2.2).1 t.1 && Nat.beq (pA42 t.2.1 t.2.2).2 (pA67 t.1).2 &&
      Nat.blt t.1 (2 ^ 8) && Nat.beq (pA36 8 t.2.1 t.1) (pA67 t.1).1) = true := rfl
  rcases List.mem_map.mp (pA70.mp hm) with ⟨⟨x, ps, es⟩, ht, rfl⟩
  have h := List.all_eq_true.mp hc _ ht
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1.1, pA43 ps es 8 x _ _ (by simp only [Bool.and_eq_true]; exact
    ⟨⟨⟨⟨h.1.1.1.1.2, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)⟩

private def pA72 : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => Nat.blt x y &&
      Nat.blt ((pA67 x).1 * (pA67 y).2) ((pA67 y).1 * (pA67 x).2)) && pA72 xs

private theorem pA73 {a b : ℕ} (ha : a ∈ a301893UpTo210) (hb : b ∈ a301893UpTo210)
    (ab : a < b) : regularCount a * b.divisors.card < regularCount b * a.divisors.card := by
  rw [(pA71 ha).2.1, (pA71 ha).2.2, (pA71 hb).2.1, (pA71 hb).2.2]
  have aux : ∀ xs : List ℕ, pA72 xs = true → ∀ x ∈ xs, ∀ y ∈ xs, x < y →
      (pA67 x).1 * (pA67 y).2 < (pA67 y).1 * (pA67 x).2 := fun xs => by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      intro h x hx y hy xy
      simp only [pA72, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact (h.1 y hy').2
      · exact absurd (h.1 x hx').1 (by omega)
      · exact ih h.2 x hx' y hy' xy
  exact aux pA69 rfl a (pA70.mp ha) b (pA70.mp hb) ab

private def pA74 (k : ℕ) : Prop := ∃ m ∈ a301893UpTo210,
  m < k ∧ regularCount k * m.divisors.card ≤ regularCount m * k.divisors.card

private theorem pA75 (m₀ : ℕ) {k ub d : ℕ} (lt : m₀ < k) (hr : regularCount k ≤ ub)
    (hd : d ≤ k.divisors.card)
    (hc : (pA69.contains m₀ && Nat.ble (ub * (pA67 m₀).2) ((pA67 m₀).1 * d)) = true) :
    pA74 k := by
  simp only [Bool.and_eq_true, List.contains_iff_mem, ← pA70, Nat.ble_eq] at hc
  rcases (pA71 hc.1).2 with ⟨er, ed⟩
  exact ⟨m₀, hc.1, lt, le_trans (Nat.mul_le_mul_right _ hr)
    (le_trans (er ▸ ed ▸ hc.2) (Nat.mul_le_mul_left _ hd))⟩

private def pA76 (ts : List ℕ) (d : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], hi => Nat.ble 209 hi
  | (m₀, u) :: rs, lo => pA69.contains m₀ && Nat.ble m₀ (lo + 1) && Nat.blt u 256 &&
      Nat.ble (pA36 8 ts u * (pA67 m₀).2) ((pA67 m₀).1 * d) && pA76 ts d rs u

private theorem pA77 {k : ℕ} (hk1 : 1 ≤ k) (hku : k ≤ 209) (hn : k ∉ a301893UpTo210)
    {ps : List ℕ} (hps : pA37 ps) (hpf : k.primeFactors = ps.toFinset)
    (ts : List ℕ) (hle : pA47 ts ps) {d : ℕ} (hd : d ≤ k.divisors.card)
    (xs : List (ℕ × ℕ)) {lo : ℕ} (hlo : lo < k)
    (hb : (pA40 ts && pA76 ts d xs lo) = true) : pA74 k := by
  rcases Bool.and_eq_true_iff.mp hb with ⟨ok, ch⟩; clear hb
  induction xs generalizing lo with
  | nil => simp only [pA76, Nat.ble_eq] at ch; omega
  | cons a rs ih =>
    simp only [pA76, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ch
    rcases ch with ⟨⟨⟨⟨m0, ml⟩, hu⟩, cmp⟩, rest⟩
    by_cases ka : k ≤ a.2
    · exact pA75 a.1 (lt_of_le_of_ne (by omega) fun e =>
        hn (e ▸ pA70.mpr (List.contains_iff_mem.mp m0)))
        (pA52 hk1 hps hpf ts hle 8 ka (by simp [ok, hu])) hd
        (by simp [List.contains_iff_mem.mp m0, cmp])
    · exact ih (by omega) rest

private theorem pA78 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 210) (hnot : k ∉ a301893UpTo210) :
    pA74 k := by
  have nm : ∀ x, pA69.contains x = true → k ≠ x := fun x hx e =>
    hnot (e ▸ pA70.mpr (List.contains_iff_mem.mp hx))
  have := nm 1 rfl; have := nm 210 rfl; have ku : k ≤ 209 := by omega
  have h3 : k.primeFactors.card ≤ 3 := by
    by_contra; have := pA45 hk1 (show 4 ≤ _ by omega); rw [pA44.2.2.2.2.1] at this; omega
  rcases (show k.primeFactors.card ≤ 1 ∨ k.primeFactors.card = 2 ∨
    k.primeFactors.card = 3 by omega) with hω | hω | hω
  · have e := (pA16 hk1).2.mpr hω; unfold divisorCount at e
    exact pA75 1 (by omega) e.le le_rfl (by simp [pA69, pA68, pA67])
  · rcases pA56 hω with ⟨p₁, p₂, _, ok, pf⟩
    have g1 := pA46 (ok.2 p₁ (by simp)); have g2 := pA46 (ok.2 p₂ (by simp))
    by_cases sf : Squarefree k
    · have hd : 4 ≤ k.divisors.card := by rw [pA18 sf, hω]; norm_num
      have ke : k = p₂ * p₁ := by simpa using pA51 sf ok pf
      by_cases e1 : p₁ = 2
      · rw [e1] at ke; have := nm 6 rfl; have := nm 10 rfl; have := nm 22 rfl
        have ub : ∀ f u, k ≤ u → (pA40 [3, 2] && Nat.blt u (2 ^ f) &&
            Nat.blt 2 (2 ^ f)) = true → regularCount k ≤ pA36 f [2] u + pA36 f [3, 2] 2 :=
          fun f _ h1 => pA53 sf ok pf 3 [2] ⟨by omega, g1.1, trivial⟩ f 2 h1 (by simp [e1])
        rcases (show k = 14 ∨ k = 26 ∨ (30 < k ∧ k ≤ 126) ∨ 126 < k by omega) with
          h | h | ⟨h1, h2⟩ | h
        · exact pA75 10 (by omega) (ub 4 14 (by omega) rfl) hd rfl
        · exact pA75 22 (by omega) (ub 5 26 (by omega) rfl) hd rfl
        · exact pA75 30 h1 (ub 7 126 h2 rfl) hd rfl
        · exact pA75 66 (by omega) (ub 8 209 ku rfl) hd rfl
      · have fl : pA47 [5, 3] [p₂, p₁] := ⟨by omega, by omega, trivial⟩
        have : 15 ≤ k := ke ▸ Nat.mul_le_mul (show 5 ≤ p₂ by omega) (show 3 ≤ p₁ by omega)
        by_cases h26 : k ≤ 26
        · have : p₁ ≤ 4 := by by_contra; nlinarith
          exact pA75 10 (by omega) (pA53 sf ok pf 5 [3] fl 5 4 h26 (by simpa) rfl) hd rfl
        · have : p₁ ≤ 14 := by by_contra; nlinarith
          have k30 : 30 < k := by
            by_cases e3 : p₁ = 3
            · rw [e3] at ke; omega
            · exact lt_of_lt_of_le (by norm_num)
                (ke ▸ Nat.mul_le_mul (show 7 ≤ p₂ by omega) (show 5 ≤ p₁ by omega))
          exact pA75 30 k30 (pA53 sf ok pf 5 [3] fl 8 14 ku (by simpa) rfl) hd rfl
    · have pe : ∏ r ∈ k.primeFactors, r = p₂ * p₁ := by rw [pf, pA50 (ok.1.imp ne_of_gt)]; simp
      by_cases e2 : p₂ = 3
      · have fl : pA47 [3, 2] [p₂, p₁] := ⟨by omega, g1.1, trivial⟩
        rcases (pA54 hk1 sf).2 with ⟨hd, p, pk, ke⟩ | ⟨hd, h4⟩ <;> rw [hω] at hd
        · have m := List.mem_toFinset.mp (pf ▸ pk); simp at m; have := nm 18 rfl
          rw [pe, e2, show p₁ = 2 by omega] at ke
          exact pA75 10 (by omega) (pA52 hk1 ok pf [3, 2] fl 4 (u := 12) (by omega) rfl)
            hd.ge rfl
        · rw [pe, e2, show p₁ = 2 by omega] at h4
          exact pA77 hk1 ku hnot ok pf [3, 2] fl hd
            [(18, 29), (30, 65), (66, 77), (78, 149), (150, 209)] (lo := 18) (by omega) rfl
      · have fl : pA47 [5, 2] [p₂, p₁] := ⟨by omega, g1.1, trivial⟩
        have : 10 ≤ ∏ r ∈ k.primeFactors, r := pe ▸ Nat.mul_le_mul (show 5 ≤ p₂ by omega) g1.1
        rcases (pA54 hk1 sf).2 with ⟨hd, p, pk, ke⟩ | ⟨hd, h4⟩ <;> rw [hω] at hd
        · have : 20 ≤ k := ke ▸ Nat.mul_le_mul this (Nat.prime_of_mem_primeFactors pk).two_le
          exact pA77 hk1 ku hnot ok pf [5, 2] fl hd.ge
            [(18, 29), (30, 65), (66, 113), (114, 209)] (lo := 18) (by omega) rfl
        · exact pA77 hk1 ku hnot ok pf [5, 2] fl hd [(30, 65), (66, 209)] (lo := 30)
            (by omega) rfl
  · rcases pA57 hω with ⟨p₁, p₂, p₃, _, _, ok, pf⟩
    have g1 := pA46 (ok.2 p₁ (by simp)); have g2 := pA46 (ok.2 p₂ (by simp))
    have g3 := pA46 (ok.2 p₃ (by simp))
    by_cases sf : Squarefree k
    · have hd : 8 ≤ k.divisors.card := by rw [pA18 sf, hω]; norm_num
      have ke : k = p₃ * (p₂ * p₁) := by simpa using pA51 sf ok pf
      by_cases e2 : p₂ = 3
      · rw [e2, show p₁ = 2 by omega] at ke; have hp3 := ok.2 p₃ (by simp)
        have nd : ∀ q : ℕ, q.Prime → q < p₃ → p₃ % q ≠ 0 := fun _ hq _ h => by
          have := (Nat.prime_dvd_prime_iff_eq hq hp3).mp (Nat.dvd_of_mod_eq_zero h); omega
        have := nd 2 (by norm_num) (by omega); have := nd 3 (by norm_num) (by omega)
        have : p₃ ≠ 25 := fun h => (by norm_num : ¬ Nat.Prime 25) (h ▸ hp3)
        have := nm 30 rfl; have := nm 42 rfl; have := nm 66 rfl; have := nm 78 rfl
        have := nm 102 rfl; have := nm 114 rfl; have := nm 138 rfl; have := nm 174 rfl
        exact pA75 174 (ub := 29) (by omega)
          (by rw [show k = 186 by omega, (pA43 [31, 3, 2] [] 8 186 29 8 rfl).1]) hd rfl
      · by_cases e1 : p₁ = 2
        · by_cases e3 : p₃ = 7
          · have : k = 70 := by rw [ke, e3, show p₂ = 5 by omega, e1]
            exact pA75 66 (by omega) (pA52 hk1 ok pf [7, 5, 2]
              ⟨by omega, by omega, g1.1, trivial⟩ 7 (u := 70) (by omega) rfl) hd rfl
          · have : 110 ≤ k := ke ▸ Nat.mul_le_mul (show 11 ≤ p₃ by omega)
              (Nat.mul_le_mul (show 5 ≤ p₂ by omega) g1.1)
            exact pA77 hk1 ku hnot ok pf [11, 5, 2] ⟨by omega, by omega, g1.1, trivial⟩ hd
              [(102, 137), (138, 209)] (lo := 102) (by omega) rfl
        · have : 105 ≤ k := ke ▸ Nat.mul_le_mul (show 7 ≤ p₃ by omega)
            (Nat.mul_le_mul (show 5 ≤ p₂ by omega) (show 3 ≤ p₁ by omega))
          exact pA75 102 (by omega)
            (pA52 hk1 ok pf [7, 5, 3] ⟨by omega, by omega, by omega, trivial⟩ 8 ku rfl) hd rfl
    · have pe : ∏ r ∈ k.primeFactors, r = p₃ * (p₂ * p₁) := by
        rw [pf, pA50 (ok.1.imp ne_of_gt)]; simp
      by_cases e3 : p₃ = 5
      · have fl : pA47 [5, 3, 2] [p₃, p₂, p₁] := ⟨by omega, by omega, g1.1, trivial⟩
        have p30 : ∏ r ∈ k.primeFactors, r = 30 := by
          rw [pe, e3, show p₂ = 3 by omega, show p₁ = 2 by omega]
        rcases (pA54 hk1 sf).2 with ⟨hd, p, pk, ke⟩ | ⟨hd, h4⟩ <;> rw [hω] at hd
        · have m := List.mem_toFinset.mp (pf ▸ pk); simp at m; have := nm 150 rfl
          rcases (show k = 60 ∨ k = 90 by rw [p30] at ke; omega) with h | h
          · exact pA75 30 (by omega)
              (pA52 hk1 ok pf [5, 3, 2] fl 6 (u := 60) (by omega) rfl) hd.ge rfl
          · exact pA75 66 (by omega)
              (pA52 hk1 ok pf [5, 3, 2] fl 7 (u := 90) (by omega) rfl) hd.ge rfl
        · exact pA75 114 (by omega) (pA52 hk1 ok pf [5, 3, 2] fl 8 ku rfl) hd rfl
      · have h42 : 42 ≤ ∏ r ∈ k.primeFactors, r := pe ▸ Nat.mul_le_mul (show 7 ≤ p₃ by omega)
          (Nat.mul_le_mul (show 3 ≤ p₂ by omega) g1.1)
        have fl : pA47 [7, 3, 2] [p₃, p₂, p₁] := ⟨by omega, by omega, g1.1, trivial⟩
        rcases pA54 hk1 sf with ⟨hd, ⟨_, p, pk, ke⟩ | ⟨_, h4⟩⟩ <;> rw [hω] at hd
        · have : 84 ≤ k := ke ▸ Nat.mul_le_mul h42 (Nat.prime_of_mem_primeFactors pk).two_le
          exact pA77 hk1 ku hnot ok pf [7, 3, 2] fl hd
            [(78, 137), (138, 149), (150, 209)] (lo := 78) (by omega) rfl
        · exact pA75 150 (by omega) (pA52 hk1 ok pf [7, 3, 2] fl 8 ku rfl) hd rfl

private theorem pA79 {m : ℕ} (hm : m ≤ 210) : IsA301893 m ↔ m ∈ a301893UpTo210 := by
  refine ⟨fun hi => ?_, fun h => ⟨(pA71 h).1, fun k hk1 km => ?_⟩⟩
  · by_contra hn; rcases pA78 hi.1 hm hn with ⟨m₀, hm₀, lt, le⟩
    have := hi.2 m₀ (pA71 hm₀).1 lt; omega
  · by_cases hk : k ∈ a301893UpTo210
    · exact pA73 hk h km
    · rcases pA78 hk1 (by omega) hk with ⟨m₀, hm₀, lt, le⟩
      refine (Nat.mul_lt_mul_right (pA0 (pA71 hm₀).1)).mp ?_
      have := Nat.mul_le_mul_right m.divisors.card le
      have := (Nat.mul_lt_mul_right (pA0 hk1)).mpr (pA73 hm₀ h (lt_trans lt km))
      linarith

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
    regularDivisorRatio (primorial 6) < regularDivisorRatio 46410 := by
  rcases pA44 with ⟨p0, p1, p2, p3, p4, p5, p6⟩
  rcases pA65 with ⟨r5, _, i5⟩; rcases pA66 with ⟨r6, d6, i6⟩
  rcases pA43 [173, 7, 5, 3, 2] [] 16 36330 584 32 rfl with ⟨ra, da⟩
  rcases pA43 [17, 13, 7, 5, 3, 2] [] 16 46410 1257 64 rfl with ⟨rb, db⟩
  have mf : ∀ {x}, pA69.contains x = true → x ∈ a301893UpTo210 :=
    fun h => pA70.mpr (List.contains_iff_mem.mp h)
  have is : ∀ {x}, x ≤ 210 → pA69.contains x = true → IsA301893 x :=
    fun hx h => (pA79 hx).mpr (mf h)
  have pr : ∀ {i x}, primorial i = x → pA69.contains x = true →
      primorialRegularCount i = (pA67 x).1 := fun hx h => by
    unfold primorialRegularCount; rw [hx, (pA71 (mf h)).2.1]
  refine ⟨fun _ => pA79, p0 ▸ is (by norm_num) rfl,
    p1 ▸ fun h => by have := (pA79 (by norm_num)).mp h; simp [a301893UpTo210] at this,
    p2 ▸ is (by norm_num) rfl, p3 ▸ is (by norm_num) rfl, p4 ▸ is (by norm_num) rfl,
    p5 ▸ i5, p6 ▸ i6, pr p0 rfl,
    by unfold primorialRegularCount; rw [p1, (pA43 [2] [] 2 2 2 2 rfl).1],
    pr p2 rfl, pr p3 rfl, pr p4 rfl, by unfold primorialRegularCount; rw [p5, r5],
    by unfold primorialRegularCount; rw [p6, r6], (pA71 (mf (x := 18) rfl)).2.2,
    (pA71 (mf (x := 150) rfl)).2.2, ?_, ?_⟩ <;>
    unfold regularDivisorRatio divisorCount <;>
    [rw [p6, r6, d6, ra, da]; rw [p6, r6, d6, rb, db]] <;> norm_num

private theorem pD0 {m k : ℕ} (hk : 1 ≤ k) (h : k < m)
    (hl : regularCount m * k.divisors.card ≤ regularCount k * m.divisors.card) : ¬ IsA301893 m :=
  fun ⟨_, r⟩ => Nat.not_lt.mpr hl (r k hk h)

private theorem pD1 {m : ℕ} (hm : 1 ≤ m) : regularCount m = smoothCount m.primeFactors m :=
  regularCount_support_recurrence_and_compression.2.1 m hm

private theorem pD2 (S : Finset ℕ) : smoothCount S 0 = 0 := by simp [smoothCount]

private theorem pD3 {x : ℕ} (hx : 1 ≤ x) : smoothCount ∅ x = 1 := by
  rw [smoothCount, show ((Icc 1 x).filter fun k => k.primeFactors ⊆ ∅) = {1} by
    ext k; simp only [mem_filter, mem_Icc, subset_empty, Nat.primeFactors_eq_empty,
      mem_singleton]; omega, card_singleton]

private theorem pD4 {a : ℕ} (h : a.Prime) : ∀ q ∈ ({a} : Finset ℕ), q.Prime :=
  fun _ q => mem_singleton.mp q ▸ h

private theorem pD5 {a b : ℕ} (h : a.Prime ∧ b.Prime) : ∀ q ∈ ({a, b} : Finset ℕ), q.Prime := by
  intro q m; simp only [mem_insert, mem_singleton] at m; rcases m with rfl | rfl; exacts [h.1, h.2]

private theorem pD6 {a b c : ℕ} (h : a.Prime ∧ b.Prime ∧ c.Prime) : ∀ q ∈ ({a, b, c} : Finset ℕ),
    q.Prime := by
  intro q m; simp only [mem_insert, mem_singleton] at m
  rcases m with rfl | rfl | rfl; exacts [h.1, h.2.1, h.2.2]

private theorem pD7 (a b : ℕ) : ({a, b} : Finset ℕ) = insert b {a} := by
  ext x; simp only [mem_insert, mem_singleton]; omega

private theorem pD8 (a b c : ℕ) : ({a, b, c} : Finset ℕ) = insert c {a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; omega

private theorem pD9 (a b c d : ℕ) : ({a, b, c, d} : Finset ℕ) = insert d {a, b, c} := by
  ext x; simp only [mem_insert, mem_singleton]; omega

private theorem pD10 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) (hn : p ∉ S) (x
    : ℕ) : smoothCount (insert p S) x = smoothCount S x + smoothCount (insert p S) (x / p) := by
  have h := (regularCount_support_recurrence_and_compression.2.2.1 (insert p S)
    (fun q m => (mem_insert.mp m).elim (· ▸ hp) (hS q)) p (mem_insert_self p S) x).1
  rwa [erase_insert hn] at h

private theorem pD11 {x : ℕ} (hx : 1 ≤ x) : smoothCount {2} x = Nat.log 2 x + 1 := by
  rw [(regularCount_support_recurrence_and_compression.2.2.1 {2} (pD4 Nat.prime_two) 2
    (mem_singleton_self 2) x).2, show ({2} : Finset ℕ).erase 2 = ∅ by ext; simp,
    sum_congr rfl fun e h => pD3 ((Nat.one_le_div_iff (Nat.pos_of_ne_zero (pow_ne_zero e
      (by norm_num)))).mpr (Nat.pow_le_of_le_log (by omega) (by rw [mem_range] at h; omega))),
    sum_const, card_range, smul_eq_mul, mul_one]

private def pD12 (g : ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => if x = 0 then 0 else g x + pD12 g p t (x / p)

private def pD13 : ℕ → ℕ := pD12 (pD12 (fun _ => 1) 2 15) 3 10

private theorem pD14 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {g : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (hn : p ∉ S) (hg : ∀ x, 1 ≤ x → x < 32768 → smoothCount S x = g x) :
    ∀ t x, x < p ^ t → x < 32768 → smoothCount (insert p S) x = pD12 g p t x
  | 0, x, hx, _ => by rw [pow_zero] at hx; rw [show x = 0 by omega, pD2, pD12]
  | t + 1, 0, _, _ => by simp [pD12, pD2]
  | t + 1, x + 1, hx, hM => by
    rw [pD10 hS hp hn _, hg _ (by omega) hM, pD14 hS hp hn hg t _
      (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx))
      ((Nat.div_lt_self (by omega) hp.one_lt).trans hM), pD12, if_neg (by omega)]

private theorem pD15 {x : ℕ} (hx : x < 32768) : smoothCount {2, 3} x = pD13 x := by
  rw [pD7]; refine pD14 (pD4 Nat.prime_two) (by norm_num) (by norm_num) (fun y _ h =>
    ?_) 10 x (by omega) hx
  rw [show ({2} : Finset ℕ) = insert 2 ∅ by simp]
  exact pD14 (by simp) Nat.prime_two (by simp) (fun _ w _ => pD3 w) 15 y (by omega) h

private theorem pD16 {p x v : ℕ} (h : p.Prime ∧ 3 < p ∧ x < p ^ 6 ∧ x < 32768) (hv : pD12 pD13
    p 6 x = v) : smoothCount {2, 3, p} x = v := by
  rw [pD8, pD14 (pD5 (by norm_num)) h.1 (by simp only [mem_insert, mem_singleton]; omega)
    (fun _ _ => pD15) 6 x h.2.2.1 h.2.2.2, hv]

private theorem pD17 {r p x v : ℕ} (h : r.Prime ∧ 3 < r ∧ p.Prime ∧ r < p ∧ 32768 ≤ r ^ 7 ∧ x < p
    ^ 6 ∧ x < 32768) (hv : pD12 (pD12 pD13 r 7) p 6 x = v) : smoothCount {2, 3, r, p} x = v := by
  have g (z : ℕ) (_ : 1 ≤ z) (y : z < 32768) : smoothCount {2, 3, r} z = pD12 pD13 r 7 z := by
    rw [pD8 2 3 r, pD14 (pD5 (by norm_num)) h.1
      (by simp only [mem_insert, mem_singleton]; omega) (fun _ _ => pD15) 7 z
      (y.trans_le h.2.2.2.2.1) y]
  rw [pD9 2 3 r p, pD14 (pD6 ⟨by norm_num, by norm_num, h.1⟩) h.2.2.1
    (by simp only [mem_insert, mem_singleton]; omega) g 6 x h.2.2.2.2.2.1 h.2.2.2.2.2.2, hv]

private theorem pD18 {a b : ℕ} (hc : Nat.Coprime a b) : (a * b).divisors.card = a.divisors.card *
    b.divisors.card := by
  rw [← card_product]; refine (card_bij (fun z _ => z.1 * z.2) ?_ ?_ ?_).symm
  · intro ⟨u, v⟩ h; rcases mem_product.mp h with ⟨hu, hv⟩; rw [Nat.mem_divisors] at hu hv ⊢
    exact ⟨mul_dvd_mul hu.1 hv.1, mul_ne_zero hu.2 hv.2⟩
  · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 e
    rcases mem_product.mp h1 with ⟨a1, b1⟩; rcases mem_product.mp h2 with ⟨a2, b2⟩
    rw [Nat.mem_divisors] at a1 b1 a2 b2
    obtain rfl := Nat.dvd_antisymm
      (((hc.coprime_dvd_left a1.1).coprime_dvd_right b2.1).dvd_of_dvd_mul_right ⟨v1, e.symm⟩)
      (((hc.coprime_dvd_left a2.1).coprime_dvd_right b1.1).dvd_of_dvd_mul_right ⟨v2, e⟩)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero fun z => a1.2 (zero_dvd_iff.mp (z ▸ a1.1))) e)
  · intro d hd; rw [Nat.mem_divisors] at hd; rcases Nat.dvd_mul.mp hd.1 with ⟨u, v, hu, hv, rfl⟩
    exact ⟨(u, v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, left_ne_zero_of_mul hd.2⟩,
      Nat.mem_divisors.mpr ⟨hv, right_ne_zero_of_mul hd.2⟩⟩, rfl⟩

private theorem pD19 {B q : ℕ} (hq : q.Prime) (hn : ¬ q ∣ B) : (B ≠ 0 → (B * q).primeFactors =
    insert q B.primeFactors) ∧ (B * q).divisors.card = 2 * B.divisors.card := by
  have c : Nat.Coprime B q := (hq.coprime_iff_not_dvd.mpr hn).symm
  exact ⟨fun _ => by rw [c.primeFactors_mul, hq.primeFactors, insert_eq, union_comm],
    by rw [pD18 c, hq.divisors, card_pair hq.one_lt.ne, mul_comm]⟩

private theorem pD20 : regularCount 30 = 18 ∧ regularCount 210 = 68 ∧ regularCount 2310 = 283 ∧
    regularCount 30030 = 1161 := by
  have st {p k : ℕ} (c : Nat.count Nat.Prime p = k) (h : p.Prime) :
      Nat.nth Nat.Prime k = p ∧ Nat.count Nat.Prime (p + 1) = k + 1 :=
    ⟨c ▸ Nat.nth_count h, by rw [Nat.count_succ, c, if_pos h]⟩
  have sk {p k : ℕ} (c : Nat.count Nat.Prime p = k) (h : ¬ p.Prime) :
      Nat.count Nat.Prime (p + 1) = k := by rw [Nat.count_succ, c, if_neg h, add_zero]
  have n0 := st (sk (sk (Nat.count_zero Nat.Prime) (by norm_num)) (by norm_num)) (by norm_num)
  have n1 := st n0.2 (by norm_num); have n2 := st (sk n1.2 (by norm_num)) (by norm_num)
  have n3 := st (sk n2.2 (by norm_num)) (by norm_num)
  have n4 := st (sk (sk (sk n3.2 (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have n5 := st (sk n4.2 (by norm_num)) (by norm_num)
  rcases a301893_initial_classification_and_small_primorials with
    ⟨_, _, _, _, _, _, _, _, _, _, _, r3, r4, r5, r6, _⟩
  simp only [primorialRegularCount, primorial, prod_range_succ, prod_range_zero, n0.1, n1.1, n2.1,
    n3.1, n4.1, n5.1] at r3 r4 r5 r6
  norm_num at r3 r4 r5 r6; exact ⟨r3, r4, r5, r6⟩

private theorem pD21 : ((30 : ℕ).primeFactors = {2, 3, 5} ∧ (30 : ℕ).divisors.card = 8) ∧ ((210 :
    ℕ).primeFactors = {2, 3, 5, 7} ∧ (210 : ℕ).divisors.card = 16) ∧ ((2310 : ℕ).primeFactors = {2,
    3, 5, 7, 11} ∧ (2310 : ℕ).divisors.card = 32) ∧ (30030 : ℕ).divisors.card = 64 := by
  have st {B d : ℕ} (q n d' : ℕ) {S : Finset ℕ} (T : Finset ℕ)
      (hB : B.primeFactors = S ∧ B.divisors.card = d)
      (h : B ≠ 0 ∧ q.Prime ∧ ¬ q ∣ B ∧ B * q = n ∧ 2 * d = d')
      (hT : insert q S = T) : n.primeFactors = T ∧ n.divisors.card = d' := by
    have p := pD19 h.2.1 h.2.2.1
    exact ⟨h.2.2.2.1 ▸ hT ▸ hB.1 ▸ p.1 h.1, h.2.2.2.1 ▸ h.2.2.2.2 ▸ hB.2 ▸ p.2⟩
  have h6 := st 3 6 4 {2, 3} ⟨Nat.prime_two.primeFactors, by rw [Nat.prime_two.divisors]⟩
    (by norm_num) (pD7 2 3).symm
  have h30 := st 5 30 8 {2, 3, 5} h6 (by norm_num) (pD8 2 3 5).symm
  have z1 := st 7 210 16 {2, 3, 5, 7} h30 (by norm_num) (pD9 2 3 5 7).symm
  have z0 := st 11 2310 32 {2, 3, 5, 7, 11} z1 (by norm_num)
    (by ext x; simp only [mem_insert, mem_singleton]; omega)
  exact ⟨h30, z1, z0, by
    simpa [z0.2] using (pD19 (B := 2310) (q := 13) (by norm_num) (by norm_num)).2⟩

private theorem pD22 {B q : ℕ} (hB : 1 ≤ B) (hq : q.Prime) (hn : ¬ q ∣ B) : (B * q).divisors.card
    = 2 * B.divisors.card ∧ smoothCount B.primeFactors (B * q) + regularCount B ≤ regularCount (B *
    q) := by
  have pf := pD19 hq hn; refine ⟨pf.2, ?_⟩
  rw [pD1 (Nat.mul_pos hB hq.pos), pD1 hB, pf.1 (by omega)]
  have nq : q ∉ B.primeFactors := fun m => hn (Nat.dvd_of_mem_primeFactors m)
  have bp : ∀ r ∈ B.primeFactors, r.Prime := fun _ => Nat.prime_of_mem_primeFactors
  rw [pD10 bp hq nq (B * q), Nat.mul_div_cancel B hq.pos]; have := pD10 bp hq nq B; omega

private def pD23 (a b c d : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ a < b ∧ b < c ∧ c < d

private theorem pD24 {A B C D E F G H : ℕ} (I : pD23 A B C D) (J : pD23 E F G H) (h : E ≤ A ∧ F
    ≤ B ∧ G ≤ C ∧ H ≤ D) (x : ℕ) : smoothCount {A, B, C, D} x ≤ smoothCount {E, F, G, H} x := by
  rcases I with ⟨O, P, Q, R, _, _, _⟩; rcases J with ⟨T, U, V, W, _, _, _⟩
  refine regularCount_support_recurrence_and_compression.2.2.2.1 _ _
    (by intro r m; simp only [mem_insert, mem_singleton] at m
        rcases m with rfl | rfl | rfl | rfl <;> assumption)
    (by intro r m; simp only [mem_insert, mem_singleton] at m
        rcases m with rfl | rfl | rfl | rfl <;> assumption)
    (fun r => if r = A then E else if r = B then F else if r = C then G else H)
    (by intro a ha b hb e; simp only [mem_coe, mem_insert, mem_singleton] at ha hb
        dsimp only at e; split_ifs at e <;> omega)
    (by intro r m; simp only [mem_insert, mem_singleton] at m ⊢; split_ifs <;> omega) x

private theorem pD25 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (m x : ℕ) : ∃ r, r.Prime ∧ m < r ∧ r
    ∉ S ∧ smoothCount (insert r S) x = smoothCount S x := by
  rcases Nat.exists_infinite_primes (max m (S.sup id) + x + 1) with ⟨r, hr, K⟩
  have h1 : m < r ∧ S.sup id < r ∧ x < r := by simp only [Nat.max_def] at hr; split_ifs at hr <;>
      omega
  have nr : r ∉ S := fun q => h1.2.1.not_ge (le_sup (f := id) q)
  exact ⟨r, K, h1.1, nr, by rw [pD10 hS K nr, Nat.div_eq_of_lt h1.2.2, pD2, add_zero]⟩

private theorem pD26 {A B C E F G : ℕ} (I : A.Prime ∧ B.Prime ∧ C.Prime ∧ A < B ∧ B < C) (J :
    E.Prime ∧ F.Prime ∧ G.Prime ∧ E < F ∧ F < G) (h : E ≤ A ∧ F ≤ B ∧ G ≤ C) (x : ℕ) : smoothCount
    {A, B, C} x ≤ smoothCount {E, F, G} x := by
  rcases pD25 (pD6 ⟨I.1, I.2.1, I.2.2.1⟩) (C + G + x) x with ⟨r, K, M, _, N⟩
  rw [← N, ← pD9 A B C r, ← add_zero (smoothCount {E, F, G} x), ← pD2 (insert r _),
    ← Nat.div_eq_of_lt (by omega : x < r), ← pD10 (pD6 ⟨J.1, J.2.1, J.2.2.1⟩) K
      (by simp only [mem_insert, mem_singleton]; omega), ← pD9 E F G r]
  exact pD24 ⟨I.1, I.2.1, I.2.2.1, K, I.2.2.2.1, I.2.2.2.2, by omega⟩
    ⟨J.1, J.2.1, J.2.2.1, K, J.2.2.2.1, J.2.2.2.2, by omega⟩ ⟨h.1, h.2.1, h.2.2, le_rfl⟩ x

private theorem pD27 {A B E F : ℕ} (I : A.Prime ∧ B.Prime ∧ A < B) (J : E.Prime ∧ F.Prime ∧ E <
    F) (h1 : E ≤ A) (h2 : F ≤ B) (x : ℕ) : smoothCount {A, B} x ≤ smoothCount {E, F} x := by
  rcases pD25 (pD5 ⟨I.1, I.2.1⟩) (B + F + x) x with ⟨r, K, M, _, N⟩
  rw [← N, ← pD8 A B r, ← add_zero (smoothCount {E, F} x), ← pD2 (insert r _),
    ← Nat.div_eq_of_lt (by omega : x < r), ← pD10 (pD5 ⟨J.1, J.2.1⟩) K
      (by simp only [mem_insert, mem_singleton]; omega), ← pD8 E F r]
  exact pD26 ⟨I.1, I.2.1, K, I.2.2, by omega⟩ ⟨J.1, J.2.1, K, J.2.2, by omega⟩
    ⟨h1, h2, le_rfl⟩ x

private theorem pD28 {S : Finset ℕ} {k : ℕ} (h : S.card = k + 1) : ∃ c, (S.erase c).card = k ∧ (∀
    x ∈ S.erase c, x < c) ∧ insert c (S.erase c) = S := by
  have n : S.Nonempty := card_pos.mp (by omega); refine ⟨S.max' n, ?_, fun x m =>
    lt_of_le_of_ne (le_max' S x (mem_of_mem_erase m)) (ne_of_mem_erase m),
    insert_erase (max'_mem S n)⟩; rw [card_erase_of_mem (max'_mem S n)]; omega

private theorem pD29 {S : Finset ℕ} (h : S.card = 2) : ∃ a b, a < b ∧ S = {a, b} := by
  rcases card_eq_two.mp h with ⟨a, b, ne, rfl⟩
  exact (lt_or_gt_of_ne ne).elim (⟨a, b, ·, rfl⟩) (⟨b, a, ·, pair_comm a b⟩)

private theorem pD30 {S : Finset ℕ} (h : S.card = 3) : ∃ a b c, a < b ∧ b < c ∧ S = {a, b,
    c} := by
  rcases pD28 h with ⟨c, h2, lt, ie⟩; rcases pD29 h2 with ⟨a, b, l, e⟩
  exact ⟨a, b, c, l, lt b (by simp [e]), by rw [← ie, e, ← pD8]⟩

private theorem pD31 {S : Finset ℕ} (h : S.card = 4) : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ S = {a,
    b, c, d} := by
  rcases pD28 h with ⟨d, h3, lt, ie⟩; rcases pD30 h3 with ⟨a, b, c, l, g, e⟩
  exact ⟨a, b, c, d, l, g, lt c (by simp [e]), by rw [← ie, e, ← pD9]⟩

private theorem pD32 {p : ℕ} (hp : p.Prime) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p
    = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ 53 ≤ p := by
  have nd (q : ℕ) (h : q.Prime ∧ q < p) : p % q ≠ 0 := fun e =>
    h.2.ne ((Nat.prime_dvd_prime_iff_eq h.1 hp).mp (Nat.dvd_of_mod_eq_zero e))
  have := hp.two_le; by_cases h7 : p ≤ 7
  · rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | norm_num at hp
  · have := nd 2 (by norm_num; omega); have := nd 3 (by norm_num; omega)
    have := nd 5 (by norm_num; omega); have := nd 7 (by norm_num; omega)
    by_cases h : p < 53
    · have : p ≠ 25 ∧ p ≠ 35 ∧ p ≠ 49 := by omega
      omega
    · omega

private theorem pD33 {m : ℕ} (hm : m ≠ 0) (ns : ¬ Squarefree m) : (∃ q ∈ m.primeFactors, 2 ≤
    m.factorization q) ∧ (∀ p ∈ m.primeFactors, p.Prime ∧ 1 ≤ m.factorization p) ∧ (∏ p ∈
    m.primeFactors, p ^ m.factorization p) = m ∧ m.divisors.card = ∏ p ∈ m.primeFactors,
    (m.factorization p + 1) := by
  have pf : ∀ p ∈ m.primeFactors, p.Prime ∧ 1 ≤ m.factorization p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))⟩
  have dv : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, p ^ m.factorization p).divisors.card = ∏ p ∈ S, (m.factorization p + 1) := by
    intro S; refine Finset.induction_on S (by simp) fun p T hn ih hT => ?_
    have hp := hT p (mem_insert_self p T)
    have cp : Nat.Coprime (p ^ m.factorization p) (∏ q ∈ T, q ^ m.factorization q) :=
      prod_induction _ (Nat.Coprime _) (fun _ _ => Nat.Coprime.mul_right) (Nat.coprime_one_right _)
        fun q hq => (hp.coprime_iff_not_dvd.mpr fun d => hn
          ((Nat.prime_dvd_prime_iff_eq hp (hT q (mem_insert_of_mem hq))).mp d ▸ hq)).pow _ _
    rw [prod_insert hn, prod_insert hn, pD18 cp, Nat.divisors_prime_pow hp, card_map, card_range,
      ih fun q hq => hT q (mem_insert_of_mem hq)]
  have pr : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  refine ⟨?_, pf, pr, by rw [← dv _ fun p h => (pf p h).1, pr]⟩
  by_contra ha; apply ns; intro d hd; by_cases h1 : d = 1
  · exact h1 ▸ isUnit_one
  · rcases Nat.exists_prime_and_dvd h1 with ⟨p, hp, pd⟩
    have v : p ^ 2 ∣ m := (pow_two p ▸ mul_dvd_mul pd pd).trans hd
    exact (ha ⟨p, Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by norm_num)).trans v, hm⟩,
      (hp.pow_dvd_iff_le_factorization hm).mp v⟩).elim

private theorem pD34 {m : ℕ} (W : 1 ≤ m) (U : m.primeFactors.card = 2) (V : ¬ Squarefree m) : ∃ A
    B, (A.Prime ∧ B.Prime ∧ A < B) ∧ m.primeFactors = {A, B} ∧ (8 ≤ m.divisors.card ∨
    m.divisors.card = 6 ∧ m ≤ A * B ^ 2) := by
  rcases pD33 (by omega) V with ⟨⟨q, O, g⟩, J, K, M⟩
  rcases pD29 U with ⟨A, B, l, N⟩; rw [N] at O J K M
  rcases J A (by simp) with ⟨D, G⟩; rcases J B (by simp) with ⟨E, H⟩
  rw [prod_pair l.ne] at K M; set a := m.factorization A; set b := m.factorization B
  have P : 2 ≤ a ∨ 2 ≤ b := by
    simp only [mem_insert, mem_singleton] at O; rcases O with rfl | rfl <;> omega
  refine ⟨A, B, ⟨D, E, l⟩, N, ?_⟩; by_cases h8 : 8 ≤ m.divisors.card
  · exact Or.inl h8
  · right; rw [M] at h8 ⊢; have : a ≤ 2 := by nlinarith
    have : b ≤ 2 := by nlinarith
    rcases (by omega : a = 1 ∨ a = 2) with u | u <;>
      rcases (by omega : b = 1 ∨ b = 2) with v | v <;> rw [u, v] at h8 P K ⊢
    exacts [by omega, ⟨rfl, by rw [← K, pow_one]⟩,
      ⟨rfl, by rw [← K, pow_one]; linarith [Nat.mul_le_mul_left (A * B) l.le]⟩, by omega]

private def pD35 (m a b c k : ℕ) : Prop :=
  m = a ^ k * b * c ∨ m = a * b ^ k * c ∨ m = a * b * c ^ k

private theorem pD36 {m : ℕ} (W : 1 ≤ m) (U : m.primeFactors.card = 3) (V : ¬ Squarefree m) : ∃ A
    B C, (A.Prime ∧ B.Prime ∧ C.Prime ∧ A < B ∧ B < C) ∧ m.primeFactors = {A, B, C} ∧ (20 ≤
    m.divisors.card ∨ m.divisors.card = 18 ∧ (m = A ^ 2 * B ^ 2 * C ∨ m = A ^ 2 * B * C ^ 2 ∨ m = A
    * B ^ 2 * C ^ 2) ∨ m.divisors.card = 16 ∧ pD35 m A B C 3 ∨ m.divisors.card = 12 ∧ pD35 m A
    B C 2) := by
  rcases pD33 (by omega) V with ⟨⟨q, O, g⟩, J, K, M⟩
  rcases pD30 U with ⟨A, B, C, Q, R, N⟩; rw [N] at O J K M
  rcases J A (by simp) with ⟨D, G⟩; rcases J B (by simp) with ⟨E, H⟩
  rcases J C (by simp) with ⟨F, I⟩
  have n1 : A ∉ ({B, C} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  rw [prod_insert n1, prod_pair R.ne, ← mul_assoc] at K M
  set a := m.factorization A; set b := m.factorization B; set c := m.factorization C
  have P : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c := by
    simp only [mem_insert, mem_singleton] at O; rcases O with rfl | rfl | rfl <;> omega
  refine ⟨A, B, C, ⟨D, E, F, Q, R⟩, N, ?_⟩; by_cases h9 : 20 ≤ m.divisors.card
  · exact Or.inl h9
  · right; unfold pD35
    have T {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
        (h : (x + 1) * (y + 1) * (z + 1) < 20) : x = 1 ∨ x = 2 ∨ x = 3 := by
      have : x ≤ 3 := by nlinarith [Nat.mul_le_mul (by omega : 2 ≤ y + 1) (by omega : 2 ≤ z + 1)]
      omega
    rcases T G H I (by omega) with u | u | u <;>
      rcases T H G I (by linarith) with v | v | v <;>
      rcases T I G H (by linarith) with w | w | w
    all_goals rw [u, v, w] at M K P
    all_goals first | (simp only [pow_one] at K; omega) | omega

private def pD37 (m a b c d k : ℕ) : Prop :=
  m = a ^ k * b * c * d ∨ m = a * b ^ k * c * d ∨ m = a * b * c ^ k * d ∨ m = a * b * c * d ^ k

private def pD38 (m a b c d : ℕ) : Prop :=
  48 ≤ m.divisors.card ∨ m.divisors.card = 40 ∧ m ≤ a * b * c * d ^ 4 ∨
    m.divisors.card = 36 ∧ m ≤ a * b * c ^ 2 * d ^ 2 ∨
    m.divisors.card = 32 ∧ m ≤ a * b * c * d ^ 3 ∧ pD37 m a b c d 3 ∨
    m.divisors.card = 24 ∧ m ≤ a * b * c * d ^ 2 ∧ pD37 m a b c d 2

private theorem pD39 {m : ℕ} (hm : 1 ≤ m) (hw : m.primeFactors.card = 4) (ns : ¬ Squarefree m) :
    ∃ A F G N, pD23 A F G N ∧ m.primeFactors = {A, F, G, N} ∧ pD38 m A F G N := by
  rcases pD33 (by omega) ns with ⟨⟨q, hq, g⟩, P, R, V⟩
  rcases pD31 hw with ⟨A, F, G, N, l1, l2, l3, S⟩; rw [S] at hq P R V
  rcases P A (by simp) with ⟨q1, h1⟩; rcases P F (by simp) with ⟨q2, h2⟩
  rcases P G (by simp) with ⟨q3, h3⟩; rcases P N (by simp) with ⟨q4, h4⟩
  have n1 : A ∉ ({F, G, N} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have n2 : F ∉ ({G, N} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  rw [prod_insert n1, prod_insert n2, prod_pair l3.ne] at R V
  set I := m.factorization A; set J := m.factorization F
  set K := m.factorization G; set M := m.factorization N
  have E : m = A ^ I * F ^ J * G ^ K * N ^ M := by rw [← R]; ring
  have ge : 2 ≤ I ∨ 2 ≤ J ∨ 2 ≤ K ∨ 2 ≤ M := by
    simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> omega
  refine ⟨A, F, G, N, ⟨q1, q2, q3, q4, l1, l2, l3⟩, S, ?_⟩
  unfold pD38; by_cases h8 : 48 ≤ m.divisors.card
  · exact Or.inl h8
  · right; rw [V] at h8 ⊢
    have U (j : ℕ) (h : pD37 m A F G N (j + 1)) : m ≤ A * F * G * N ^ (j + 1) := by
      have f (u : ℕ) (hu : u ≤ N) (e : m = A * F * G * N * u ^ j) :
          m ≤ A * F * G * N ^ (j + 1) :=
        e.le.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu j)).trans_eq (by ring))
      rcases h with rfl | rfl | rfl | rfl; exacts [f A (by omega) (by ring),
        f F (by omega) (by ring), f G (by omega) (by ring), le_rfl]
    have W {x y z w : ℕ} (hx : 3 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
        (X : (x + 1) * ((y + 1) * ((z + 1) * (w + 1))) < 48) :
        (x = 3 ∨ x = 4) ∧ y = 1 ∧ z = 1 ∧ w = 1 := by
      have n (a b c d : ℕ) (h : a ≤ b ∧ c ≤ d ∧ b * d < a * c) : False :=
        Nat.not_le.mpr h.2.2 (Nat.mul_le_mul h.1 h.2.1)
      set B := (z + 1) * (w + 1)
      have : 4 ≤ B := Nat.mul_le_mul (by omega : 2 ≤ z + 1) (by omega : 2 ≤ w + 1)
      have : (y + 1) * B < 12 := by by_contra; exact n 4 (x + 1) 12 ((y + 1) * B) (by omega)
      obtain rfl : y = 1 := by by_contra; exact n 3 (y + 1) 4 B (by omega)
      exact ⟨by by_contra; exact n 6 (x + 1) 8 ((1 + 1) * B) (by omega), rfl,
        by by_contra; exact n 3 (z + 1) 2 (w + 1) (by omega),
        by by_contra; exact n 2 (z + 1) 3 (w + 1) (by omega)⟩
    set D := (I + 1) * ((J + 1) * ((K + 1) * (M + 1)))
    have X : D < 48 := by omega
    by_cases g3 : 3 ≤ I ∨ 3 ≤ J ∨ 3 ≤ K ∨ 3 ≤ M
    · have c : D = 40 ∧ pD37 m A F G N 4 ∨ D = 32 ∧ pD37 m A F G N 3 := by
        dsimp only [D] at X ⊢; unfold pD37; rcases g3 with h | h | h | h
        · rcases W h h2 h3 h4 X with ⟨u | u, v, w, z⟩ <;>
            (rw [u, v, w, z] at E ⊢; simp only [pow_one] at E; omega)
        · rcases W h h1 h3 h4 (by convert X using 1; ring) with
            ⟨v | v, u, w, z⟩ <;> (rw [u, v, w, z] at E ⊢; simp only [pow_one] at E; omega)
        · rcases W h h1 h2 h4 (by convert X using 1; ring) with
            ⟨w | w, u, v, z⟩ <;> (rw [u, v, w, z] at E ⊢; simp only [pow_one] at E; omega)
        · rcases W h h1 h2 h3 (by convert X using 1; ring) with
            ⟨z | z, u, v, w⟩ <;> (rw [u, v, w, z] at E ⊢; simp only [pow_one] at E; omega)
      exact c.elim (fun ⟨d, e⟩ => Or.inl ⟨d, U 3 e⟩)
        (fun ⟨d, e⟩ => Or.inr (Or.inr (Or.inl ⟨d, U 2 e, e⟩)))
    · have Q (u v : ℕ) (h : u ≤ G ∧ v ≤ N) (e : m = A * F * G * N * (u * v)) :
          m ≤ A * F * G ^ 2 * N ^ 2 :=
        e.le.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul h.1 h.2)).trans_eq (by ring))
      have T {a b c : Prop} (e : pD37 m A F G N 2) : a ∨ b ∨ c ∨ _ ∧ _ ∧ _ :=
        Or.inr (Or.inr (Or.inr ⟨(rfl : 24 = 24), U 1 e, e⟩))
      dsimp only [D] at h8 ⊢
      rcases (by omega : I = 1 ∨ I = 2) with r1 | r1 <;>
        rcases (by omega : J = 1 ∨ J = 2) with T' | T' <;>
        rcases (by omega : K = 1 ∨ K = 2) with r3 | r3 <;>
        rcases (by omega : M = 1 ∨ M = 2) with r4 | r4 <;> rw [r1, T', r3, r4] at E ge h8 ⊢
      exacts [by omega, T (by simp [pD37, E]), T (by simp [pD37, E]),
        Or.inr (Or.inl ⟨rfl, Q G N ⟨le_rfl, le_rfl⟩ (by rw [E]; ring)⟩),
        T (by simp [pD37, E]), Or.inr (Or.inl ⟨rfl, Q F N (by omega) (by rw [E]; ring)⟩),
        Or.inr (Or.inl ⟨rfl, Q G F (by omega) (by rw [E]; ring)⟩), by omega,
        T (by simp [pD37, E]), Or.inr (Or.inl ⟨rfl, Q A N (by omega) (by rw [E]; ring)⟩),
        Or.inr (Or.inl ⟨rfl, Q G A (by omega) (by rw [E]; ring)⟩), by omega,
        Or.inr (Or.inl ⟨rfl, Q A F (by omega) (by rw [E]; ring)⟩),
        by omega, by omega, by omega]

private theorem pD40 {m a b c d k : ℕ} (h : m ≤ a * b * c * d ^ k) (u v w z : ℕ)
    (hc : a ≤ u ∧ b ≤ v ∧ c ≤ w ∧ d ≤ z) : m ≤ u * v * w * z ^ k :=
  h.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc.1 hc.2.1) hc.2.2.1)
    (Nat.pow_le_pow_left hc.2.2.2 k))

private noncomputable def pD41 (y : ℝ) : ℝ := Real.log y / Real.log 2

private theorem pD42 : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem pD43 {y : ℝ} (hy : 1 ≤ y) : 0 ≤ pD41 y :=
  div_nonneg (Real.log_nonneg hy) pD42.le

private theorem pD44 {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : pD41 a ≤ pD41 b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha h) pD42.le

private theorem pD45 {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : pD41 (y / z) = pD41 y - pD41 z := by
  rw [pD41, pD41, pD41, Real.log_div hy.ne' hz.ne', sub_div]

private theorem pD46 {y : ℝ} {a b : ℕ} (hb : 1 ≤ b) (h : (2 : ℝ) ^ a ≤ y ^ b) : (a : ℝ) / b ≤
    pD41 y := by
  have l := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) a) h
  rw [Real.log_pow, Real.log_pow] at l
  rw [pD41, div_le_div_iff₀ (by exact_mod_cast hb) pD42]; linarith

private theorem pD47 {y : ℝ} {a b : ℕ} (hy : 0 < y) (hb : 1 ≤ b) (h : y ^ b ≤ (2 : ℝ) ^ a) :
    pD41 y ≤ (a : ℝ) / b := by
  have l := Real.log_le_log (pow_pos hy b) h
  rw [Real.log_pow, Real.log_pow] at l
  rw [pD41, div_le_div_iff₀ pD42 (by exact_mod_cast hb)]; linarith

private def pD48 (p : ℕ) (l u : ℝ) : Prop := l ≤ pD41 p ∧ pD41 p ≤ u

private theorem pD49 {p : ℕ} (a1 b1 a2 b2 : ℕ) {l u : ℝ}
    (h : 1 ≤ p ∧ 1 ≤ b1 ∧ 1 ≤ b2 ∧ (2 : ℝ) ^ a1 ≤ (p : ℝ) ^ b1 ∧ (p : ℝ) ^ b2 ≤ (2 : ℝ) ^ a2 ∧
      l = (a1 : ℝ) / b1 ∧ u = (a2 : ℝ) / b2) : pD48 p l u :=
  ⟨h.2.2.2.2.2.1 ▸ pD46 h.2.1 h.2.2.2.1,
    h.2.2.2.2.2.2 ▸ pD47 (by exact_mod_cast h.1) h.2.2.1 h.2.2.2.2.1⟩

private theorem pD50 {y : ℝ} (hy : 1 ≤ y) : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)

private theorem pD51 {y : ℝ} (hy : 0 ≤ y) {p : ℕ} (hp : 1 ≤ p) : ⌊y⌋₊ / p = ⌊y / (p : ℝ)⌋₊ := by
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  refine le_antisymm ((Nat.le_floor_iff (div_nonneg hy pp.le)).mpr ((le_div_iff₀ pp).mpr
    ((by exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ p : ((⌊y⌋₊ / p : ℕ) : ℝ) * p ≤ ⌊y⌋₊).trans
      (Nat.floor_le hy)))) ((Nat.le_div_iff_mul_le hp).mpr (Nat.le_floor (by
    exact_mod_cast (le_div_iff₀ pp).mp (Nat.floor_le (div_nonneg hy pp.le)))))

private theorem pD52 {y : ℝ} (hy : 1 ≤ y) : pD41 y < (Nat.log 2 ⌊y⌋₊ : ℝ) + 1 ∧ (Nat.log 2 ⌊y⌋₊
    : ℝ) ≤ pD41 y := by
  have y0 : 0 < y := by linarith
  have f1 := pD50 hy; set k := Nat.log 2 ⌊y⌋₊
  have lo := (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊y⌋₊ ≠ 0) :
    (2 : ℝ) ^ k ≤ ⌊y⌋₊).trans (Nat.floor_le y0.le)
  have hi : y < (2 : ℝ) ^ (k + 1) := lt_of_not_ge fun g =>
    Nat.not_lt.mpr (Nat.le_floor (by exact_mod_cast g)) (Nat.lt_pow_succ_log_self (by norm_num) _)
  exact ⟨by rw [pD41, div_lt_iff₀ pD42]; have h := Real.log_lt_log y0 hi
            rw [Real.log_pow] at h; push_cast at h; linarith,
    by simpa using pD46 (by norm_num : 1 ≤ 1) (by rwa [pow_one])⟩

private theorem pD53 : pD48 3 (19 / 12) (27 / 17) := pD49 19 12 27 17 (by norm_num)

private theorem pD54 : pD48 5 (37 / 16) (7 / 3) := pD49 37 16 7 3 (by norm_num)

private theorem pD55 : pD48 7 (14 / 5) (45 / 16) := pD49 14 5 45 16 (by norm_num)

private theorem pD56 : pD48 11 (38 / 11) (45 / 13) := pD49 38 11 45 13 (by norm_num)

private theorem pD57 : pD48 13 (37 / 10) (15 / 4) := pD49 37 10 15 4 (by norm_num)

private theorem pD58 : pD48 17 (49 / 12) (41 / 10) := pD49 49 12 41 10 (by norm_num)

private theorem pD59 : pD48 23 (9 / 2) (23 / 5) := pD49 9 2 23 5 (by norm_num)

private theorem pD60 : pD48 29 (34 / 7) (44 / 9) := pD49 34 7 44 9 (by norm_num)

private theorem pD61 : pD48 37 (26 / 5) (21 / 4) := pD49 26 5 21 4 (by norm_num)

private theorem pD62 : pD48 43 (65 / 12) (38 / 7) := pD49 65 12 38 7 (by norm_num)

private theorem pD63 : pD48 53 (63 / 11) (23 / 4) := pD49 63 11 23 4 (by norm_num)

private noncomputable def pD64 (c0 c1 c2 c3 c4 L : ℝ) : ℝ :=
  c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3 + c4 * L ^ 4

private theorem pD65 (c0 : ℝ) {c1 c2 c3 c4 a b : ℝ} (hc : 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4) (ha :
    0 ≤ a) (h : a ≤ b) : pD64 c0 c1 c2 c3 c4 a ≤ pD64 c0 c1 c2 c3 c4 b := by
  unfold pD64; nlinarith [pow_le_pow_left₀ ha h 2, pow_le_pow_left₀ ha h 3,
      pow_le_pow_left₀ ha h 4]

private def pD66 (S : Finset ℕ) (q0 q1 q2 q3 : ℝ) : Prop :=
  ∀ y, 1 ≤ y → (smoothCount S ⌊y⌋₊ : ℝ) ≤ q0 + q1 * pD41 y + q2 * pD41 y ^ 2 + q3 * pD41 y ^ 3

private theorem pD67 : pD66 {2, 3} 1 (191 / 190) (6 / 19) 0 := by
  intro y A; let P (L : ℝ) : ℝ := 6 / 19 * L ^ 2 + 191 / 190 * L + 1
  suffices s : (smoothCount {2, 3} ⌊y⌋₊ : ℝ) ≤ P (pD41 y) by dsimp only [P] at s; linarith
  have I : (19 / 12 : ℝ) ≤ pD41 3 ∧ pD41 3 ≤ 27 / 17 := by simpa [pD48] using pD53
  generalize B : ⌊y⌋₊ = N; induction N using Nat.strong_induction_on generalizing y with
  | h n ih =>
    have C : 0 < y := by linarith
    by_cases D : 9 ≤ y
    · have E {z : ℝ} (hz : 1 ≤ z) :
          smoothCount {2, 3} ⌊z⌋₊ = ⌊pD41 z⌋₊ + 1 + smoothCount {2, 3} ⌊z / 3⌋₊ := by
        rw [pD7, pD10 (pD4 Nat.prime_two) (by norm_num) (by norm_num), pD11 (pD50 hz),
          ((Nat.floor_eq_iff (pD43 hz)).mpr (pD52 hz).symm).symm,
          show ⌊z⌋₊ / 3 = ⌊z / 3⌋₊ by simpa using pD51 (by linarith) (by norm_num : 1 ≤ 3)]
      have F := E (z := y / 3) (by linarith)
      rw [div_div, show (3 : ℝ) * 3 = 9 by norm_num, pD45 C (by norm_num)] at F
      have G : ⌊y / 9⌋₊ < n := by
        rw [← B, show ⌊y / 9⌋₊ = ⌊y⌋₊ / 9 by simpa using (pD51 C.le (by norm_num : 1 ≤ 9)).symm]
        exact Nat.div_lt_self (pD50 A) (by norm_num)
      have H : pD41 (y / 9) ≤ pD41 y - 19 / 6 := by
        rw [pD45 C (by norm_num)]; unfold pD41 at I ⊢
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, mul_div_assoc]; push_cast
        linarith [I.1]
      have z9 := pD43 (y := y / 9) (by linarith)
      have J : P (pD41 (y / 9)) ≤ P (pD41 y - 19 / 6) := by dsimp only [P]; nlinarith
      set u := pD41 y; set h := pD41 3; set k := ⌊u⌋₊
      have K : (k : ℝ) + 1 + ((⌊u - h⌋₊ : ℝ) + 1) ≤ 2 * u - h + 8 / 5 := by
        have k1 := Nat.floor_le (pD43 A); have k2 := Nat.lt_floor_add_one u
        have M (j : ℕ) (O : j ≤ k ∧ (k - j : ℝ) ≤ u - h ∧ u - h < (k - j : ℝ) + 1) :
            (⌊u - h⌋₊ : ℝ) = k - j := by
          rw [(Nat.floor_eq_iff (by linarith)).mpr (by rw [Nat.cast_sub O.1]; exact O.2),
            Nat.cast_sub O.1]
        have g1 : 1 ≤ k := le_of_not_gt fun _ => by
          have : (k : ℝ) = 0 := by exact_mod_cast (by omega : k = 0)
          linarith
        by_cases c : (k : ℝ) + (h - 1) ≤ u
        · rw [M 1 ⟨g1, by push_cast; constructor <;> linarith⟩]; push_cast; linarith
        · have g2 : 2 ≤ k := le_of_not_gt fun _ => by
            have : (k : ℝ) = 1 := by exact_mod_cast (by omega : k = 1)
            linarith
          rw [M 2 ⟨g2, by push_cast; constructor <;> linarith⟩]; push_cast; linarith
      have hd : P u - P (u - 19 / 6) = 2 * u - 19 / 12 + 8 / 5 := by dsimp only [P]; ring
      rw [← B, E A, F]; push_cast; linarith [ih _ G _ (by linarith) rfl]
    · have h8 : n ≤ 8 := le_of_not_gt fun g =>
        D ((by exact_mod_cast g : (9 : ℝ) ≤ n).trans (B ▸ Nat.floor_le C.le))
      have n1 : 1 ≤ n := B ▸ pD50 A
      have Q (a b v : ℕ) (k : 2 ^ a ≤ n ^ b ∧ 1 ≤ b ∧ (v : ℝ) ≤ P ((a : ℝ) / b))
          (R : pD13 n = v) : (smoothCount {2, 3} n : ℝ) ≤ P (pD41 y) := by
        have T := (pD46 k.2.1 (by exact_mod_cast k.1)).trans
          (pD44 (by exact_mod_cast n1) (B ▸ Nat.floor_le C.le))
        have := div_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg b)
        rw [pD15 (by omega), R]; exact k.2.2.trans (by dsimp only [P]; nlinarith)
      rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Q 0 1 1 (by norm_num [P]) rfl, Q 1 1 2 (by norm_num [P]) rfl,
        Q 19 12 3 (by norm_num [P]) rfl, Q 2 1 4 (by norm_num [P]) rfl,
        Q 2 1 4 (by norm_num [P]) rfl, Q 31 12 5 (by norm_num [P]) rfl,
        Q 31 12 5 (by norm_num [P]) rfl, Q 3 1 6 (by norm_num [P]) rfl]

private def pD68 (S : Finset ℕ) (c1 c2 c3 c4 c5 : ℝ) : Prop :=
  ∀ y, 1 ≤ y → pD41 y * pD64 c1 c2 c3 c4 c5 (pD41 y) ≤ smoothCount S ⌊y⌋₊

private def pD69 (S : Finset ℕ) (p : ℕ) (h F G H I A B C D E : ℝ) : Prop :=
  let M := h * E + D - I; let K := h * M + C - H; let J := h * K + B - G
  p.Prime ∧ p ∉ S ∧ (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E) ∧
    (0 ≤ E ∧ 0 ≤ M ∧ 0 ≤ K ∧ 0 ≤ J ∧ 0 ≤ F - A - h * J) ∧ 5 * h * E ≤ I ∧
    4 * h * D - 10 * h ^ 2 * E ≤ H ∧ 3 * h * C - 6 * h ^ 2 * D + 10 * h ^ 3 * E ≤ G ∧
    2 * h * B - 3 * h ^ 2 * C + 4 * h ^ 3 * D - 5 * h ^ 4 * E ≤ F ∧
    h * A - h ^ 2 * B + h ^ 3 * C - h ^ 4 * D + h ^ 5 * E ≤ 0

private theorem pD70 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} {l h F G H I A B C D E : ℝ} (R
    : pD48 p l h) (T : pD68 S F G H I 0) (hk : pD69 S p h F G H I A B C D E) : pD68 (insert p
    S) A B C D E := by
  rcases hk with ⟨hp, hn, pc, ⟨z3, z2, z1, z0, zc⟩, d4, d3, d2, d1, d0⟩
  intro y Q; generalize hN : ⌊y⌋₊ = N; induction N using Nat.strong_induction_on generalizing y with
  | h n ih =>
    have y0 : 0 < y := by linarith
    have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
    set u := pD41 y; have O := pD43 Q; rw [pD10 hS hp hn n, ← hN]; by_cases g : h ≤ u
    · have h1 := (one_le_div pp).mpr (le_of_not_gt fun c =>
        not_lt.mpr (R.2.trans g) (div_lt_div_of_pos_right (Real.log_lt_log y0 c) pD42))
      have lt : ⌊y / (p : ℝ)⌋₊ < n := by
        rw [← hN, ← pD51 y0.le hp.one_lt.le]; exact Nat.div_lt_self (pD50 Q) hp.one_lt
      have lp : u - h ≤ pD41 (y / p) := by rw [pD45 y0 pp]; linarith [R.2]
      have mp := mul_le_mul lp (pD65 A pc.2 (by linarith) lp)
        (by unfold pD64; nlinarith [sq_nonneg (u - h), pow_nonneg (by linarith : 0 ≤ u - h) 3,
          pow_nonneg (by linarith : 0 ≤ u - h) 4]) (pD43 h1)
      have df : u * pD64 A B C D E u - (u - h) * pD64 A B C D E (u - h) ≤
          u * pD64 F G H I 0 u := by
        have mr {a b c : ℝ} (w : a ≤ b) (z : 0 ≤ c) := mul_le_mul_of_nonneg_right w z
        unfold pD64; nlinarith [mr d1 O, mr d2 (sq_nonneg u), mr d3 (pow_nonneg O 3),
          mr d4 (pow_nonneg O 4)]
      rw [pD51 y0.le hp.one_lt.le]; push_cast; linarith [ih _ lt _ h1 rfl, T y Q]
    · set M := h * E + D - I; set K := h * M + C - H; set J := h * K + B - G
      have : 0 ≤ J + K * u + M * u ^ 2 + E * u ^ 3 := by nlinarith [sq_nonneg u, pow_nonneg O 3]
      have : u * pD64 F G H I 0 u - u * pD64 A B C D E u = u * ((F - A - h * J) +
          (h - u) * (J + K * u + M * u ^ 2 + E * u ^ 3)) := by
        dsimp only [J, K, M]; unfold pD64; ring
      push_cast; nlinarith [T y Q, mul_nonneg (by linarith : 0 ≤ h - u)
        (by assumption : 0 ≤ J + K * u + M * u ^ 2 + E * u ^ 3),
        Nat.cast_nonneg (α := ℝ) (smoothCount (insert p S) (⌊y⌋₊ / p))]

private theorem pD71 : pD68 {2, 3} (49999 / 100000) (31481 / 100000) 0 0 0 := by
  rw [show ({2, 3} : Finset ℕ) = insert 3 {2} by
    ext x; simp only [mem_insert, mem_singleton]; omega]
  exact pD70 (pD4 Nat.prime_two) pD53
    (fun _ h => by rw [pD11
        (pD50 h)]; unfold pD64; push_cast; linarith [(pD52 h).1] : pD68 {2} 1 0 0 0 0)
        (by norm_num [pD69])

private theorem pD72 : pD68 {2, 3, 5} (931 / 2500) (26453 / 100000) (4497 / 100000) 0 0 := by
  rw [show ({2, 3, 5} : Finset ℕ) = insert 5 {2, 3} by
    ext x; simp only [mem_insert, mem_singleton]; omega]
  exact pD70 (pD5 (by norm_num)) pD54
    pD71 (by norm_num [pD69])

private theorem pD73 : pD68 {2, 3, 5,
    7} (6203 / 20000) (23 / 100) (5379 / 100000) (399 / 100000) 0 := by
  rw [show ({2, 3, 5, 7} : Finset ℕ) = insert 7 {2, 3, 5} by
    ext x; simp only [mem_insert, mem_singleton]; omega]
  exact pD70 (pD6 (by norm_num)) pD55
    pD72 (by norm_num [pD69])

private theorem pD74 : pD68 {2, 3, 5, 7,
    11} (882 / 3125) (5157 / 25000) (67 / 1250) (587 / 100000) (23 / 100000) := by
  rw [show ({2, 3, 5, 7, 11} : Finset ℕ) = insert 11 {2, 3, 5, 7} by
    ext x; simp only [mem_insert, mem_singleton]; omega]
  exact pD70 (by intro q m; simp only [mem_insert,
    mem_singleton] at m; rcases m with rfl|rfl|rfl|rfl <;> norm_num) pD56
    pD73 (by norm_num [pD69])

private def pD75 (S : Finset ℕ) (p : ℕ) (l u F G H I A B C D E : ℝ) : Prop :=
  let M := I / 2 + H / (3 * l); let K := I * l / 4 + H / 2 + G / (2 * l)
  let J := H * l / 6 + G / 2 + F / l
  p.Prime ∧ p ∉ S ∧ 0 < l ∧ 0 ≤ F ∧ 0 ≤ G ∧ 0 ≤ H ∧ 0 ≤ I ∧ I / (4 * l) ≤ E ∧ M ≤ D ∧
    K ≤ C ∧ J ≤ B ∧
    F + max 0 (G - J) * u + max 0 (H - K) * u ^ 2 + max 0 (I - M) * u ^ 3 ≤ A

private theorem pD76 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} {l u F G H I A B C D E : ℝ} (U
    : pD48 p l u) (V : pD66 S F G H I) (hk : pD75 S p l u F G H I A B C D E) (y : ℝ) (T : 1 ≤ y)
    : (smoothCount (insert p S) ⌊y⌋₊ : ℝ) ≤ pD64 A B C D E (pD41 y) := by
  rcases hk with ⟨hp, hn, R, z0, z1, z2, z3, k4, k3, k2, k1, k0⟩
  have dv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) := div_nonneg ha hb
  set O := I / (4 * l); set M := I / 2 + H / (3 * l)
  set K := I * l / 4 + H / 2 + G / (2 * l); set J := H * l / 6 + G / 2 + F / l
  have rc : 0 ≤ J ∧ 0 ≤ K ∧ 0 ≤ M ∧ 0 ≤ O :=
    ⟨add_nonneg (add_nonneg (dv (mul_nonneg z2 R.le) (by norm_num)) (by linarith)) (dv z0 R.le),
      add_nonneg (add_nonneg (dv (mul_nonneg z3 R.le) (by norm_num)) (by linarith))
        (dv z1 (by linarith)), add_nonneg (by linarith) (dv z2 (by linarith)), dv z3 (by linarith)⟩
  have st : (smoothCount (insert p S) ⌊y⌋₊ : ℝ) ≤ pD64 A J K M O (pD41 y) := by
    generalize hN : ⌊y⌋₊ = N; induction N using Nat.strong_induction_on generalizing y with
    | h n ih =>
      have y0 : 0 < y := by linarith
      have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have Q := pD43 T; rw [pD10 hS hp hn n]; by_cases g : (p : ℝ) ≤ y
      · have h1 := (one_le_div pp).mpr g
        have lt : ⌊y / (p : ℝ)⌋₊ < n := by
          rw [← hN, ← pD51 y0.le hp.one_lt.le]; exact Nat.div_lt_self (pD50 T) hp.one_lt
        have pm := pD65 A rc (pD43 h1) (by rw [pD45 y0 pp]; linarith [U.1] : _ ≤ pD41 y - l)
        have hd : pD64 A J K M O (pD41 y) - pD64 A J K M O (pD41 y - l) =
            F + G * pD41 y + H * pD41 y ^ 2 + I * pD41 y ^ 3 := by
          unfold pD64; dsimp only [J, K, M, O]; have := R.ne'; field_simp; ring
        rw [← hN, pD51 y0.le hp.one_lt.le]; push_cast; linarith [ih _ lt _ h1 rfl, V y T]
      · rw [Nat.div_eq_of_lt (lt_of_not_ge fun c => g ((by exact_mod_cast c : (p : ℝ) ≤ n).trans
          (hN ▸ Nat.floor_le y0.le))), pD2, add_zero, ← hN]
        have W := (pD44 y0 (not_le.mp g).le).trans U.2
        have mb (d a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) : d * a ≤ max 0 d * b :=
          (mul_le_mul_of_nonneg_right (le_max_right 0 d) ha).trans
            (mul_le_mul_of_nonneg_left ab (le_max_left 0 d))
        unfold pD64; linarith [V y T, mb (G - J) _ _ Q W,
          mb (H - K) _ _ (sq_nonneg _) (pow_le_pow_left₀ Q W 2),
          mb (I - M) _ _ (pow_nonneg Q 3) (pow_le_pow_left₀ Q W 3),
          mul_nonneg rc.2.2.2 (pow_nonneg Q 4)]
  have mr {a b c : ℝ} (h : a ≤ b) (w : 0 ≤ c) := mul_le_mul_of_nonneg_right h w
  have Q := pD43 T; refine st.trans ?_; unfold pD64
  linarith [mr k1 Q, mr k2 (sq_nonneg (pD41 y)), mr k3 (pow_nonneg Q 3), mr k4 (pow_nonneg Q 4)]

private theorem pD77 {S : Finset ℕ} {p0 p1 p2 p3 : ℝ}
    (h : ∀ y, 1 ≤ y → (smoothCount S ⌊y⌋₊ : ℝ) ≤ pD64 p0 p1 p2 p3 0 (pD41 y)) :
    pD66 S p0 p1 p2 p3 := fun y hy => by have t := h y hy; unfold pD64 at t; linarith

private theorem pD78 : pD66 {2, 5} (57883 / 50000) (23311 / 25000) (10811 / 50000) 0 := by
  rw [pD7 2 5]; exact pD77 (pD76 (pD4 Nat.prime_two) pD54
    (fun _ h => by rw [pD11 (pD50 h)]; push_cast; linarith [(pD52 h).2] : pD66 {2} 1 1 0 0)
        (by norm_num [pD75]))

private theorem pD79 : pD66 {2, 3, 5} 1 (52839 / 50000) (1501 / 4000) (569 / 12500) := by
  rw [pD8 2 3 5]; exact pD77 (pD76 (pD5 (by norm_num)) pD54
    pD67 (by norm_num [pD75]))

private theorem pD80 : pD66 {2, 3, 7} 1 (20143 / 20000) (33741 / 100000) (47 / 1250) := by
  rw [pD8 2 3 7]; exact pD77 (pD76 (pD5 (by norm_num)) pD55
    pD67 (by norm_num [pD75]))

private theorem pD81 : pD66 {2, 3,
    11} (62851 / 50000) (97393 / 100000) (1517 / 5000) (381 / 12500) := by
  rw [pD8 2 3 11]; exact pD77 (pD76 (pD5 (by norm_num)) pD56
    pD67 (by norm_num [pD75]))

private theorem pD82 : pD66 {2, 3,
    13} (29023 / 20000) (24191 / 25000) (47 / 160) (569 / 20000) := by
  rw [pD8 2 3 13]; exact pD77 (pD76 (pD5 (by norm_num)) pD57
    pD67 (by norm_num [pD75]))

private theorem pD83 : pD66 {2, 3,
    23} (108899 / 50000) (9617 / 10000) (337 / 1250) (117 / 5000) := by
  rw [pD8 2 3 23]; exact pD77 (pD76 (pD5 (by norm_num)) pD59
    pD67 (by norm_num [pD75]))

private theorem pD84 : pD66 {2, 5,
    7} (57883 / 50000) (49029 / 50000) (13731 / 50000) (103 / 4000) := by
  rw [pD8 2 5 7]; exact pD77 (pD76 (pD5 (by norm_num)) pD55
    pD78 (by norm_num [pD75]))

private def pD85 (m : ℕ) (U : ℝ → ℝ) : Prop := (regularCount m : ℝ) ≤ m.divisors.card * U (pD41 m)

private theorem pD86 {m : ℕ} (a m0 : ℕ) {A B C D E F G H I J : ℝ}
    (hd : pD85 m (pD64 A B C D E)) (hm : m0 ≤ m)
    (hc : 2 ^ a ≤ m0 ^ 10 ∧
      let k : ℝ := (a : ℝ) / 10; let O := J - E; let M := I - D; let K := H - C
      0 ≤ pD64 F G H I J k - pD64 A B C D E k ∧
      0 ≤ G - B + 2 * K * k + 3 * M * k ^ 2 + 4 * O * k ^ 3 ∧
      0 ≤ K + 3 * M * k + 6 * O * k ^ 2 ∧ 0 ≤ M + 4 * O * k ∧ 0 ≤ O) :
    pD85 m (pD64 F G H I J) := by
  have t : 0 ≤ pD41 m - (a : ℝ) / 10 := sub_nonneg.mpr (pD46 (by norm_num)
    (by exact_mod_cast hc.1.trans (Nat.pow_le_pow_left hm 10)))
  refine hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  set k : ℝ := (a : ℝ) / 10; set z := pD41 m - k; rcases hc.2 with ⟨c0, c1, c2, c3, c4⟩
  have : pD64 F G H I J (pD41 m) - pD64 A B C D E (pD41 m) =
      (pD64 F G H I J k - pD64 A B C D E k) +
      (G - B + 2 * (H - C) * k + 3 * (I - D) * k ^ 2 + 4 * (J - E) * k ^ 3) * z +
      (H - C + 3 * (I - D) * k + 6 * (J - E) * k ^ 2) * z ^ 2 +
      (I - D + 4 * (J - E) * k) * z ^ 3 + (J - E) * z ^ 4 := by
    dsimp only [z]; unfold pD64; ring
  linarith [mul_nonneg c1 t, mul_nonneg c2 (sq_nonneg z), mul_nonneg c3 (pow_nonneg t 3),
    mul_nonneg c4 (pow_nonneg t 4)]

private theorem pD87 {S : Finset ℕ} {m d : ℕ} {c0 c1 c2 c3 c4 : ℝ} (N : 1 ≤ m) (O : d ≤
    m.divisors.card) (Q : regularCount m ≤ smoothCount S m) (hu : ∀ y, 1 ≤ y → (smoothCount S ⌊y⌋₊
    : ℝ) ≤ pD64 (d * c0) (d * c1) (d * c2) (d * c3) (d * c4) (pD41 y)) (P : 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤
    c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4) : pD85 m (pD64 c0 c1 c2 c3 c4) := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast N
  have hL := pD43 h1; have t := hu m h1
  rw [Nat.floor_natCast, show pD64 (d * c0) (d * c1) (d * c2) (d * c3) (d * c4) (pD41 m) =
    d * pD64 c0 c1 c2 c3 c4 (pD41 m) by unfold pD64; ring] at t
  exact ((by exact_mod_cast Q : (regularCount m : ℝ) ≤ _).trans t).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast O)
      (by unfold pD64; nlinarith [sq_nonneg (pD41 m), pow_nonneg hL 3, pow_nonneg hL 4]))

private theorem pD88 {S : Finset ℕ} {m d : ℕ} {E F G H c0 c1 c2 c3 c4 : ℝ} (N : 1 ≤ m)
    (O : d ≤ m.divisors.card) (Q : regularCount m ≤ smoothCount S m) (hQ : pD66 S E F G H)
    (P : E ≤ d * c0 ∧ F ≤ d * c1 ∧ G ≤ d * c2 ∧ H ≤ d * c3 ∧
      0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4) : pD85 m (pD64 c0 c1 c2 c3 c4) :=
  pD87 N O Q (fun y hy => (hQ y hy).trans (by
    have mr {a b c : ℝ} (h : a ≤ b) (w : 0 ≤ c) := mul_le_mul_of_nonneg_right h w
    have hL := pD43 hy; unfold pD64; linarith [P.1, mr P.2.1 hL,
      mr P.2.2.1 (sq_nonneg (pD41 y)), mr P.2.2.2.1 (pow_nonneg hL 3),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) P.2.2.2.2.2.2.2.2) (pow_nonneg hL 4)]))
    P.2.2.2.2

private theorem pD89 {m A B C D a b c q d : ℕ} {l u r0 r1 r2 r3 c0 c1 c2 c3 c4 : ℝ}
    (N : 1 ≤ m) (hp : pD23 A B C D) (hS : m.primeFactors = {A, B, C, D})
    (O : d ≤ m.divisors.card) (h : a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ q ≤ D)
    (hQ : pD66 {a, b, c} r0 r1 r2 r3) (hh : pD48 q l u)
    (P : (a.Prime ∧ b.Prime ∧ c.Prime ∧ a < b ∧ b < c ∧ c < q) ∧
      (0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4) ∧
      pD75 {a, b, c} q l u r0 r1 r2 r3 (d * c0) (d * c1) (d * c2) (d * c3) (d * c4)) :
    pD85 m (pD64 c0 c1 c2 c3 c4) :=
  pD87 N O (by rw [← pD9, pD1 N, hS]; exact pD24 hp ⟨P.1.1, P.1.2.1, P.1.2.2.1,
    P.2.2.1, P.1.2.2.2.1, P.1.2.2.2.2.1, P.1.2.2.2.2.2⟩ h m)
    (pD76 (pD6 ⟨P.1.1, P.1.2.1, P.1.2.2.1⟩) hh hQ P.2.2) P.2.1

private noncomputable def pD90 : ℝ → ℝ := pD64 (193 / 1000) (311 / 2000) (79 / 2000) (0) (0)

private noncomputable def pD91 : ℝ → ℝ := pD64 (363 / 2000) (409 / 5000) (229 / 10000)
    (3 / 1250) (0)

private noncomputable def pD92 : ℝ → ℝ := pD64 (4497 / 100000) (1077 / 25000) (1583 / 100000)
    (123 / 50000) (7 / 50000)

private noncomputable def pD93 : ℝ → ℝ := pD64 (431 / 6250) (2163 / 50000) (733 / 50000)
    (41 / 20000) (3 / 25000)

private noncomputable def pD94 : ℝ → ℝ := pD64 (431 / 6250) (2163 / 50000) (733 / 50000)
    (203 / 100000) (11 / 100000)

private noncomputable def pD95 : ℝ → ℝ := pD64 (1811 / 20000) (2211 / 50000) (719 / 50000)
    (93 / 50000) (9 / 100000)

private theorem pD96 {m k dk x a b : ℕ} {rk A C D E F : ℝ} (hk : 1 ≤ k) (km : k < m) (hr : rk ≤
    regularCount k) (kd : k.divisors.card = dk) (T : pD85 m (pD64 A C D E F)) (hm : m ≤ x) (R : 1
    ≤ b) (Q : x ^ b ≤ 2 ^ a ∧ (0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F) ∧ pD64 A C D E F ((a : ℝ) / b) * dk
    < rk) : ¬ IsA301893 m := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have O := pD65 A Q.2.1 (pD43 h1) (pD47 (by linarith) R
    (by exact_mod_cast (Nat.pow_le_pow_left hm b).trans Q.1))
  have dn := Nat.cast_nonneg (α := ℝ) m.divisors.card; have kn := Nat.cast_nonneg (α := ℝ) dk
  refine pD0 hk km ?_; rw [kd]; unfold pD85 at T; exact_mod_cast
  calc (regularCount m : ℝ) * dk ≤ m.divisors.card * (pD64 A C D E F ((a : ℝ) / b) * dk) :=
        (by linarith [mul_le_mul_of_nonneg_right T kn] : _ ≤ m.divisors.card *
          (pD64 A C D E F (pD41 m) * dk)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right O kn) dn)
    _ ≤ regularCount k * m.divisors.card := by
        linarith [mul_le_mul_of_nonneg_left (Q.2.2.le.trans hr) dn]

private def pD97 (k rk dk : ℕ) : Prop := 1 ≤ k ∧ rk ≤ regularCount k ∧ k.divisors.card = dk

private theorem pD98 {m k rk dk x0 b : ℕ} {A C D E F : ℝ} (R' : 1 ≤ b)
    (T : pD85 m (pD64 A C D E F)) (R : pD97 k rk dk) (x a : ℕ)
    (Q : k ≤ x0 ∧ x ^ b ≤ 2 ^ a ∧ (0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F) ∧
      (A + C * (a / b) + D * (a / b) ^ 2 + E * (a / b) ^ 3 + F * (a / b) ^ 4) * dk <
        rk) (hn : x < m → ¬ IsA301893 m) (h0 : x0 < m) : ¬ IsA301893 m :=
  if s : m ≤ x then pD96 R.1 (Q.1.trans_lt h0) (by exact_mod_cast R.2.1) R.2.2 T s R' Q.2
  else hn (by omega)

private def pD99 (B M N O : ℕ) (G H I J K : ℝ) : Prop :=
  1 ≤ B ∧ ∀ q, q.Prime → O < q → (B * q).divisors.card = 2 * M ∧ ∀ a, 0 ≤ a →
    a ≤ pD41 (B * q : ℕ) → a * pD64 G H I J K a + N ≤ regularCount (B * q)

private theorem pD100 {B M N O : ℕ} {S : Finset ℕ} {G H I J K : ℝ} (h1 : 1 ≤ B)
    (pf : B.primeFactors = S) (dv : B.divisors.card = M) (rg : regularCount B = N)
    (O' : ∀ r ∈ S, r ≤ O) (V : pD68 S G H I J K)
    (W : 0 ≤ G ∧ 0 ≤ H ∧ 0 ≤ I ∧ 0 ≤ J ∧ 0 ≤ K) : pD99 B M N O G H I J K :=
  ⟨h1, fun q hq lq => by
    have bm := pD22 h1 hq fun d =>
      Nat.not_lt.mpr (O' q (pf ▸ Nat.mem_primeFactors.mpr ⟨hq, d, by omega⟩)) lq
    rw [pf, dv, rg] at bm; have k1 : (1 : ℝ) ≤
        (B * q : ℕ) := by exact_mod_cast Nat.mul_pos h1 hq.pos
    exact ⟨bm.1, fun a ha hL => by
      have mn := mul_le_mul hL (pD65 G W.2 ha hL)
        (by unfold pD64; nlinarith [sq_nonneg a, pow_nonneg ha 3, pow_nonneg ha 4]) (ha.trans hL)
      have t := V (B * q : ℕ) k1; rw [Nat.floor_natCast] at t
      linarith [(by exact_mod_cast bm.2 : (smoothCount S (B * q) : ℝ) + N ≤ regularCount (B * q))]⟩⟩

private theorem pD101 : pD99 210 16 68 7 (6203 / 20000) (23 / 100) (5379 / 100000)
    (399 / 100000) 0 :=
  pD100 (by norm_num) pD21.2.1.1 pD21.2.1.2 pD20.2.1
    (by intro r m; simp only [mem_insert, mem_singleton] at m; omega) pD73 (by norm_num)

private theorem pD102 : pD99 2310 32 283 11 (882 / 3125) (5157 / 25000) (67 / 1250)
    (587 / 100000) (23 / 100000) :=
  pD100 (by norm_num) pD21.2.2.1.1 pD21.2.2.1.2 pD20.2.2.1
    (by intro r m; simp only [mem_insert, mem_singleton] at m; omega) pD74 (by norm_num)

private theorem pD103 {m B M N O x0 : ℕ} {G H I J K A C D E F : ℝ}
    (U : pD99 B M N O G H I J K) (T : pD85 m (pD64 A C D E F)) (x q P a : ℕ)
    (Q : let u : ℝ := a / 10; let v : ℝ := P / 10
      B * q ≤ x0 ∧ q.Prime ∧ O < q ∧ 2 ^ P ≤ (B * q) ^ 10 ∧ x ^ 10 ≤ 2 ^ a ∧
      (0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F) ∧
      (A + C * u + D * u ^ 2 + E * u ^ 3 + F * u ^ 4) * (2 * M : ℕ) <
        v * (G + H * v + I * v ^ 2 + J * v ^ 3 + K * v ^ 4) + N)
    (hn : x < m → ¬ IsA301893 m) (h0 : x0 < m) : ¬ IsA301893 m :=
  if s : m ≤ x then pD96 (Nat.mul_pos U.1 Q.2.1.pos) (Q.1.trans_lt h0)
    ((U.2 q Q.2.1 Q.2.2.1).2 _ (div_nonneg (Nat.cast_nonneg P) (by norm_num))
      (pD46 (by norm_num : 1 ≤ 10) (by exact_mod_cast Q.2.2.2.1)))
    (U.2 q Q.2.1 Q.2.2.1).1 T s (by norm_num) Q.2.2.2.2
  else hn (by omega)

private theorem pD104 {m : ℕ} (hm : 16777216 ≤ m) (T : pD85 m pD95) : ¬ IsA301893 m := by
  set n := (m - 1) / 4620
  rcases Nat.exists_prime_lt_and_le_two_mul n (by omega) with ⟨q, hq, nq, q2⟩
  rcases pD102.2 q hq (by omega) with ⟨dv, q5⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have m2 : (m : ℝ) ≤ 2 * (2310 * q : ℕ) := by
    exact_mod_cast (by have := Nat.lt_div_mul_add (a := m - 1) (b := 4620) (by omega); omega :
      m ≤ 2 * (2310 * q))
  have Lm : (24 : ℝ) ≤ pD41 m := by
    have := pD46 (by norm_num : 1 ≤ 1) (by rw [pow_one]; exact_mod_cast hm : (2 : ℝ) ^ 24 ≤ m ^ 1)
    norm_num at this; exact this
  have Lk : pD41 m - 1 ≤ pD41 (2310 * q : ℕ) := by
    have t := pD44 (half_pos m0) (by linarith : (m : ℝ) / 2 ≤ (2310 * q : ℕ))
    rwa [pD45 m0 (by norm_num), show pD41 2 = 1 from div_self pD42.ne'] at t
  set u := pD41 m - 24; have hu : 0 ≤ u := by linarith
  have : (pD41 m - 1) * pD64 (882 / 3125) (5157 / 25000) (67 / 1250) (587 / 100000) (23 / 100000)
        (pD41 m - 1) + 283 - pD95 (pD41 m) * 64 =
      (41657 / 3125 : ℝ) + (13112111 / 100000 : ℝ) * u + (26403 / 1250 : ℝ) * u ^ 2 +
      (56917 / 50000 : ℝ) * u ^ 3 + (83 / 3125 : ℝ) * u ^ 4 + (23 / 100000 : ℝ) * u ^ 5 := by
    rw [show pD41 m = 24 + u by ring, show 24 + u - 1 = 23 + u by ring]; unfold pD95 pD64; ring
  have wn : pD95 (pD41 m) * 64 ≤ regularCount (2310 * q) := by
    nlinarith [q5 _ (by linarith) Lk, sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4,
      pow_nonneg hu 5]
  refine pD0 (Nat.mul_pos (by norm_num : 0 < 2310) hq.pos)
    (by have := Nat.div_mul_le_self (m - 1) 4620; omega) ?_
  rw [dv, show 2 * 32 = 64 by rfl]; unfold pD85 at T
  have : (regularCount m : ℝ) * 64 ≤ regularCount (2310 * q) * m.divisors.card := by
    linarith [mul_le_mul_of_nonneg_left wn (Nat.cast_nonneg (α := ℝ) m.divisors.card)]
  exact_mod_cast this

private theorem pD105 (q v : ℕ) (h : q.Prime ∧ 5 < q ∧ 30 * q < 5 ^ 6) (hv : pD12 pD13 5 6 (30 *
    q) = v) : pD97 (30 * q) (v + 18) 16 := by
  have m := pD22 (by norm_num : 1 ≤ 30) h.1 fun d => by
    have := pD21.1.1 ▸ Nat.mem_primeFactors.mpr ⟨h.1, d, by norm_num⟩
    simp only [mem_insert, mem_singleton] at this; omega
  rw [pD21.1.1, pD21.1.2, pD20.1, pD16 ⟨by norm_num, by norm_num, h.2.2, by omega⟩ hv]
    at m; exact ⟨by omega, m.2, m.1⟩

private theorem pD106 (q v : ℕ) (h : q.Prime ∧ 7 < q ∧ 210 * q < 32768) (hv : pD12 (pD12 pD13 5
    7) 7 6 (210 * q) = v) : pD97 (210 * q) (v + 68) 32 := by
  have m := pD22 (by norm_num : 1 ≤ 210) h.1 fun d => by
    have := pD21.2.1.1 ▸ Nat.mem_primeFactors.mpr ⟨h.1, d, by norm_num⟩
    simp only [mem_insert, mem_singleton] at this; omega
  rw [pD21.2.1.1, pD21.2.1.2, pD20.2.1, pD17 ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by omega, h.2.2⟩ hv] at m; exact ⟨by omega, m.2, m.1⟩

private theorem pD107 : pD97 210 68 16 := ⟨by norm_num, pD20.2.1.ge, pD21.2.1.2⟩

private theorem pD108 : pD97 2310 283 32 := ⟨by norm_num, pD20.2.2.1.ge, pD21.2.2.1.2⟩

private theorem pD109 : pD97 30030 1161 64 := ⟨by norm_num, pD20.2.2.2.ge, pD21.2.2.2⟩

private theorem pD110 : pD97 390 78 16 := pD105 13 60 (by norm_num) rfl

private theorem pD111 : pD97 510 85 16 := pD105 17 67 (by norm_num) rfl

private theorem pD112 : pD97 570 87 16 := pD105 19 69 (by norm_num) rfl

private theorem pD113 : pD97 690 93 16 := pD105 23 75 (by norm_num) rfl

private theorem pD114 : pD97 930 101 16 := pD105 31 83 (by norm_num) rfl

private theorem pD115 : pD97 1110 106 16 := pD105 37 88 (by norm_num) rfl

private theorem pD116 : pD97 1290 112 16 := pD105 43 94 (by norm_num) rfl

private theorem pD117 : pD97 1410 114 16 := pD105 47 96 (by norm_num) rfl

private theorem pD118 : pD97 3990 312 32 := pD106 19 244 (by norm_num) rfl

private theorem pD119 : pD97 6090 352 32 := pD106 29 284 (by norm_num) rfl

private theorem pD120 : pD97 6510 360 32 := pD106 31 292 (by norm_num) rfl

private theorem pD121 : pD97 9030 395 32 := pD106 43 327 (by norm_num) rfl

private theorem pD122 {m : ℕ} (h0 : 210 < m) (hh : m ≤ 1579)
    (hd : pD85 m pD92) : ¬ IsA301893 m := by
  unfold pD92 at hd
  have e {k r d x0 : ℕ} := pD98 (k := k) (rk := r) (dk := d) (x0 := x0) (by norm_num : 1 ≤ 16) hd
  exact (e pD107 449 141 (by norm_num) (e pD110 635 149 (by norm_num) (e pD112 824 155
    (by norm_num) (e pD113 939 158 (by norm_num) (e pD114 1166 163 (by norm_num)
    (e pD115 1327 166 (by norm_num) (e pD116 1512 169 (by norm_num) (e pD117 1579 170
    (by norm_num) (fun _ => by omega))))))))) h0

private theorem pD123 {m : ℕ} (h0 : 1579 < m) (hh : m ≤ 7350)
    (hd : pD85 m pD93) : ¬ IsA301893 m := by
  unfold pD93 at hd
  have e {k r d x0 : ℕ} := pD98 (k := k) (rk := r) (dk := d) (x0 := x0) (by norm_num : 1 ≤ 16) hd
  exact (e pD117 2233 178 (by norm_num) (e (pD105 73 112 (by norm_num) rfl) 3298 187
    (by norm_num) (e pD108 4096 192 (by norm_num) (e pD118 5547 199 (by norm_num) (e
    (pD106 23 262 (by norm_num) rfl) 6596 203 (by norm_num) (e pD120 7350 209 (by norm_num)
    (fun _ => by omega))))))) h0

private theorem pD124 {m : ℕ} (h0 : 7350 < m) (hh : m ≤ 30030)
    (hd : pD85 m pD94) : ¬ IsA301893 m := by
  unfold pD94 at hd
  have e {k r d x0 : ℕ} := pD98 (k := k) (rk := r) (dk := d) (x0 := x0) (by norm_num : 1 ≤ 16) hd
  exact (e pD120 9328 211 (by norm_num) (e pD121 12633 218 (by norm_num) (e (pD106 59 365
    (by norm_num) rfl) 17109 225 (by norm_num) (e (pD106 79 401 (by norm_num) rfl) 22188 231
    (by norm_num) (e (pD106 103 438 (by norm_num) rfl) 27554 236 (by norm_num) (e (pD106 131 471
    (by norm_num) rfl) 30030 241 (by norm_num) (fun _ => by omega))))))) h0

private theorem pD125 {m : ℕ} (h0 : 30030 < m) (hd : pD85 m pD95) : ¬ IsA301893 m := by
  unfold pD95 at hd
  have e {x0 : ℕ} := pD98 (x0 := x0) (by norm_num : 1 ≤ 10) hd pD109
  have f {x0 : ℕ} := pD103 (x0 := x0) pD101 hd
  have g {x0 : ℕ} := pD103 (x0 := x0) pD102 hd
  exact (e 65536 160 (by norm_num) (f 75281 311 159 162 (by norm_num) (f 86475 353 161 164
    (by norm_num) (f 99334 409 163 166 (by norm_num) (f 114104 467 165 168 (by norm_num)
    (f 131072 541 167 170 (by norm_num) (f 150562 619 169 172 (by norm_num) (f 172950 709 171 174
    (by norm_num) (f 198668 823 173 176 (by norm_num) (f 228209 941 175 178 (by norm_num)
    (f 262144 1069 177 180 (by norm_num) (f 301124 1237 179 182 (by norm_num)
    (f 345901 1433 181 184 (by norm_num) (f 397336 1637 183 186 (by norm_num)
    (f 456419 1889 185 188 (by norm_num) (f 524288 2161 187 190 (by norm_num)
    (f 602248 2477 189 192 (by norm_num) (f 741455 2861 191 195 (by norm_num)
    (f 912838 3529 194 198 (by norm_num) (f 1123835 4339 197 201 (by norm_num)
    (g 1383604 479 200 204 (by norm_num) (g 1703416 593 203 207 (by norm_num)
    (g 2247671 733 206 211 (by norm_num) (g 3178688 971 210 216 (by norm_num)
    (g 4817990 1373 215 222 (by norm_num) (g 7826848 2083 221 229 (by norm_num)
    (g 13627333 3373 228 237 (by norm_num) (g 16777216 5897 236 247 (by norm_num)
    (fun u => pD104 u.le hd))))))))))))))))))))))))))))) h0

private theorem pD126 {m : ℕ} {u0 u1 u2 u3 : ℝ} (hm : 7350 < m) (hd : pD85 m
    (pD64 u0 u1 u2 u3 0))
    (h2 : pD85 m (pD64 u0 u1 u2 u3 0) → 7351 ≤ m → pD85 m pD94)
    (h3 : pD85 m (pD64 u0 u1 u2 u3 0) → 30031 ≤ m → pD85 m pD95) : ¬ IsA301893 m :=
  if b : m ≤ 30030 then pD124 hm b (h2 hd hm) else pD125 (by omega) (h3 hd (by omega))

private theorem pD127 {m p d k rk dk : ℕ} (pf : m.primeFactors = {2, 3, p}) (hd : m.divisors.card
    = d) (v : ℕ) (hb : pD97 k rk dk) (hc : (p.Prime ∧ 3 < p ∧ m < p ^ 6 ∧ m < 32768) ∧ k < m ∧ v *
    dk ≤ rk * d) (hv : pD12 pD13 p 6 m = v) : ¬ IsA301893 m := by
  refine pD0 hb.1 hc.2.1 ?_; rw [pD1 (by omega), pf, pD16 hc.1 hv, hd, hb.2.2]
  exact hc.2.2.trans (Nat.mul_le_mul_right d hb.2.1)

private theorem pD128 {m r p d k rk dk : ℕ} (pf : m.primeFactors = {2, 3, r, p}) (hd :
    m.divisors.card = d) (v : ℕ) (hb : pD97 k rk dk) (hc : (r.Prime ∧ 3 < r ∧ p.Prime ∧ r < p ∧
    32768 ≤ r ^ 7 ∧ m < p ^ 6 ∧ m < 32768) ∧ k < m ∧ v * dk ≤ rk * d) (hv : pD12 (pD12 pD13 r 7)
    p 6 m = v) : ¬ IsA301893 m := by
  refine pD0 hb.1 hc.2.1 ?_; rw [pD1 (by omega), pf, pD17 hc.1 hv, hd, hb.2.2]
  exact hc.2.2.trans (Nat.mul_le_mul_right d hb.2.1)

private theorem pD129 {m p d : ℕ} (pf : m.primeFactors = {2, 3, p}) (hd : m.divisors.card = d) (h
    : p = 5 ∧ (d = 18 ∧ (m = 300 ∨ m = 450) ∨ d = 16 ∧ (m = 270 ∨ m = 750)) ∨ d = 12 ∧ (p = 7 ∧ m =
    294 ∨ p = 11 ∧ m = 726 ∨ p = 13 ∧ (m = 234 ∨ m = 1014) ∨ p = 17 ∧ (m = 306 ∨ m = 1734) ∨ p = 19
    ∧ (m = 228 ∨ m = 342 ∨ m = 2166))) : ¬ IsA301893 m := by
  have x {k r c : ℕ} := pD127 (k := k) (rk := r) (dk := c) pf hd
  have y (v : ℕ) := x v pD107
  rcases h with ⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩⟩
  exacts [y 55 (by norm_num) rfl, y 64 (by norm_num) rfl, y 53 (by norm_num) rfl,
    x 78 pD110 (by norm_num) rfl, y 48 (by norm_num) rfl, x 58 pD110 (by norm_num) rfl,
    y 37 (by norm_num) rfl, x 63 pD111 (by norm_num) rfl, y 40 (by norm_num) rfl,
    x 71 pD114 (by norm_num) rfl, y 34 (by norm_num) rfl, y 40 (by norm_num) rfl,
    x 74 pD114 (by norm_num) rfl]

private theorem pD130 {m r p d : ℕ} (pf : m.primeFactors = {2, 3, r, p}) (hd : m.divisors.card =
    d) (h : r = 5 ∧ p = 7 ∧ (d = 24 ∧ (m = 420 ∨ m = 630 ∨ m = 1050 ∨ m = 1470) ∨ d = 32 ∧ (m =
    1890 ∨ m = 5250 ∨ m = 10290)) ∨ r = 5 ∧ p = 11 ∧ d = 32 ∧ m = 8250 ∨ r = 7 ∧ p = 11 ∧ d = 24 ∧
    (m = 3234 ∨ m = 5082) ∨ r = 5 ∧ d = 24 ∧ (p = 11 ∧ (m = 1650 ∨ m = 3630) ∨ p = 13 ∧ (m = 1950 ∨
    m = 5070) ∨ p = 17 ∧ (m = 2550 ∨ m = 8670) ∨ p = 19 ∧ (m = 1710 ∨ m = 2850 ∨ m = 10830) ∨ p =
    23 ∧ (m = 2070 ∨ m = 3450 ∨ m = 15870))) : ¬ IsA301893 m := by
  have x {k rk dk : ℕ} := pD128 (k := k) (rk := rk) (dk := dk) pf hd
  have y (v : ℕ) := x v pD107; have z (v : ℕ) := x v pD108
  rcases h with ⟨rfl, rfl, ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl⟩ |
    ⟨rfl, rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩⟩
  exacts [y 96 (by norm_num) rfl, x 115 pD110 (by norm_num) rfl, x 145 pD114 (by norm_num) rfl,
    x 166 pD116 (by norm_num) rfl, x 183 pD113 (by norm_num) rfl, z 271 (by norm_num) rfl,
    x 343 pD119 (by norm_num) rfl, z 278 (by norm_num) rfl, z 174 (by norm_num) rfl,
    z 203 (by norm_num) rfl, x 154 pD115 (by norm_num) rfl, z 207 (by norm_num) rfl,
    x 157 pD115 (by norm_num) rfl, x 224 pD118 (by norm_num) rfl, z 165 (by norm_num) rfl,
    x 254 pD119 (by norm_num) rfl, x 138 pD113 (by norm_num) rfl, z 167 (by norm_num) rfl,
    x 267 pD120 (by norm_num) rfl, x 145 pD114 (by norm_num) rfl, z 175 (by norm_num) rfl,
    x 292 pD121 (by norm_num) rfl]

private theorem pD131 {a : ℕ} (p : ℕ) (ha : Squarefree a) (h : p.Prime ∧ ¬ p ∣ a) : Squarefree (a
    * p) := by
  intro d hd; by_cases h1 : d = 1
  · exact h1 ▸ isUnit_one
  · rcases Nat.exists_prime_and_dvd h1 with ⟨q, hq, qd⟩
    have q2 := (mul_dvd_mul qd qd).trans hd; by_cases qp : q ∣ p
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h.1).mp qp
      exact (h.2 (Nat.dvd_of_mul_dvd_mul_right h.1.pos q2)).elim
    · have c := hq.coprime_iff_not_dvd.mpr qp
      exact (hq.not_isUnit (ha q ((c.mul_left c).dvd_of_dvd_mul_right q2))).elim

private theorem pD132 {m : ℕ} (hm : m ≤ 210) (ns : ¬ Squarefree m) (ha : IsA301893 m) : m = 18 ∨ m
    = 150 := by
  have s2 := Nat.prime_two.squarefree; have s6 : Squarefree 6 := pD131 3 s2 (by norm_num)
  have k {a : ℕ} (p : ℕ) (sa : Squarefree a) (h : p.Prime ∧ ¬ p ∣ a) (n : ¬ Squarefree (a * p)) :
      a * p = 18 ∨ a * p = 150 := (n (pD131 p sa h)).elim
  have h := (a301893_initial_classification_and_small_primorials.1 m hm).mp ha
  simp only [a301893UpTo210, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  exacts [(ns squarefree_one).elim, (ns s6).elim, k 5 s2 (by norm_num) ns, Or.inl rfl,
    k 11 s2 (by norm_num) ns, k 5 s6 (by norm_num) ns, k 7 s6 (by norm_num) ns,
    k 11 s6 (by norm_num) ns, k 13 s6 (by norm_num) ns, k 17 s6 (by norm_num) ns,
    k 19 s6 (by norm_num) ns, k 23 s6 (by norm_num) ns, Or.inr rfl, k 29 s6 (by norm_num) ns,
    k 7 (pD131 5 s6 (by norm_num)) (by norm_num) ns]

private theorem pD133 : (18 : ℕ).primeFactors.card = 2 ∧ (150 : ℕ).primeFactors.card = 3 ∧
    IsA301893 18 ∧ IsA301893 150 := by
  have h18 : (18 : ℕ).primeFactors = {2, 3} := by
    rw [show 18 = 3 ^ 2 * 2 by rfl, (pD19 Nat.prime_two (by norm_num)).1 (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
  have z0 : (150 : ℕ).primeFactors = {3, 2, 5} := by
    rw [show 150 = 5 ^ 2 * 2 * 3 by rfl, (pD19 (by norm_num) (by norm_num)).1 (by norm_num),
      (pD19 Nat.prime_two (by norm_num)).1 (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
  have c := a301893_initial_classification_and_small_primorials.1
  exact ⟨by rw [h18]; norm_num, by rw [z0]; norm_num,
    (c 18 (by norm_num)).mpr (by simp [a301893UpTo210]),
    (c 150 (by norm_num)).mpr (by simp [a301893UpTo210])⟩

private theorem pD134 {m : ℕ} (hm : 210 < m) (T : m.primeFactors.card = 2) (U : ¬ Squarefree m) :
    ¬ IsA301893 m := by
  have D : 1 ≤ m := by omega
  have E (G : 390 < m) (F : pD85 m pD90) : ¬ IsA301893 m := by
    unfold pD90 at F
    have e {k r d x0 : ℕ} := pD98 (k := k) (rk := r) (dk := d) (x0 := x0) (by norm_num : 1 ≤ 16) F
    exact (e pD110 534 145 (by norm_num) (e pD111 756 153 (by norm_num) (e pD113 1069 161
      (by norm_num) (e pD114 1579 170 (by norm_num) (e pD117 2655 182 (by norm_num)
      (e pD108 7350 207 (by norm_num) (fun s => pD126 s F (fun d h => pD86 128 7351 d h
      (by norm_num [pD64])) (fun d h => pD86 148 30031 d h (by norm_num [pD64]))))))))) G
  have V {c0 c1 c2 : ℝ} (d : pD85 m (pD64 c0 c1 c2 0 0))
      (w : 210 ≤ 210 ∧ 390 ^ 16 ≤ 2 ^ 138 ∧ (0 ≤ c1 ∧ 0 ≤ c2 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0) ∧
        (c0 + c1 * (138 / 16) + c2 * (138 / 16) ^ 2 + 0 * (138 / 16) ^ 3 +
          0 * (138 / 16) ^ 4) * 16 < 68)
      (u : pD85 m pD90) : ¬ IsA301893 m :=
    pD98 (by norm_num) d pD107 390 138 w (fun g => E g u) hm
  rcases pD34 D T U with ⟨A, B, H, I, h8 | ⟨W, ub⟩⟩
  · have J : regularCount m ≤ smoothCount {2, 3} m := pD1 D ▸ I ▸ pD27 H (by norm_num)
      H.1.two_le (by have := H.1.two_le; have := H.2.2; omega) m
    exact V (pD88 D h8 J pD67 (c0 := 1 / 8) (c1 := 191 / 1520) (c2 := 3 / 76)
      (by norm_num)) (by norm_num) (pD88 D h8 J pD67 (by norm_num))
  · have q5 : 5 ≤ B := by
      have := pD32 H.2.1; have := H.1.two_le; have := H.2.2; by_contra; nlinarith
    have J := pD1 D ▸ I ▸ pD27 H (by norm_num) H.1.two_le q5 m
    exact V (pD88 D W.ge J pD78 (c0 := 193 / 1000) (c1 := 311 / 2000) (c2 := 361 / 10000)
      (by norm_num)) (by norm_num)
      (pD88 D W.ge J pD78 (by norm_num))

private theorem pD135 {m : ℕ} (G : 210 < m) (T : m.primeFactors.card = 3) (U : ¬ Squarefree m) : ¬
    IsA301893 m := by
  have D : 1 ≤ m := by omega
  have E (F : pD85 m pD91) : ¬ IsA301893 m := by
    unfold pD91 at F
    have e {k r d x0 : ℕ} := pD98 (k := k) (rk := r) (dk := d) (x0 := x0) (by norm_num : 1 ≤ 16) F
    exact (e pD107 412 139 (by norm_num) (e pD110 635 149 (by norm_num) (e pD112 861 156
      (by norm_num) (e pD113 1069 161 (by norm_num) (e pD114 1386 167 (by norm_num)
      (e pD116 1961 175 (by norm_num) (e (pD105 61 104 (by norm_num) rfl) 2655 182 (by norm_num)
      (e pD108 4466 194 (by norm_num) (e pD118 6316 202 (by norm_num) (e pD119 7350 213
      (by norm_num) (fun s => pD126 s F (fun d h => pD86 128 7351 d h (by norm_num [pD64]))
      (fun d h => pD86 148 30031 d h (by norm_num [pD64]))))))))))))) G
  rcases pD36 D T U with ⟨A, B, C, H, I, hc⟩
  have := pD32 H.1; have := pD32 H.2.1; have := pD32 H.2.2.1
  have := H.2.2.2.1; have := H.2.2.2.2
  have K {a b c : ℕ} (hq : a.Prime ∧ b.Prime ∧ c.Prime ∧ a < b ∧ b < c)
      (h : a ≤ A ∧ b ≤ B ∧ c ≤ C) : regularCount m ≤ smoothCount {a, b, c} m :=
    pD1 D ▸ I ▸ pD26 H hq h m
  rcases hc with O | ⟨P, e⟩ | ⟨Q, e⟩ | ⟨R, e⟩
  · exact E (pD88 D O (K (by norm_num) (by omega)) pD79 (by norm_num))
  · by_cases M : 7 ≤ C
    · exact E (pD88 D (by omega : 16 ≤ _) (K (by norm_num) (by omega)) pD80 (by norm_num))
    · obtain ⟨rfl, rfl, rfl⟩ : A = 2 ∧ B = 3 ∧ C = 5 := by omega
      exact pD129 I P (by rcases e with rfl | rfl | rfl <;> omega)
  · by_cases M : 7 ≤ C
    · exact E (pD88 D Q.ge (K (by norm_num) (by omega)) pD80 (by norm_num))
    · obtain ⟨rfl, rfl, rfl⟩ : A = 2 ∧ B = 3 ∧ C = 5 := by omega
      exact pD129 I Q (by rcases e with rfl | rfl | rfl <;> omega)
  · by_cases r : 23 ≤ C
    · exact E (pD88 D R.ge (K (by norm_num) (by omega)) pD83 (by norm_num))
    · by_cases N : 5 ≤ B
      · exact E (pD88 D R.ge (K (by norm_num) (by omega)) pD84 (by norm_num))
      · obtain ⟨rfl, rfl⟩ : A = 2 ∧ B = 3 := by omega
        apply pD129 I R
        rcases (by omega : C = 5 ∨ C = 7 ∨ C = 11 ∨ C = 13 ∨ C = 17 ∨ C = 19) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> rcases e with rfl | rfl | rfl <;> omega

private theorem pD136 {A F G N : ℕ} (P : pD23 A F G N) : (A = 2 ∨ 3 ≤ A) ∧ (F = 3 ∨ 5 ≤ F) ∧ (G =
    5 ∨ G = 7 ∨ G = 11 ∨ G = 13 ∨ G = 17 ∨ 19 ≤ G) ∧ (N = 7 ∨ N = 11 ∨ N = 13 ∨ N = 17 ∨ N = 19 ∨ N
    = 23 ∨ N = 29 ∨ N = 31 ∨ N = 37 ∨ N = 41 ∨ N = 43 ∨ N = 47 ∨ 53 ≤ N) ∧ A < F ∧ F < G ∧ G < N :=
    by
  rcases P.2.2.2.2 with ⟨u, v, w⟩
  have a : A = 2 ∨ 3 ≤ A := by have := pD32 P.1; omega
  have b : F = 3 ∨ 5 ≤ F := by have := pD32 P.2.1; omega
  have c : G = 5 ∨ G = 7 ∨ G = 11 ∨ G = 13 ∨ G = 17 ∨ 19 ≤ G := by
    have := pD32 P.2.2.1; omega
  exact ⟨a, b, c, by have := pD32 P.2.2.2.1; omega, u, v, w⟩

private theorem pD137 {m A F G N : ℕ} (v : ℕ) (W : m ≤ A * F * G ^ 2 * N ^ 2) (h : A = 2 ∧ F = 3 ∧
    G = 5 ∧ N ≤ v) : m ≤ 150 * v ^ 2 := by
  rcases h with ⟨rfl, rfl, rfl,
    l⟩; exact W.trans (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left l 2))

private theorem pD138 {m A F G N : ℕ} (I : 30030 < m) (P : pD23 A F G N) (S : m.primeFactors =
    {A, F, G, N}) (C : pD38 m A F G N) : ¬ IsA301893 m := by
  have := pD136 P
  have f {a b c q d : ℕ} {l u r0 r1 r2 r3 c0 c1 c2 c3 c4 : ℝ} :=
    pD89 (a := a) (b := b) (c := c) (q := q) (d := d) (l := l) (u := u) (r0 := r0) (r1 := r1)
      (r2 := r2) (r3 := r3) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
      (by omega) P S
  have Z {x : ℕ} (a : ℕ) {c0 c1 c2 c3 c4 : ℝ} (d : pD85 m (pD64 c0 c1 c2 c3 c4))
      (hx : m ≤ x) (w : 30030 ≤ 30030 ∧ x ^ 10 ≤ 2 ^ a ∧ (0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4) ∧
        (c0 + c1 * (a / 10) + c2 * (a / 10) ^ 2 + c3 * (a / 10) ^ 3 +
          c4 * (a / 10) ^ 4) * 64 < 1161) : ¬ IsA301893 m :=
    pD98 (by norm_num) d pD109 x a w (fun _ => by omega) I
  rcases C with V | ⟨V, W⟩ | ⟨V, W⟩ | ⟨V, W, _⟩ | ⟨V, W, e⟩
  · exact pD125 I (f V (by omega) pD79 pD55 (by norm_num [pD75]))
  · by_cases q : 11 ≤ N
    · exact pD125 I (f V.ge (by omega) pD79 pD56 (by norm_num [pD75]))
    · exact Z 162 (f V.ge (by omega) pD79 pD55 (by norm_num [pD75]) : pD85 m (pD64 (1 / 40)
        (663 / 25000) (1021 / 100000) (169 / 100000) (11 / 100000)))
        (pD40 W 2 3 5 7 (by omega)) (by norm_num)
  · by_cases q : 17 ≤ N
    · exact pD125 I (f (by omega : 32 ≤ _) (by omega) pD79 pD58 (by norm_num [pD75]))
    · have T : 7 ≤ G := by by_contra; have := pD137 13 W (by omega); omega
      exact pD125 I (f (by omega : 32 ≤ _) (by omega) pD80 pD56 (by norm_num [pD75]))
  · by_cases q : 17 ≤ N
    · exact pD125 I (f V.ge (by omega) pD79 pD58 (by norm_num [pD75]))
    · by_cases T : 7 ≤ G
      · exact pD125 I (f V.ge (by omega) pD80 pD56 (by norm_num [pD75]))
      · rcases (by omega : N = 7 ∨ N = 11 ∨ N = 13) with rfl | rfl | rfl
        · have := pD40 W 2 3 5 7 (by omega); omega
        · exact Z 153 (f V.ge (by omega) pD79 pD56 (by norm_num [pD75]) : pD85 m (pD64
            (3373 / 100000) (3231 / 100000) (297 / 25000) (37 / 20000) (11 / 100000)))
            (pD40 W 2 3 5 11 (by omega)) (by norm_num)
        · exact Z 161 (f V.ge (by omega) pD79 pD57 (by norm_num [pD75]) : pD85 m (pD64
            (1779 / 50000) (3219 / 100000) (233 / 20000) (177 / 100000) (1 / 10000)))
            (pD40 W 2 3 5 13 (by omega)) (by norm_num)
  · by_cases q : 53 ≤ N
    · exact pD125 I (f V.ge (by omega) pD79 pD63 (by norm_num [pD75]))
    · by_cases T : 7 ≤ G
      · by_cases q : 23 ≤ N
        · exact pD125 I (f V.ge (by omega) pD80 pD59 (by norm_num [pD75]))
        · by_cases R : 5 ≤ F
          · exact pD125 I (f V.ge (by omega) pD84 pD56 (by norm_num [pD75]))
          · have r : 13 ≤ G := by by_contra; have := pD40 W 2 3 11 19 (by omega); omega
            exact Z 152 (f V.ge (by omega) pD82 pD58 (by norm_num [pD75]) : pD85 m (pD64
              (6047 / 100000) (433 / 10000) (1227 / 100000) (1 / 625) (1 / 12500)))
              (pD40 W 2 3 17 19 (by omega)) (by norm_num)
      · by_cases q : 43 ≤ N
        · obtain ⟨rfl, rfl, rfl⟩ : A = 2 ∧ F = 3 ∧ G = 5 := by omega
          have d4 : pD85 m (pD64 (1943 / 25000) (4383 / 100000) (723 / 50000) (6 / 3125)
              (9 / 100000)) := f V.ge (by omega) pD79 pD62 (by norm_num [pD75])
          rcases (by rcases (by omega : N = 43 ∨ N = 47) with rfl | rfl <;>
            rcases e with rfl | rfl | rfl | rfl <;> omega : m = 55470 ∨ m = 66270) with rfl | rfl
          exacts [pD103 (x0 := 55230) pD101 d4 55470 263 157 158 (by norm_num)
              (fun _ => by omega) (by norm_num),
            pD103 (x0 := 65730) pD101 d4 66270 313 160 161 (by norm_num)
              (fun _ => by omega) (by norm_num)]
        · have q : 37 ≤ N := by by_contra; have := pD40 W 2 3 5 31 (by omega); omega
          exact Z 157 (f V.ge (by omega) pD79 pD61 (by norm_num [pD75]) : pD85 m (pD64
            (7487 / 100000) (2179 / 50000) (363 / 25000) (49 / 25000) (1 / 10000)))
            (pD40 W 2 3 5 41 (by omega)) (by norm_num)

private theorem pD139 {m A F G N : ℕ} (P : pD23 A F G N) (S : m.primeFactors = {A, F, G, N}) (V :
    m.divisors.card = 24) (e : pD37 m A F G N 2) (h : ¬ 7 ≤ G ∧ ¬ 29 ≤ N ∧ (N = 7 ∨ 1579 < m)) : ¬
    IsA301893 m := by
  have := pD136 P; obtain ⟨rfl, rfl, rfl⟩ : A = 2 ∧ F = 3 ∧ G = 5 := by omega
  unfold pD37 at e; apply pD130 S V
  rcases (by omega : N = 7 ∨ N = 11 ∨ N = 13 ∨ N = 17 ∨ N = 19 ∨ N = 23) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rcases e with rfl | rfl | rfl | rfl <;> omega

private theorem pD140 {m A F G N : ℕ} (O : 7350 < m) (I : m ≤ 30030) (P : pD23 A F G N) (S :
    m.primeFactors = {A, F, G, N}) (C : pD38 m A F G N) : ¬ IsA301893 m := by
  have := pD136 P; have M : 1 ≤ m := by omega
  have k {a b c q d : ℕ} {l u r0 r1 r2 r3 : ℝ} (V : d ≤ m.divisors.card)
      (h : a ≤ A ∧ b ≤ F ∧ c ≤ G ∧ q ≤ N) (Q : pD66 {a, b, c} r0 r1 r2 r3)
      (g : pD48 q l u) (w : _) : ¬ IsA301893 m := pD124 O I (pD89 M P S V h Q g w)
  by_cases d : 40 ≤ m.divisors.card
  · exact k d (by omega) pD79 pD55 (by norm_num [pD75])
  · rcases C with _ | ⟨_, _⟩ | ⟨V, W⟩ | ⟨V, _, e⟩ | ⟨V, W, e⟩
    · omega
    · omega
    · exact k V.ge (by by_contra; have := pD137 7 W (by omega); omega) pD79 pD56
        (by norm_num [pD75])
    · by_cases q : 13 ≤ N
      · exact k V.ge (by omega) pD79 pD57 (by norm_num [pD75])
      · by_cases T : 7 ≤ G
        · exact k V.ge (by omega) pD80 pD56 (by norm_num [pD75])
        · obtain ⟨rfl, rfl, rfl⟩ : A = 2 ∧ F = 3 ∧ G = 5 := by omega
          apply pD130 S V; rcases (by omega : N = 7 ∨ N = 11) with rfl | rfl <;>
            rcases e with rfl | rfl | rfl | rfl <;> omega
    · by_cases q : 29 ≤ N
      · exact k V.ge (by omega) pD79 pD60 (by norm_num [pD75])
      · by_cases R : 5 ≤ F
        · exact k V.ge (by omega) pD84 pD56 (by norm_num [pD75])
        · by_cases T : 7 ≤ G
          · by_cases r : 11 ≤ G
            · exact k V.ge (by omega) pD81 pD57 (by norm_num [pD75])
            · exact k V.ge (by by_contra; have := pD40 W 2 3 7 13 (by omega); omega)
                pD80 pD58 (by norm_num [pD75])
          · exact pD139 P S V e (by omega)

private theorem pD141 {m : ℕ} (H : 210 < m) (U : m.primeFactors.card = 4) (D : ¬ Squarefree m) : ¬
    IsA301893 m := by
  have M : 1 ≤ m := by omega
  rcases pD39 M U D with ⟨A, F, G, N, P, S, C⟩
  by_cases I : 30030 < m
  · exact pD138 I P S C
  by_cases E : 7350 < m
  · exact pD140 E (by omega) P S C
  have := pD136 P
  by_cases B : m ≤ 1579
  · by_cases d : 32 ≤ m.divisors.card
    · exact pD122 H B (pD89 M P S d (by omega) pD79 pD55 (by norm_num [pD75]))
    · obtain ⟨V, _, e⟩ : m.divisors.card = 24 ∧ m ≤ A * F * G * N ^ 2 ∧
        pD37 m A F G N 2 := by rcases C with _ | _ | _ | _ | h <;> first | exact h | omega
      by_cases q : 11 ≤ N
      · exact pD122 H B (pD89 M P S V.ge (by omega) pD79 pD56 (by norm_num [pD75]))
      · exact pD139 P S V e (by omega)
  have k {a b c q d : ℕ} {l u r0 r1 r2 r3 : ℝ} (V : d ≤ m.divisors.card)
      (h : a ≤ A ∧ b ≤ F ∧ c ≤ G ∧ q ≤ N) (Q : pD66 {a, b, c} r0 r1 r2 r3)
      (g : pD48 q l u) (w : _) : ¬ IsA301893 m :=
    pD123 (by omega) (by omega) (pD89 M P S V h Q g w)
  by_cases d : 36 ≤ m.divisors.card
  · exact k d (by omega) pD79 pD55 (by norm_num [pD75])
  · rcases C with _ | _ | _ | ⟨V, _, e⟩ | ⟨V, _, e⟩
    · omega
    · omega
    · omega
    · by_cases q : 11 ≤ N
      · exact k V.ge (by omega) pD79 pD56 (by norm_num [pD75])
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : A = 2 ∧ F = 3 ∧ G = 5 ∧ N = 7 := by omega
        exact pD130 S V (by rcases e with rfl | rfl | rfl | rfl <;> omega)
    · by_cases q : 29 ≤ N
      · exact k V.ge (by omega) pD79 pD60 (by norm_num [pD75])
      · by_cases R : 5 ≤ F
        · exact k V.ge (by omega) pD84 pD56 (by norm_num [pD75])
        · by_cases T : 7 ≤ G
          · by_cases q : 13 ≤ N
            · exact k V.ge (by omega) pD80 pD57 (by norm_num [pD75])
            · obtain ⟨rfl, rfl, rfl, rfl⟩ : A = 2 ∧ F = 3 ∧ G = 7 ∧ N = 11 := by omega
              exact pD130 S V (by rcases e with rfl | rfl | rfl | rfl <;> omega)
          · exact pD139 P S V e (by omega)

/-- Unconditional resolution of Conjecture 1 of OEIS A301893 for `omega(m) <= 2`: across all
nonsquarefree natural numbers with at most two distinct prime factors, `18 = 2 * 3 ^ 2` is the
unique member of OEIS A301893. -/
theorem a301893_nonsquarefree_omega_le_two (m : ℕ) (hω : m.primeFactors.card ≤ 2)
    (hns : ¬ Squarefree m) :
    IsA301893 m ↔ m = 18 := by
  refine ⟨fun ha => ?_, fun h => h ▸ pD133.2.2.1⟩
  by_cases h : m ≤ 210
  · rcases pD132 h hns ha with rfl | rfl; exacts [rfl, by have := pD133.2.1; omega]
  · rcases (by omega : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨
        m.primeFactors.card = 2) with h0 | h1 | h2
    · have := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp h0); omega
    · exact (regularCount_support_recurrence_and_compression.2.2.2.2.2.2.1 m h1 ha).elim
    · exact (pD134 (by omega) h2 hns ha).elim

/-- Unconditional resolution of Conjecture 1 of OEIS A301893 for `omega(m) = 3`: across all
nonsquarefree natural numbers with exactly three distinct prime factors, `150 = 2 * 3 * 5 ^ 2` is
the unique member of OEIS A301893. -/
theorem a301893_nonsquarefree_omega_three (m : ℕ) (hω : m.primeFactors.card = 3)
    (hns : ¬ Squarefree m) :
    IsA301893 m ↔ m = 150 := by
  refine ⟨fun ha => ?_, fun h => h ▸ pD133.2.2.2⟩
  by_cases h : m ≤ 210
  · rcases pD132 h hns ha with rfl | rfl; exacts [by have := pD133.1; omega, rfl]
  · exact (pD135 (by omega) hω hns ha).elim

/-- Unconditional resolution of Conjecture 1 of OEIS A301893 for `omega(m) = 4` and combined
classification for all `omega(m) <= 4`: no nonsquarefree natural number with four distinct prime
factors belongs to OEIS A301893, and a nonsquarefree `m >= 1` with `omega(m) <= 4` belongs to
OEIS A301893 if and only if `m = 18` or `m = 150`. -/
theorem a301893_nonsquarefree_omega_four_and_combined :
    (∀ m : ℕ, m.primeFactors.card = 4 → ¬ Squarefree m → ¬ IsA301893 m) ∧
    (∀ m : ℕ, 1 ≤ m → m.primeFactors.card ≤ 4 → ¬ Squarefree m →
      (IsA301893 m ↔ m = 18 ∨ m = 150)) := by
  have h4 (m : ℕ) (hw : m.primeFactors.card = 4) (hns : ¬ Squarefree m) : ¬ IsA301893 m := fun ha =>
    if h : m ≤ 210 then by
      have := pD133.1; have := pD133.2.1; rcases pD132 h hns ha with rfl | rfl <;> omega
    else pD141 (by omega) hw hns ha
  refine ⟨h4, fun m _ hω hns => ⟨fun ha => ?_, fun h => h.elim (· ▸ pD133.2.2.1) (· ▸ pD133.2.2.2)⟩⟩
  rcases (by omega : m.primeFactors.card ≤ 2 ∨ m.primeFactors.card = 3 ∨
      m.primeFactors.card = 4) with h2 | h3 | e4
  exacts [Or.inl ((a301893_nonsquarefree_omega_le_two m h2 hns).mp ha),
    Or.inr ((a301893_nonsquarefree_omega_three m h3 hns).mp ha), (h4 m e4 hns ha).elim]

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
        ¬ IsA301893 (B * p)) := by
  set k := S.card; set L := ∑ r ∈ S, Real.log (r : ℝ)
  set D := (k.factorial : ℝ) * ∏ r ∈ S, Real.log r; have hD : 0 < D := pA20 hpS
  rcases pA29 k with ⟨c, hc, M₀, _, hcp⟩
  set T := max L ((2 : ℝ) ^ (k + 1) / (D * c))
  set Q₀ := max (max (S.max' hS + 1) M₀) (⌊Real.exp T⌋₊ + 1)
  have hex : ∀ B p a, 1 ≤ B → B.primeFactors = S → p.Prime → Q₀ ≤ p → 1 ≤ a →
      ¬ IsA301893 (B * p ^ a) := fun B p a hB hBS hp hQp ha hi => by
    set m := B * p ^ a
    have pm : p ≤ m := le_trans (Nat.le_self_pow (by omega) p) (Nat.le_mul_of_pos_left _ hB)
    have hm1 : 1 ≤ m := le_trans hp.pos pm
    have pn : p ∉ S := fun h => absurd (le_max' S p h)
      (by have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQp; omega)
    have pf : m.primeFactors = insert p S := by
      rw [Nat.primeFactors_mul (by omega) (pow_ne_zero a hp.ne_zero), hBS,
        Nat.primeFactors_pow p (by omega), hp.primeFactors, union_comm, singleton_union]
    have rc : regularCount m ≤ (Nat.log p m + 1) * smoothCount S m := by
      rw [pA3 hm1, pf, pA9 _ (fun r hr => (mem_insert.mp hr).elim (· ▸ hp) (hpS r))
        (mem_insert_self p S), erase_insert pn]
      simpa using sum_le_sum fun e (_ : e ∈ range (Nat.log p m + 1)) =>
        pA7 S (Nat.div_le_self m _)
    have lp : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
    have lpm := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr pm)
    have lm : 0 < Real.log (m : ℝ) := lt_of_lt_of_le lp lpm
    have hTl := pA31 (le_trans (le_max_right _ _) hQp)
    have lc : ((Nat.log p m + 1 : ℕ) : ℝ) ≤ 2 * Real.log m / Real.log p := by
      have hl := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _)
        (show (p : ℝ) ^ Nat.log p m ≤ m by exact_mod_cast Nat.pow_log_le_self p (by omega))
      rw [Real.log_pow] at hl; rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ lp]; linarith
    have sc : (smoothCount S m : ℝ) ≤ (2 : ℝ) ^ k / D * (Real.log m) ^ k :=
      pA32 S hpS hm1 (le_trans (lt_of_le_of_lt (le_max_left _ _) hTl).le lpm)
    have rl : regularDivisorRatio m ≤
        (2 : ℝ) ^ (k + 1) / (D * Real.log p) * (Real.log m) ^ (k + 1) :=
      le_trans (le_trans (pA30 m) (by exact_mod_cast rc)) (le_trans
        (mul_le_mul lc sc (Nat.cast_nonneg _) (div_nonneg (by linarith) lp.le))
        (le_of_eq (by rw [pow_succ', pow_succ']; field_simp [lp.ne', hD.ne'])))
    have cf : (2 : ℝ) ^ (k + 1) / (D * Real.log p) < c := (div_lt_iff₀ (mul_pos hD lp)).mpr
      (by linarith [(div_lt_iff₀ (mul_pos hD hc)).mp (lt_of_le_of_lt (le_max_right _ _) hTl)])
    rcases hcp m (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hQp pm))
      with ⟨n, hn1, hnm, hcn⟩
    linarith [mul_lt_mul_of_pos_right cf (pow_pos lm (k + 1)),
      ((pA1 m).mp hi).2 n hn1 hnm]
  exact ⟨Q₀, fun B p a hB hBS hp hQp ha => hex B p a hB hBS hp hQp (by omega),
    fun B p hB hBS _ hp hQp => by simpa only [pow_one] using hex B p 1 hB hBS hp hQp le_rfl⟩

private theorem pB0 {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x h => (hd x h).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ hnn x (interior_subset hx)

private theorem pB1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 8) := by
  let P : ℝ → ℝ := fun u => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)
  let L : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u)
  have hl : ∀ x ∈ Set.Icc 0 t, HasDerivAt L (2 / (1 - x ^ 2)) x := fun x h => by
    have a : 0 < 1 + x := by linarith [h.1]
    have b : 0 < 1 - x := by linarith [h.2]
    refine ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log a.ne').sub
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log b.ne')).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]
    rw [div_sub_div _ _ a.ne' b.ne', div_eq_div_iff (mul_ne_zero a.ne' b.ne') (by nlinarith)]; ring
  have hp : ∀ x : ℝ, HasDerivAt P (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := fun x =>
    (((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).add
      ((hasDerivAt_pow 5 x).div_const 5)).add ((hasDerivAt_pow 7 x).div_const 7)).const_mul
      2).congr_deriv (by push_cast; ring)
  have hlo := pB0 (f := fun u => L u - P u) (fun x h => (hl x h).sub (hp x)) (fun x h => by
    rw [sub_nonneg, le_div_iff₀ (by nlinarith [h.1, h.2])]
    nlinarith [pow_nonneg h.1 8]) ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hhi := pB0 (f := fun u => P u + u ^ 9 / 4 - L u)
    (fun x h => ((hp x).add (((hasDerivAt_pow 9 x).div_const 4).congr_deriv
      (show _ = (9 : ℝ) * x ^ 8 / 4 by push_cast; ring))).sub (hl x h)) (fun x h => by
      rw [sub_nonneg, div_le_iff₀ (by nlinarith [h.1, h.2])]
      linarith [mul_nonneg (pow_nonneg h.1 8) (show 0 ≤ 1 - 9 * x ^ 2 by nlinarith [h.1, h.2, ht1])]
      ) ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hz : L 0 = 0 ∧ P 0 = 0 := by simp [L, P]
  dsimp only at hlo hhi; rw [hz.1, hz.2] at hlo hhi; dsimp only [L, P] at hlo hhi
  rw [Real.log_div (by linarith) (by linarith)]; exact ⟨by linarith, by linarith⟩

private theorem pB2 : (693134 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 := by
  obtain ⟨a, b⟩ := pB1 (t := 1 / 3) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at a b; exact ⟨by linarith, by linarith⟩

private theorem pB3 : 9212 / 10000 < chebyshevConst ∧ 6 / 5 * chebyshevConst < 11056 / 10000 := by
  obtain ⟨_, _⟩ := pB2; obtain ⟨a, b⟩ := pB1 (t := 1 / 5) (by norm_num) (by norm_num)
  obtain ⟨c, d⟩ := pB1 (t := 1 / 9) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at a b
  rw [show ((1 : ℝ) + 1 / 9) / (1 - 1 / 9) = 5 / 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.log_pow] at c d
  rw [show chebyshevConst = (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30 by
    unfold chebyshevConst; rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]; ring]
  push_cast at c d; exact ⟨by linarith, by linarith⟩

private theorem pB4 {i : ℕ} (hi : 1 ≤ i) :
    firstPrimes i = (range (Nat.nth Nat.Prime (i - 1) + 1)).filter Nat.Prime := by
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  ext q; simp only [firstPrimes, mem_image, mem_range, mem_filter]
  refine ⟨fun ⟨k, _, e⟩ => e ▸ ⟨Nat.lt_succ_of_le (h.monotone (by omega)),
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩,
    fun ⟨hq, hp⟩ => ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hp⟩⟩
  have := h.le_iff_le.mp (show Nat.nth Nat.Prime (Nat.count Nat.Prime q) ≤
    Nat.nth Nat.Prime (i - 1) by rw [Nat.nth_count hp]; exact Nat.le_of_lt_succ hq); omega

private theorem pB5 {i : ℕ} (hi : 1 ≤ i) :
    Real.log (primorial i : ℝ) = chebyshevTheta (Nat.nth Nat.Prime (i - 1)) := by
  unfold chebyshevTheta primorial; rw [Nat.floor_natCast, ← pB4 hi, firstPrimes,
    sum_image fun _ _ _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h,
    Nat.cast_prod, Real.log_prod fun k _ =>
      Nat.cast_ne_zero.mpr (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).ne_zero]

private noncomputable def pB6 (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n + 1)).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p

private noncomputable def pB7 (n : ℕ) : ℝ := Real.log n.factorial

private noncomputable def pB8 (n : ℕ) : ℝ :=
  pB7 n - pB7 (n / 2) - pB7 (n / 3) - pB7 (n / 5) + pB7 (n / 30)

private theorem pB9 (n : ℕ) : pB7 (n + 1) = pB7 n + Real.log ((n + 1 : ℕ) : ℝ) := by
  unfold pB7; rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul
    (by exact_mod_cast n.succ_ne_zero) (by exact_mod_cast n.factorial_ne_zero), add_comm]

private theorem pB10 : pB6 0 = 0 := sum_eq_zero fun _ h => by
  have := (mem_filter.mp h).2.two_le; have := mem_range.mp (mem_filter.mp h).1; omega

private theorem pB11 (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) :
    ∑ k ∈ Icc d (n + d - 1), f k = ∑ m ∈ range n, f (m + d) := by
  induction n with
  | zero => rw [sum_range_zero]; exact sum_eq_zero fun _ h => by have := mem_Icc.mp h; omega
  | succ k ih => rw [sum_range_succ, ← ih, show Icc d (k + 1 + d - 1) =
      insert (k + d) (Icc d (k + d - 1)) by ext; simp only [mem_insert, mem_Icc]; omega,
      sum_insert fun h => by have := mem_Icc.mp h; omega, add_comm]

private theorem pB12 (n : ℕ) (f : ℕ → ℝ) : ∑ k ∈ Icc 1 n, f k = ∑ m ∈ range n, f (m + 1) :=
  pB11 n le_rfl f

private theorem pB13 {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Icc 1 n, (if k ≤ m then (1 : ℕ) else 0) = m := by
  rw [← sum_filter, show (Icc 1 n).filter (· ≤ m) = Icc 1 m by
    ext; simp only [mem_filter, mem_Icc]; omega, sum_const, Nat.card_Icc, smul_eq_mul]; omega

private theorem pB14 {p k : ℕ} (hp : 2 ≤ p) : k < p ^ k :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp k)

private theorem pB15 (n : ℕ) : pB7 n = ∑ m ∈ Icc 1 n, pB6 (n / m) := by
  have hfac : ∀ {p : ℕ}, p.Prime → n.factorial.factorization p = ∑ k ∈ Icc 1 n, n / p ^ k := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro p hp
      rw [Nat.factorial_succ, Nat.factorization_mul n.succ_ne_zero n.factorial_ne_zero,
        Finsupp.add_apply, add_comm, ih hp,
        sum_subset (Icc_subset_Icc_right (by omega : n ≤ n + 1)) fun k hk hn => Nat.div_eq_of_lt (by
          rw [show k = n + 1 by simp only [mem_Icc] at hk hn; omega]
          exact n.lt_succ_self.trans (pB14 hp.two_le)),
        ← pB13 ((pB14 hp.two_le).le.trans
          (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n + 1) p))), ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; rw [@Nat.succ_div n (p ^ k)]
      have hi := hp.pow_dvd_iff_le_factorization (k := k) n.succ_ne_zero
      by_cases d : p ^ k ∣ n + 1
      · simp [d, hi.mp d]
      · simp [d, mt hi.mpr d]
  have z0 : pB7 n = ∑ p ∈ (range (n + 1)).filter Nat.Prime,
      (∑ k ∈ Icc 1 n, (n / p ^ k : ℕ) : ℝ) * Real.log p := by
    unfold pB7; conv_lhs => rw [← Nat.prod_factorization_pow_eq_self n.factorial_ne_zero]
    rw [Finsupp.prod, Nat.cast_prod, Real.log_prod fun p h => Nat.cast_ne_zero.mpr
      (pow_ne_zero _ fun e => by subst e; simp at h)]; simp only [Nat.cast_pow, Real.log_pow]
    rw [sum_subset (fun p h => by
      have a := (Nat.mem_primeFactors.mp (Nat.support_factorization n.factorial ▸ h)).1
      refine mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun hn : n + 1 ≤ p =>
        Finsupp.mem_support_iff.mp h ?_), a⟩
      rw [hfac a]; exact sum_eq_zero fun k hk => Nat.div_eq_of_lt
        ((by omega : n < p).trans_le (Nat.le_self_pow (by have := (mem_Icc.mp hk).1; omega) p)))
      fun _ _ h => by rw [Finsupp.notMem_support_iff.mp h, Nat.cast_zero, zero_mul]]
    exact sum_congr rfl fun p h => by rw [hfac (mem_filter.mp h).2, Nat.cast_sum]
  rw [z0, sum_congr rfl fun p hp => show (∑ k ∈ Icc 1 n, (n / p ^ k : ℕ) : ℝ) * Real.log p =
      ∑ m ∈ Icc 1 n, (∑ k ∈ Icc 1 n, if p ^ k ≤ n / m then (1 : ℕ) else 0 : ℕ) * Real.log p by
    rw [← sum_mul, ← Nat.cast_sum]; refine congrArg (· * _) (by
      push_cast; refine (sum_congr rfl fun k _ => ?_).trans sum_comm
      rw [← pB13 (Nat.div_le_self n (p ^ k)), Nat.cast_sum]; exact sum_congr rfl fun m hm => by
        simp [Nat.le_div_iff_mul_le (Nat.pow_pos (mem_filter.mp hp).2.pos),
          Nat.le_div_iff_mul_le (mem_Icc.mp hm).1, mul_comm]), sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_subset (filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.div_le_self n m))))
    fun p hp hn => by
      have hg : n / m < p := lt_of_not_ge fun h =>
        hn (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hp).2⟩)
      rw [sum_eq_zero fun k hk => if_neg (not_le_of_gt (hg.trans_le
        (Nat.le_self_pow (by have := (mem_Icc.mp hk).1; omega) p))), Nat.cast_zero, zero_mul]]
  refine sum_congr rfl fun p hp => congrArg (fun z : ℕ => (z : ℝ) * _) ?_
  obtain ⟨hr, hq⟩ := mem_filter.mp hp
  have h0 : n / m ≠ 0 := by have := hq.two_le; have := mem_range.mp hr; omega
  rw [← pB13 (((pB14 hq.two_le).le.trans (Nat.pow_log_le_self p h0)).trans
    (Nat.div_le_self n m))]
  exact sum_congr rfl fun _ _ => by simp [Nat.le_log_iff_pow_le hq.one_lt h0]

private theorem pB16 (n : ℕ) {d : ℕ} (hd : 0 < d) :
    pB7 (n / d) = ∑ m ∈ Icc 1 n, (if d ∣ m then (1 : ℝ) else 0) * pB6 (n / m) := by
  rw [pB15, show (∑ m ∈ Icc 1 n, (if d ∣ m then (1 : ℝ) else 0) * pB6 (n / m)) =
    ∑ m ∈ (Icc 1 n).filter (d ∣ ·), pB6 (n / m) by simp [sum_filter]]
  refine sum_nbij (d * ·) (fun k h => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (mem_Icc.mp h).1,
      mul_comm d k ▸ (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp h).2⟩, dvd_mul_right d k⟩)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h) (fun m hm => ?_)
    fun k _ => by rw [Nat.div_div_eq_div_mul, mul_comm d k]
  obtain ⟨hm1, k, rfl⟩ := mem_filter.mp hm; obtain ⟨h1, h2⟩ := mem_Icc.mp hm1
  exact ⟨k, mem_coe.mpr (mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1,
    (Nat.le_div_iff_mul_le hd).mpr (mul_comm d k ▸ h2)⟩), rfl⟩

private theorem pB17 (n : ℕ) (G a : ℕ → ℝ) : ∑ m ∈ range n, (G (m + 1) - G m) * a (m + 1) =
    G n * a (n + 1) - G 0 * a 1 + ∑ m ∈ range n, G (m + 1) * (a (m + 1) - a (m + 2)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

private theorem pB18 (n : ℕ) (a : ℕ → ℝ) :
    ∑ m ∈ range n, (a (m + 1) - a (m + 2)) = a 1 - a (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

private theorem pB19 (n : ℕ) : pB6 n - pB6 (n / 6) ≤ pB8 n ∧ pB8 n ≤ pB6 n := by
  let G : ℕ → ℤ := fun k => k - (k / 2 : ℕ) - (k / 3 : ℕ) - (k / 5 : ℕ) + (k / 30 : ℕ)
  have hg : ∀ k, 0 ≤ G k ∧ G k ≤ 1 ∧ (1 ≤ k → k ≤ 5 → G k = 1) := fun k => by dsimp only [G]; omega
  have heq : pB8 n = ∑ m ∈ range n,
      (G (m + 1) : ℝ) * (pB6 (n / (m + 1)) - pB6 (n / (m + 2))) := by
    unfold pB8
    rw [pB15, pB16 n (by omega), pB16 n (by omega), pB16 n (by omega), pB16 n (by omega)]
    simp only [pB12, ← sum_sub_distrib, ← sum_add_distrib]
    rw [sum_congr rfl fun m _ => show _ = ((G (m + 1) : ℝ) - G m) * pB6 (n / (m + 1)) by
        dsimp only [G]
        rw [@Nat.succ_div m 2, @Nat.succ_div m 3, @Nat.succ_div m 5, @Nat.succ_div m 30]
        push_cast; ring, pB17 n (fun k => G k) (fun k => pB6 (n / k)),
      show G 0 = 0 from rfl, Nat.div_eq_of_lt n.lt_succ_self, pB10]; simp
  have hd : ∀ m, 0 ≤ pB6 (n / (m + 1)) - pB6 (n / (m + 2)) := fun m => by
    have h : n / (m + 2) ≤ n / (m + 1) := Nat.div_le_div_left (by omega) (by omega)
    have hl : ∀ {p : ℕ}, p.Prime → 0 ≤ Real.log (p : ℝ) := fun hq =>
      Real.log_nonneg (by exact_mod_cast hq.one_le)
    exact sub_nonneg.mpr ((sum_le_sum fun _ q => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.log_mono_right h) (hl (mem_filter.mp q).2)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono (by omega)))
          fun _ q _ => mul_nonneg (Nat.cast_nonneg _) (hl (mem_filter.mp q).2)))
  rw [heq]; refine ⟨?_, (sum_le_sum fun m _ => mul_le_of_le_one_left (hd m)
    (by exact_mod_cast (hg (m + 1)).2.1)).trans ?_⟩
  · have hs := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.min_le_left n 5))
      (f := fun m => (G (m + 1) : ℝ) * (pB6 (n / (m + 1)) - pB6 (n / (m + 2))))
      fun m _ _ => mul_nonneg (by exact_mod_cast (hg (m + 1)).1) (hd m)
    rw [sum_congr rfl fun m hm => by
        rw [(hg (m + 1)).2.2 (by omega) (by have := mem_range.mp hm; omega), Int.cast_one, one_mul],
      pB18 (min n 5) (fun k => pB6 (n / k)), Nat.div_one] at hs
    rcases le_or_gt 5 n with h | h
    · rwa [show min n 5 + 1 = 6 by omega] at hs
    · rwa [show min n 5 = n by omega, Nat.div_eq_of_lt n.lt_succ_self,
        ← Nat.div_eq_of_lt (by omega : n < 6)] at hs
  · rw [pB18 n (fun k => pB6 (n / k)), Nat.div_one, Nat.div_eq_of_lt n.lt_succ_self,
      pB10, sub_zero]

private noncomputable def pB20 (u : ℝ) : ℝ := u * Real.log u - u

private theorem pB21 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * Real.log a - b * Real.log b ≤ a - b := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  rwa [Real.log_div ha.ne' hb.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hb.ne', mul_one] at h

private theorem pB22 (n : ℕ) :
    pB20 n ≤ pB7 n ∧ pB7 n ≤ pB20 n + Real.log (n + 1) + 1 := by
  have hlo : pB20 n ≤ pB7 n := by
    induction n with
    | zero => simp [pB20, pB7]
    | succ k ih =>
      rw [pB9]; rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [pB20, pB7]
      · have hp : (0 : ℝ) < k := by exact_mod_cast hk
        have := pB21 (by linarith : (0 : ℝ) < k + 1) hp
        unfold pB20 at ih ⊢; push_cast at ih ⊢; linarith
  have hhi : ∀ m : ℕ, pB7 m ≤ pB20 (m + 1) + 1 := fun m => by
    induction m with
    | zero => simp [pB20, pB7]
    | succ k ih =>
      have hk : (0 : ℝ) < k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have := pB21 hk (by linarith : (0 : ℝ) < k + 2); rw [pB9]
      unfold pB20 at ih ⊢; push_cast at ih ⊢; rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]; linarith
  refine ⟨hlo, ?_⟩; have hh := hhi n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pB20, pB7]
  · have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have := pB21 (by linarith : (0 : ℝ) < n + 1) hp; unfold pB20 at hh ⊢; linarith

private theorem pB23 {n : ℕ} (hn : 1 ≤ n) :
    |pB8 n - chebyshevConst * n| ≤ 5 * (Real.log (n + 2) + 2) := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hln := Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 2)
  have hap : ∀ d : ℕ, 1 ≤ d → |pB7 (n / d) - pB20 (n / d)| ≤ Real.log (n + 2) + 2 :=
    fun d hd => by
      set m := n / d; set u := (n : ℝ) / d; have hdp : (0 : ℝ) < d := by exact_mod_cast hd
      have hup := div_pos hnp hdp; have : u ≤ n := div_le_self hnp.le (by exact_mod_cast hd)
      have hmu : (m : ℝ) ≤ u := (le_div_iff₀ hdp).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
      have hum : u < m + 1 := (div_lt_iff₀ hdp).mpr (by
        have h := Nat.div_add_mod n d; have := Nat.mod_lt n (by omega : 0 < d)
        rw [mul_comm d m] at h; exact_mod_cast show n < (m + 1) * d by linarith)
      rw [abs_le]; rcases Nat.eq_zero_or_pos m with h0 | hp
      · have hu : u < 1 := by simpa only [h0, Nat.cast_zero, zero_add] using hum
        have h1 := pB21 zero_lt_one hup; rw [Real.log_one, mul_zero, zero_sub] at h1
        rw [show pB7 m = 0 by simp [h0, pB7]]; unfold pB20
        exact ⟨by nlinarith [Real.log_nonpos hup.le hu.le], by linarith⟩
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hp
        have hmp : (0 : ℝ) < m := by linarith
        obtain ⟨a, b⟩ := pB22 m; have := pB21 hmp hup; have := pB21 hup hmp
        have := (mul_le_of_le_one_left (Real.log_nonneg (by linarith))
          (by linarith : u - m ≤ 1)).trans (Real.log_le_log hup (by linarith : u ≤ n + 2))
        have := mul_nonneg (sub_nonneg.mpr hmu) (Real.log_nonneg hm1)
        have := Real.log_le_log (by linarith : (0 : ℝ) < m + 1) (by linarith : (m : ℝ) + 1 ≤ n + 2)
        unfold pB20 at a b ⊢; exact ⟨by linarith, by linarith⟩
  have hs : ∀ d : ℝ, 0 < d → pB20 (n / d) = pB20 n / d - Real.log d / d * n := fun d hd => by
    unfold pB20; rw [Real.log_div hnp.ne' hd.ne']; ring
  have b1 := hap 1 (by omega); rw [Nat.div_one] at b1; have b2 := hap 2 (by omega)
  have b3 := hap 3 (by omega); have b5 := hap 5 (by omega); have b6 := hap 30 (by omega)
  simp only [Nat.cast_one, Nat.cast_ofNat, abs_le] at b1 b2 b3 b5 b6 ⊢
  rw [show chebyshevConst * n = pB20 (n / 1) - pB20 (n / 2) - pB20 (n / 3) -
      pB20 (n / 5) + pB20 (n / 30) by
    rw [hs 1 (by norm_num), hs 2 (by norm_num), hs 3 (by norm_num), hs 5 (by norm_num),
      hs 30 (by norm_num), Real.log_one]; unfold chebyshevConst; ring]
  unfold pB8; exact ⟨by linarith, by linarith⟩

private theorem pB24 (n : ℕ) :
    pB6 n ≤ 6 / 5 * chebyshevConst * n + 5 * (Real.log (n + 2) + 2) * (Nat.log 6 n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have := pB3.1; have hnn := Nat.cast_nonneg (α := ℝ) n
    have he : 0 ≤ 5 * (Real.log (n + 2) + 2) := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 2)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pB10]
      simpa only [Nat.cast_zero, Nat.log_zero_right, mul_zero, zero_add, mul_one] using he
    · have hst : pB6 n ≤ pB6 (n / 6) + chebyshevConst * n + 5 * (Real.log (n + 2) + 2) := by
        linarith [(pB19 n).1, (abs_le.mp (pB23 hn)).2]
      have := Nat.cast_nonneg (α := ℝ) (Nat.log 6 n); rcases lt_or_ge n 6 with h6 | h6
      · rw [Nat.div_eq_of_lt h6, pB10] at hst; nlinarith
      · have hih := ih (n / 6) (Nat.div_lt_self hn (by omega))
        rw [show (Nat.log 6 (n / 6) : ℝ) + 1 = Nat.log 6 n by
          rw [Nat.log_div_base]; exact_mod_cast Nat.sub_add_cancel
            ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h6)] at hih
        have : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 :=
          (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self n 6)
        have := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (n / 6)])
          (by linarith : ((n / 6 : ℕ) : ℝ) + 2 ≤ n + 2)
        nlinarith

private theorem pB25 {x : ℝ} (hx : 2 ≤ x) :
    chebyshevConst * x - 75 * √x * (Real.log x) ^ 2 ≤ chebyshevTheta x ∧
    chebyshevTheta x ≤ 6 / 5 * chebyshevConst * x + 75 * (Real.log x) ^ 2 := by
  have := pB2.1; have := Real.log_le_log (by norm_num) hx
  have : 1 ≤ √x := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
  set n := ⌊x⌋₊; have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have := Nat.lt_floor_add_one x
  have hn0 : n ≠ 0 := by have : 2 ≤ n := (Nat.le_floor_iff (by linarith)).mpr hx; omega
  have : Real.log ((n : ℝ) + 2) + 2 ≤ 5 * Real.log x := by
    have h := Real.log_le_log (by linarith) (by linarith : (n : ℝ) + 2 ≤ 2 * x)
    rw [Real.log_mul (by norm_num) (by linarith)] at h; linarith
  have hlp : ∀ b : ℕ, 1 ≤ b → (Nat.log b n : ℝ) * Real.log b ≤ Real.log x := fun b hb => by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hb) _)
      ((by exact_mod_cast Nat.pow_log_le_self b hn0 : _ ≤ (n : ℝ)).trans hnx)
  have : (Nat.log 6 n : ℝ) + 1 ≤ 3 * Real.log x := by
    have h6 : (1 : ℝ) < Real.log 6 := by
      rw [show (6 : ℝ) = 2 * 2 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2)]
    have h := hlp 6 (by omega); norm_num at h; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 6 n)]
  have : chebyshevTheta x ≤ pB6 n := sum_le_sum fun p hp => by
    obtain ⟨hr, hq⟩ := mem_filter.mp hp
    have h1 : 1 ≤ Nat.log p n :=
      (Nat.le_log_iff_pow_le hq.one_lt hn0).mpr (by rw [pow_one]; have := mem_range.mp hr; omega)
    exact le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hq.one_le))
      (by exact_mod_cast h1)
  have : pB6 n - chebyshevTheta x ≤ √x * Real.log x := by
    unfold pB6 chebyshevTheta; rw [← sum_sub_distrib,
      ← sum_subset (filter_subset_filter _ (range_mono (Nat.succ_le_succ n.sqrt_le_self)))
        fun p hp hs => by
          obtain ⟨hr, hq⟩ := mem_filter.mp hp; have := mem_range.mp hr
          have hsp : n.sqrt < p := lt_of_not_ge fun h =>
            hs (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩)
          have : ¬ 2 ≤ Nat.log p n := fun h => (Nat.sqrt_lt'.mp hsp).not_ge
            (by simpa only [sq] using (Nat.le_log_iff_pow_le hq.one_lt hn0).mp h)
          have := (Nat.le_log_iff_pow_le hq.one_lt hn0).mpr (by rw [pow_one]; omega)
          rw [show Nat.log p n = 1 by omega]; simp]
    refine (sum_le_sum (g := fun _ => Real.log x) fun p hp => by
      have hq := (mem_filter.mp hp).2
      linarith [hlp p hq.one_le, Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hq.one_le)]
      ).trans ?_
    rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have hc := card_le_card (s := (range (n.sqrt + 1)).filter Nat.Prime)
      (t := (range (n.sqrt + 1)).erase 0) fun _ h =>
        mem_erase.mpr ⟨(mem_filter.mp h).2.ne_zero, (mem_filter.mp h).1⟩
    rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range, Nat.add_sub_cancel] at hc
    exact (by exact_mod_cast hc : _ ≤ (n.sqrt : ℝ)).trans ((Real.le_sqrt (Nat.cast_nonneg _)
      (by linarith)).mpr ((by exact_mod_cast Nat.sqrt_le' n : _ ≤ (n : ℝ)).trans hnx))
  have := pB3.1; have := pB3.2; refine ⟨?_, by have := pB24 n; nlinarith⟩
  have := (abs_le.mp (pB23 (by omega : 1 ≤ n))).1; have := (pB19 n).2; nlinarith

private theorem pB26 {x a : ℝ} (hx : 0 < x) (ha : 0 < a) : Real.log x ≤ x ^ a / a := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
  rw [Real.log_rpow hx] at h; rw [le_div_iff₀ ha]; linarith

private theorem pB27 (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 5 / 6) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ((chebyshevConst - 6 / 5 * chebyshevConst * κ) / 2) * x / Real.log x ≤
        (((range (⌊x⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ κ * x < p).card : ℝ) := by
  set A := chebyshevConst; set δ := A - 6 / 5 * A * κ
  have hδ : 0 < δ := by
    rw [show δ = A * (1 - 6 / 5 * κ) by ring]; exact mul_pos (by linarith [pB3.1]) (by linarith)
  set B := (19200 : ℝ) / δ; have hB : 0 < B := div_pos (by norm_num) hδ
  refine ⟨max 2 (max (2 / κ) (B ^ 4)), le_max_left _ _, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hk2 : 2 ≤ κ * x := by
    linarith [(div_le_iff₀ hκ0).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hx)]
  have hkl : κ * x ≤ x := by nlinarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  set Q := (range (⌊x⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ κ * x < p
  have hdf : chebyshevTheta x - chebyshevTheta (κ * x) ≤ Q.card * Real.log x := by
    rw [show chebyshevTheta x - chebyshevTheta (κ * x) = ∑ p ∈ Q, Real.log p by
      unfold chebyshevTheta; rw [← sum_sdiff (filter_subset_filter _
        (range_mono (Nat.succ_le_succ (Nat.floor_mono hkl)))), add_sub_cancel_right]
      congr 1; ext; simp only [Q, Finset.mem_sdiff, mem_filter, mem_range, Nat.lt_succ_iff]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, lt_of_not_ge fun h =>
        c ⟨(Nat.le_floor_iff (by linarith)).mpr h, b⟩⟩, fun ⟨a, b, c⟩ =>
        ⟨⟨a, b⟩, fun ⟨h, _⟩ => c.not_ge ((Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith)))⟩⟩]
    refine (sum_le_sum (g := fun _ => Real.log x) fun p h => ?_).trans (by simp)
    obtain ⟨hr, hp, _⟩ := mem_filter.mp h
    exact Real.log_le_log (by exact_mod_cast hp.pos)
      ((by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr) : (p : ℝ) ≤ _).trans
        (Nat.floor_le (by linarith)))
  have h8 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
    linarith [pB26 (a := 1 / 8) (by linarith : 0 < x) (by norm_num)]
  have hls := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlx.le h8 2)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 150) (Real.sqrt_nonneg x))
  rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul (by linarith),
    show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num,
    show 150 * √x * (8 ^ 2 * x ^ (1 / 4 : ℝ)) = 9600 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) by
      rw [← Real.sqrt_eq_rpow]; ring, ← Real.rpow_add (by linarith)] at hls
  have hx4 : B ≤ x ^ (1 / 4 : ℝ) := by
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul hB.le,
      show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] using Real.rpow_le_rpow
        (pow_pos hB 4).le (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx4 (by linarith : 0 ≤ δ / 2))
    (Real.rpow_nonneg (by linarith : 0 ≤ x) (1 / 2 + 1 / 4))
  rw [show δ / 2 * B = 9600 by dsimp only [B]; rw [div_mul_div_cancel₀' hδ.ne']; norm_num,
    mul_assoc (δ / 2) (x ^ (1 / 4 : ℝ)), ← Real.rpow_add (by linarith),
    show (1 / 4 : ℝ) + (1 / 2 + 1 / 4) = 1 by norm_num, Real.rpow_one] at h2
  have : (Real.log (κ * x)) ^ 2 ≤ √x * (Real.log x) ^ 2 := (pow_le_pow_left₀
    (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hkl) 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)))
  rw [div_le_iff₀ hlx]; linarith [(pB25 hx2).1, (pB25 hk2).2,
    show A * x - 6 / 5 * A * (κ * x) = δ * x by ring]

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
  exact ⟨pB3.1, pB3.2, fun _ hi => pB5 hi, ⟨75, by norm_num, fun _ => pB25⟩, pB27⟩

private theorem pB28 (r : ℝ) (N : ℕ) : (1 - r) * ∑ e ∈ range N, r ^ e = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem pB29 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    (1 - r) * ∑ e ∈ range N, (e - r / (1 - r)) * r ^ e = -N * r ^ N ∧
    (1 - r) * ∑ e ∈ range N, (e - r / (1 - r)) ^ 2 * r ^ e ≤ r / (1 - r) ^ 2 := by
  have h : 1 - r ≠ 0 := by linarith
  have h2 : (1 - r) * ∑ e ∈ range N, (e - r / (1 - r)) ^ 2 * r ^ e =
      r / (1 - r) ^ 2 - (N ^ 2 + r / (1 - r) ^ 2) * r ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; push_cast; field_simp [h]; ring
  refine ⟨by
    clear h2; induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; push_cast; field_simp [h]; ring, ?_⟩
  linarith [mul_nonneg (add_nonneg (sq_nonneg (N : ℝ)) (div_nonneg hr0.le (sq_nonneg (1 - r))))
    (pow_pos hr0 N).le]

private theorem pB30 {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ N : ℕ, N ≠ 0 ∧ r ^ N ≤ ε ∧ N * r ^ N ≤ ε := by
  set δ := r⁻¹ - 1; have hδ : 0 < δ := by linarith [(one_lt_inv₀ hr0).mpr hr1]
  set m := ⌈2 / (δ ^ 2 * ε)⌉₊ + 1
  have hb : 1 + m * δ ≤ (1 + δ) ^ m := by
    simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) m
  have hm : 2 / (δ ^ 2 * ε) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast m.pred_le)
  have hmp : (0 : ℝ) < m := by exact_mod_cast Nat.succ_pos _
  have h1 : 2 * (m : ℝ) ≤ (m * δ) ^ 2 * ε := by
    nlinarith [(div_le_iff₀ (mul_pos (sq_pos_of_pos hδ) hε)).mp hm]
  have h2 : (m * δ) ^ 2 ≤ (r ^ (2 * m))⁻¹ := by
    rw [← inv_pow, show r⁻¹ = 1 + δ by simp [δ], mul_comm 2 m, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg hmp.le hδ.le) (by linarith) 2
  have hrp := pow_pos hr0 (2 * m)
  have hN : ((2 * m : ℕ) : ℝ) * r ^ (2 * m) ≤ ε := by
    have h3 := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h2 hε.le)) hrp.le
    rw [mul_right_comm _ ε, inv_mul_cancel₀ hrp.ne', one_mul] at h3; push_cast; linarith
  exact ⟨2 * m, by omega,
    (le_mul_of_one_le_left hrp.le (by exact_mod_cast show 1 ≤ 2 * m by omega)).trans hN, hN⟩

private def pB31 (S : Finset ℕ) {N : ℕ} (e : S → Fin N) : ℕ := ∏ p : S, p.1 ^ (e p).1

private theorem pB32 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) {N : ℕ} :
    (∀ e : S → Fin N, 1 ≤ pB31 S e ∧ (pB31 S e).primeFactors ⊆ S ∧
      Real.log (pB31 S e) = ∑ p : S, (e p).1 * Real.log p.1 ∧
      ∀ α : ℝ, (pB31 S e : ℝ) ^ (-α) = ∏ p : S, ((p.1 : ℝ) ^ (-α)) ^ (e p).1) ∧
    Function.Injective (pB31 S (N := N)) := by
  have hf : ∀ (e : S → Fin N) p, (pB31 S e).factorization p.1 = (e p).1 := fun e p => by
    rw [pB31, Nat.factorization_prod fun q _ => pow_ne_zero _ (hp q.1 q.2).ne_zero]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single p (fun q _ hq => by
        rw [Nat.factorization_eq_zero_of_not_dvd fun d =>
          hq (Subtype.ext (((hp q.1 q.2).dvd_iff_eq (hp p.1 p.2).ne_one).mp d)), mul_zero])
        fun h => absurd (mem_univ p) h, (hp p.1 p.2).factorization_self, mul_one]
  refine ⟨fun e => ?_, fun a b h => funext fun p => Fin.ext (by rw [← hf a p, ← hf b p, h])⟩
  have h1 : 1 ≤ pB31 S e := one_le_prod' fun p _ => Nat.one_le_pow _ _ (hp p.1 p.2).pos
  have hl : Real.log (pB31 S e) = ∑ p : S, (e p).1 * Real.log p.1 := by
    rw [pB31, Nat.cast_prod, Real.log_prod fun p _ => Nat.cast_ne_zero.mpr
      (pow_ne_zero _ (hp p.1 p.2).ne_zero)]; simp only [Nat.cast_pow, Real.log_pow]
  refine ⟨h1, fun q hq => ?_, hl, fun α => ?_⟩
  · obtain ⟨hqp, hd, _⟩ := Nat.mem_primeFactors.mp hq; rw [pB31] at hd
    obtain ⟨p, _, h⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hd
    exact ((hp p.1 p.2).dvd_iff_eq hqp.ne_one).mp (hqp.prime.dvd_of_dvd_pow h) ▸ p.2
  · rw [Real.rpow_def_of_pos (by exact_mod_cast h1), hl, sum_mul, Real.exp_sum]
    exact prod_congr rfl fun p _ => by
      rw [Real.rpow_def_of_pos (by exact_mod_cast (hp p.1 p.2).pos), ← Real.exp_nat_mul]
      congr 1; ring

private theorem pB33 {S : Finset ℕ} {N : ℕ} (r : ℕ → ℝ) (g : S → ℕ → ℝ) :
    (∏ p ∈ S, (1 - r p)) * ∑ e : S → Fin N, ∏ p : S, g p (e p).1 * r p.1 ^ (e p).1 =
      ∏ p : S, (1 - r p.1) * ∑ k ∈ range N, g p k * r p.1 ^ k := by
  rw [← Fintype.prod_sum (fun (p : S) (k : Fin N) => g p k.1 * r p.1 ^ k.1),
    ← prod_coe_sort S (fun p => 1 - r p), ← prod_mul_distrib]
  exact prod_congr rfl fun p _ =>
    congrArg _ (Fin.sum_univ_eq_sum_range (fun k => g p k * r p.1 ^ k) N)

private theorem pB34 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) {α : ℝ} (hα : 0 < α) :
    Real.exp (smoothCumulant S α) = ∏ p ∈ S, (1 - (p : ℝ) ^ (-α))⁻¹ ∧
    ∀ p ∈ S, 0 < (p : ℝ) ^ (-α) ∧ (p : ℝ) ^ (-α) < 1 := by
  have hr : ∀ p ∈ S, 0 < (p : ℝ) ^ (-α) ∧ (p : ℝ) ^ (-α) < 1 := fun p h =>
    ⟨Real.rpow_pos_of_pos (by exact_mod_cast (hp p h).pos) _,
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (hp p h).one_lt) (by linarith)⟩
  refine ⟨?_, hr⟩; unfold smoothCumulant; rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_congr rfl fun p h => by rw [Real.exp_neg, Real.exp_log (by linarith [(hr p h).2])]

private theorem pB35 {p : ℝ} (hp : 1 < p) {α : ℝ} (hα : 0 < α) :
    p ^ (-α) / (1 - p ^ (-α)) = 1 / (p ^ α - 1) ∧
    p ^ (-α) / (1 - p ^ (-α)) ^ 2 = p ^ α / (p ^ α - 1) ^ 2 := by
  have h := Real.one_lt_rpow hp hα
  have h1 : 1 - (p ^ α)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ h]
  have h2 : p ^ α - 1 ≠ 0 := by linarith
  have h3 : p ^ α ≠ 0 := by linarith
  rw [Real.rpow_neg (by linarith) α]; exact ⟨by field_simp [h1, h2, h3], by field_simp [h1, h2, h3]⟩

private theorem pB36 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (x : ℕ) (hx : 1 ≤ x) (α : ℝ)
    (hα : 0 < α) : (smoothCount S x : ℝ) ≤ Real.exp (α * Real.log x + smoothCumulant S α) := by
  obtain ⟨he, hr⟩ := pB34 hp hα; obtain ⟨hb, hi⟩ := pB32 hp (N := x + 1)
  set A := (Icc 1 x).filter fun k : ℕ => k.primeFactors ⊆ S
  have hxp : (0 : ℝ) < x := by exact_mod_cast hx
  rw [Real.exp_add, he, mul_comm α, ← Real.rpow_def_of_pos hxp]
  refine (show (A.card : ℝ) ≤ x ^ α * ∑ k ∈ A, (k : ℝ) ^ (-α) by
    rw [mul_sum, show (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) by simp]; refine sum_le_sum fun k hk => ?_
    obtain ⟨a, b⟩ := mem_Icc.mp (mem_filter.mp hk).1; have hkp : (0 : ℝ) < k := by exact_mod_cast a
    rw [Real.rpow_neg hkp.le]; exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hkp α)).mpr
      (by simpa using Real.rpow_le_rpow hkp.le (by exact_mod_cast b) hα.le)).trans
    (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (t := univ.image (pB31 S (N := x + 1))) (fun k hk => ?_)
      fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg k) _).trans ?_) (Real.rpow_nonneg hxp.le α))
  · obtain ⟨h1, h2⟩ := mem_filter.mp hk; obtain ⟨a, b⟩ := mem_Icc.mp h1
    refine mem_image.mpr ⟨fun p => ⟨k.factorization p.1, Nat.lt_succ_of_le
      (((pB14 (hp p.1 p.2).two_le).le.trans
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p.1))).trans b)⟩, mem_univ _, ?_⟩
    rw [pB31, prod_coe_sort S (fun p => p ^ k.factorization p),
      ← prod_subset (Nat.support_factorization k ▸ h2)
        fun _ _ h => by rw [Finsupp.notMem_support_iff.mp h, pow_zero]]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  · rw [sum_image fun _ _ _ _ h => hi h, sum_congr rfl fun e _ => (hb e).2.2.2 α,
      ← Fintype.prod_sum (fun (p : S) (k : Fin (x + 1)) => ((p.1 : ℝ) ^ (-α)) ^ k.1),
      prod_congr rfl fun p _ =>
        Fin.sum_univ_eq_sum_range (fun k => ((p.1 : ℝ) ^ (-α)) ^ k) (x + 1),
      prod_coe_sort S (fun p => ∑ k ∈ range (x + 1), ((p : ℝ) ^ (-α)) ^ k)]
    exact prod_le_prod₀ (fun p h => sum_nonneg fun k _ => pow_nonneg (hr p h).1.le k) fun p h => by
      rw [← one_div, le_div_iff₀' (by linarith [(hr p h).2]), pB28]
      linarith [pow_pos (hr p h).1 (x + 1)]

private theorem pB37 {S : Finset ℕ} (hS : S.Nonempty) (hpS : ∀ p ∈ S, p.Prime)
    (x : ℕ) (hx : 1 ≤ x) (α Δ : ℝ) (hα : 0 < α) (hΔ : 0 < Δ)
    (hm : smoothMean S α + Δ ≤ Real.log x) (hv : smoothVariance S α ≤ Δ ^ 2 / 4) :
    1 / 2 * Real.exp (α * (smoothMean S α - Δ) + smoothCumulant S α) ≤ smoothCount S x := by
  set M := smoothMean S α; set K := smoothCumulant S α; obtain ⟨he, hr⟩ := pB34 hpS hα
  let r : ℕ → ℝ := fun p => (p : ℝ) ^ (-α)
  let X : ℕ → ℕ → ℝ := fun p k => (k - r p / (1 - r p)) * Real.log p
  have hcp : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hLp : 0 < ∑ p ∈ S, Real.log (p : ℝ) :=
    sum_pos (fun p h => Real.log_pos (by exact_mod_cast (hpS p h).one_lt)) hS
  obtain ⟨N, hN0, hrN, hNN⟩ := pB30 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-α))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    (lt_min (div_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < 8 * (S.card : ℝ)))
      (div_pos hΔ (by linarith : 0 < 4 * ∑ p ∈ S, Real.log (p : ℝ))))
  obtain ⟨hbp, hbi⟩ := pB32 hpS (N := N)
  have hrl : ∀ p ∈ S, r p ^ N ≤ ((2 : ℝ) ^ (-α)) ^ N := fun p h => pow_le_pow_left₀ (hr p h).1.le
    (by rw [Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) α)
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (hpS p h).two_le) hα.le)) N
  set Zi := ∏ p ∈ S, (1 - r p); have hZp : 0 < Zi := prod_pos fun p h => by linarith [(hr p h).2]
  have hZm : Zi * Real.exp K = 1 := by
    rw [he, ← prod_mul_distrib]
    exact prod_eq_one fun p h => mul_inv_cancel₀ (by linarith [(hr p h).2])
  let w : (S → Fin N) → ℝ := fun e => (pB31 S e : ℝ) ^ (-α)
  have h01 : ∀ p : S, 0 ≤ 1 - r p.1 ^ N ∧ 1 - r p.1 ^ N ≤ 1 := fun p =>
    ⟨by linarith [pow_lt_one₀ (hr p.1 p.2).1.le (hr p.1 p.2).2 hN0],
      by linarith [pow_pos (hr p.1 p.2).1 N]⟩
  have hms : 7 / 8 ≤ Zi * ∑ e, w e := by
    have hps : ∀ s : Finset ℕ, (∀ i ∈ s, 0 ≤ r i ^ N ∧ r i ^ N ≤ 1) →
        1 - ∑ i ∈ s, r i ^ N ≤ ∏ i ∈ s, (1 - r i ^ N) := fun s ha => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons q u _ ih =>
        rw [sum_cons, prod_cons]; have := ha q (mem_cons_self q u)
        nlinarith [mul_le_mul_of_nonneg_left (ih fun i h => ha i (mem_cons_of_mem h))
          (by linarith : 0 ≤ 1 - r q ^ N), sum_nonneg fun i h => (ha i (mem_cons_of_mem h)).1]
    have hq := pB33 (S := S) (N := N) r (fun _ _ => 1); simp only [one_mul, pB28] at hq
    rw [sum_congr rfl fun e _ => (hbp e).2.2.2 α, hq, prod_coe_sort S (fun p => 1 - r p ^ N)]
    have : ∑ p ∈ S, r p ^ N ≤ 1 / 8 :=
      (sum_le_sum fun p h => (hrl p h).trans (hrN.trans (min_le_left _ _))).trans
        (le_of_eq (by rw [sum_const, nsmul_eq_mul]; field_simp [hcp.ne']))
    linarith [hps S fun p h => ⟨pow_nonneg (hr p h).1.le N, by linarith [(h01 ⟨p, h⟩).1]⟩]
  let t : ℕ → ℝ := fun p => N * r p ^ N * Real.log p
  have htn : ∀ p ∈ S, 0 ≤ t p := fun p h => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg N) (pow_pos (hr p h).1 N).le)
    (Real.log_nonneg (by exact_mod_cast (hpS p h).one_le))
  have hm2 : Zi * ∑ e, (Real.log (pB31 S e) - M) ^ 2 * w e ≤
      smoothVariance S α + (∑ p ∈ S, t p) ^ 2 := by
    have hd : ∀ e, Real.log (pB31 S e) - M = ∑ p : S, X p.1 (e p).1 := fun e => by
      rw [(hbp e).2.2.1]; dsimp only [M]; rw [smoothMean, ← sum_coe_sort S, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by
        dsimp only [X, r]; rw [(pB35 (by exact_mod_cast (hpS p.1 p.2).one_lt) hα).1]; ring
    rw [sum_congr rfl fun e _ => show (Real.log (pB31 S e) - M) ^ 2 * w e =
        ∑ a : S, ∑ b : S, X a.1 (e a).1 * X b.1 (e b).1 * w e by
      rw [hd e, sq, sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by rw [mul_sum, sum_mul],
      sum_comm, sum_congr rfl fun _ _ => sum_comm, mul_sum, sum_congr rfl fun _ _ => mul_sum _ _ _]
    let v : ℕ → ℝ := fun p => p ^ α * (Real.log p) ^ 2 / (p ^ α - 1) ^ 2
    refine (sum_le_sum fun a _ => sum_le_sum
      (g := fun b => (if a = b then v a.1 else 0) + t a.1 * t b.1) fun b _ => ?_).trans ?_
    · let g : S → ℕ → ℝ := fun p k => (if p = a then X a.1 k else 1) * if p = b then X b.1 k else 1
      rw [show Zi * ∑ e, X a.1 (e a).1 * X b.1 (e b).1 * w e =
          ∏ p : S, (1 - r p.1) * ∑ k ∈ range N, g p k * r p.1 ^ k by
        rw [← pB33 r g]; refine congrArg (Zi * ·) (sum_congr rfl fun e _ => ?_)
        rw [prod_mul_distrib, ← (hbp e).2.2.2 α]; dsimp only [g, w]
        rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']; simp,
        ← mul_prod_erase univ _ (mem_univ a)]
      have hpr : ∀ U : Finset S, a ∉ U → b ∉ U →
          ∏ p ∈ U, (1 - r p.1) * ∑ k ∈ range N, g p k * r p.1 ^ k ≤ 1 := fun U h1 h2 => by
        have hg : ∀ p ∈ U, 1 - r p.1 ^ N = (1 - r p.1) * ∑ k ∈ range N, g p k * r p.1 ^ k :=
          fun p h => by simp [g, show p ≠ a from fun e => h1 (e ▸ h),
            show p ≠ b from fun e => h2 (e ▸ h), pB28]
        exact prod_le_one₀ (fun p h => hg p h ▸ (h01 p).1) fun p h => hg p h ▸ (h01 p).2
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl]
        have hh := (mul_le_mul_of_nonneg_right (pB29 (hr a.1 a.2).1 (hr a.1 a.2).2 N).2
          (sq_nonneg (Real.log a.1))).trans (le_of_eq (by
            rw [(pB35 (by exact_mod_cast (hpS a.1 a.2).one_lt) hα).2, div_mul_eq_mul_div]))
        rw [show ((1 - r a.1) * ∑ k ∈ range N, (k - r a.1 / (1 - r a.1)) ^ 2 * r a.1 ^ k) *
            (Real.log a.1) ^ 2 = (1 - r a.1) * ∑ k ∈ range N, g a k * r a.1 ^ k by
          rw [mul_sum, mul_sum, sum_mul]
          exact sum_congr rfl fun _ _ => by simp only [g, if_true, X]; ring] at hh
        have hnn : 0 ≤ (1 - r a.1) * ∑ k ∈ range N, g a k * r a.1 ^ k :=
          mul_nonneg (by linarith [(hr a.1 a.2).2]) (sum_nonneg fun k _ =>
            mul_nonneg (mul_self_nonneg _) (pow_pos (hr a.1 a.2).1 k).le)
        linarith [mul_le_of_le_one_right hnn
          (hpr (univ.erase a) (notMem_erase _ _) (notMem_erase _ _)),
          mul_nonneg (htn a.1 a.2) (htn a.1 a.2)]
      · rw [if_neg hab, zero_add, ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)]
        have h1 : ∀ q : S, (1 - r q.1) * ∑ k ∈ range N, X q.1 k * r q.1 ^ k = -t q.1 := fun q => by
          have := congrArg (· * Real.log q.1) (pB29 (hr q.1 q.2).1 (hr q.1 q.2).2 N).1
          rw [mul_sum, sum_mul] at this; rw [mul_sum]
          exact (Eq.trans (sum_congr rfl fun _ _ => by dsimp only [X]; ring) this).trans
            (by dsimp only [t]; ring)
        simp only [g, if_true, if_neg hab, if_neg (Ne.symm hab), mul_one, one_mul, h1]
        linarith [mul_le_of_le_one_right (mul_nonneg (htn a.1 a.2) (htn b.1 b.2))
          (hpr ((univ.erase a).erase b) (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
            (notMem_erase _ _))]
    · simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
      rw [sum_coe_sort S v, sq, ← sum_coe_sort S t, sum_mul]
      exact le_of_eq (congrArg _ (sum_congr rfl fun _ _ => (mul_sum _ _ _).symm))
  have hts : ∑ p ∈ S, t p ≤ Δ / 4 := (sum_le_sum fun p h => mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hrl p h) (Nat.cast_nonneg N)).trans (hNN.trans (min_le_right _ _)))
    (Real.log_nonneg (by exact_mod_cast (hpS p h).one_le))).trans
      (le_of_eq (by rw [← mul_sum]; field_simp [hLp.ne']))
  have : (∑ p ∈ S, t p) ^ 2 ≤ Δ ^ 2 / 8 := by nlinarith [sum_nonneg htn]
  let g : (S → Fin N) → ℝ := fun e => Real.log (pB31 S e) - M
  have hwn : ∀ e, 0 ≤ w e := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have : Zi * ∑ e ∈ univ.filter (fun e => ¬ |g e| ≤ Δ), w e ≤ 3 / 8 := by
    have h1 : Δ ^ 2 * ∑ e ∈ univ.filter (fun e => ¬ |g e| ≤ Δ), w e ≤ ∑ e, g e ^ 2 * w e := by
      rw [mul_sum]; refine (sum_le_sum fun e h => mul_le_mul_of_nonneg_right
        (sq_abs (g e) ▸ pow_le_pow_left₀ hΔ.le (lt_of_not_ge (mem_filter.mp h).2).le 2)
        (hwn e)).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
          mul_nonneg (sq_nonneg _) (hwn e))
    nlinarith [mul_le_mul_of_nonneg_left h1 hZp.le, sq_pos_of_pos hΔ]
  rw [← sum_filter_add_sum_filter_not univ (fun e => |g e| ≤ Δ) w, mul_add] at hms
  set E := α * (M - Δ)
  have hgw : ∑ e ∈ univ.filter (fun e => |g e| ≤ Δ), w e ≤ smoothCount S x * Real.exp (-E) := by
    refine (sum_le_sum (g := fun _ => Real.exp (-E)) fun e h => ?_).trans ?_
    · dsimp only [w, E]; rw [Real.rpow_def_of_pos (by exact_mod_cast (hbp e).1)]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (mem_filter.mp h).2).1])
    · rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact Nat.cast_le.mpr (card_image_of_injective _ hbi ▸ card_le_card fun k hk => by
        obtain ⟨e, he', rfl⟩ := mem_image.mp hk; have := (abs_le.mp (mem_filter.mp he').2).2
        have hl := (Real.log_le_log_iff (by exact_mod_cast (hbp e).1 : (0 : ℝ) < pB31 S e)
          (by exact_mod_cast hx : (0 : ℝ) < x)).mp (by dsimp only [g] at this; linarith)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hbp e).1, by exact_mod_cast hl⟩, (hbp e).2.1⟩)
  have hf := mul_le_mul_of_nonneg_right
    ((by linarith : (1 / 2 : ℝ) ≤ Zi * ∑ e ∈ univ.filter (fun e => |g e| ≤ Δ), w e).trans
      (mul_le_mul_of_nonneg_left hgw hZp.le)) (Real.exp_pos (E + K)).le
  rw [Real.exp_add, Real.exp_neg, show Zi * (smoothCount S x * (Real.exp E)⁻¹) *
    (Real.exp E * Real.exp K) = smoothCount S x * (Zi * Real.exp K) *
      ((Real.exp E)⁻¹ * Real.exp E) by ring, hZm, inv_mul_cancel₀ (Real.exp_pos E).ne',
    mul_one, mul_one] at hf; rwa [Real.exp_add]

private theorem pB38 {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ => a ^ t) (a ^ x * Real.log a) x := by
  have h := ((hasDerivAt_id x).mul_const (Real.log a)).exp
  rw [show (fun t => Real.exp (id t * Real.log a)) = (a ^ ·) by
    ext; rw [id, Real.rpow_def_of_pos ha, mul_comm]] at h
  exact h.congr_deriv (by rw [id, Real.rpow_def_of_pos ha, mul_comm x, one_mul])

private theorem pB39 {S : Finset ℕ} (hS : S.Nonempty) (hp : ∀ p ∈ S, p.Prime) :
    StrictAntiOn (smoothMean S) (Set.Ioi 0) := fun α hα _ _ h =>
  sum_lt_sum_of_nonempty hS fun p hq => by
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hp p hq).one_lt
    exact div_lt_div_of_pos_left (Real.log_pos h1) (sub_pos.mpr (Real.one_lt_rpow h1 hα))
      (sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt h1 h) 1)

private theorem pB40 {S : Finset ℕ} (hS : S.Nonempty) (hp : ∀ p ∈ S, p.Prime)
    (T : ℝ) (hT : 0 < T) : ∃! α : ℝ, 0 < α ∧ smoothMean S α = T := by
  obtain ⟨q, hq⟩ := hS; have h1 : (1 : ℝ) < q := by exact_mod_cast (hp q hq).one_lt
  have hlq := Real.log_pos h1; set α₁ := Real.log (1 + Real.log q / T) / Real.log q
  have hα₁ : 0 < α₁ := div_pos (Real.log_pos (by linarith [div_pos hlq hT])) hlq
  have hM₁ : T ≤ smoothMean S α₁ := (show Real.log (q : ℝ) / (q ^ α₁ - 1) = T by
    rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlq.ne',
      Real.exp_log (by linarith [div_pos hlq hT]), add_sub_cancel_left, div_div_cancel₀ hlq.ne']) ▸
    single_le_sum (fun p h => div_nonneg (Real.log_nonneg (by exact_mod_cast (hp p h).one_le))
      (sub_nonneg.mpr (Real.one_le_rpow (by exact_mod_cast (hp p h).one_le) hα₁.le))) hq
  set L := ∑ p ∈ S, Real.log (p : ℝ)
  have hL : 0 < L := sum_pos (fun p h => Real.log_pos (by exact_mod_cast (hp p h).one_lt)) ⟨q, hq⟩
  set α₂ := max α₁ (Real.log (1 + L / T) / Real.log 2)
  have hα₂ : 0 < α₂ := hα₁.trans_le (le_max_left _ _)
  have hM₂ : smoothMean S α₂ ≤ T := by
    have h2 : 1 + L / T ≤ (2 : ℝ) ^ α₂ := by
      rw [← Real.exp_log (by linarith [div_pos hL hT] : 0 < 1 + L / T),
        Real.rpow_def_of_pos (by norm_num), mul_comm]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ (Real.log_pos (by norm_num))).mp (le_max_right _ _))
    have h2p : 0 < (2 : ℝ) ^ α₂ - 1 := by linarith [div_pos hL hT]
    refine (show smoothMean S α₂ ≤ L / (2 ^ α₂ - 1) by
      rw [smoothMean, div_eq_mul_inv, sum_mul]; refine sum_le_sum fun p h => ?_
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left
        (Real.log_nonneg (by exact_mod_cast (hp p h).one_le)) h2p (sub_le_sub_right
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (hp p h).two_le) hα₂.le) 1)).trans
      ((div_le_iff₀ h2p).mpr (by nlinarith [div_mul_cancel₀ L hT.ne']))
  obtain ⟨α, hm, he⟩ := intermediate_value_Icc' (f := smoothMean S) (le_max_left _ _)
    (continuousOn_finsetSum S fun p h => by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (hp p h).one_lt
      have hc : ContinuousOn (fun t : ℝ => (p : ℝ) ^ t) (Set.Icc α₁ α₂) :=
        fun t _ => (pB38 (by linarith) t).continuousAt.continuousWithinAt
      exact continuousOn_const.div (hc.sub continuousOn_const) fun t ht =>
        (sub_pos.mpr (Real.one_lt_rpow hp1 (hα₁.trans_le ht.1))).ne') ⟨hM₂, hM₁⟩
  have hα := hα₁.trans_le hm.1; have ha := pB39 ⟨q, hq⟩ hp
  refine ⟨α, ⟨hα, he⟩, fun β ⟨hβ, hb⟩ => ?_⟩; rcases lt_trichotomy β α with h | h | h
  · exact absurd (ha hβ hα h) (by rw [he, hb]; exact lt_irrefl T)
  · exact h
  · exact absurd (ha hα hβ h) (by rw [he, hb]; exact lt_irrefl T)

private theorem pB41 {S : Finset ℕ} (hS : S.Nonempty) (hp : ∀ p ∈ S, p.Prime) :
    StrictAntiOn (smoothVariance S) (Set.Ioi 0) := fun α hα β _ h =>
  sum_lt_sum_of_nonempty hS fun p hq => by
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hp p hq).one_lt
    set u := (p : ℝ) ^ α; set v := (p : ℝ) ^ β
    have := Real.one_lt_rpow h1 hα; have := Real.rpow_lt_rpow_of_exponent_lt h1 h
    rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
    linarith [mul_pos (mul_pos (by linarith : 0 < v - u) (by nlinarith : 0 < u * v - 1))
      (sq_pos_of_pos (Real.log_pos h1)), show u * (Real.log p) ^ 2 * (v - 1) ^ 2 -
        v * (Real.log p) ^ 2 * (u - 1) ^ 2 = (v - u) * (u * v - 1) * (Real.log p) ^ 2 by ring]

private theorem pB42 {S : Finset ℕ} (hS : S.Nonempty) (hp : ∀ p ∈ S, p.Prime)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    0 ≤ (β * smoothMean S α + smoothCumulant S β) - (α * smoothMean S α + smoothCumulant S α) ∧
    (β * smoothMean S α + smoothCumulant S β) - (α * smoothMean S α + smoothCumulant S α) ≤
      (smoothMean S α - smoothMean S β) ^ 2 / (2 * smoothVariance S β) := by
  set M := smoothMean S; set V := smoothVariance S
  have hdv : ∀ γ, 0 < γ → HasDerivAt (smoothCumulant S) (-M γ) γ ∧ HasDerivAt M (-V γ) γ :=
    fun γ hγ => ⟨(HasDerivAt.fun_sum fun p h => by
      have h1 : (1 : ℝ) < p := by exact_mod_cast (hp p h).one_lt
      refine (((hasDerivAt_const γ (1 : ℝ)).sub ((pB38 (by linarith : (0 : ℝ) < p) (-γ)).comp γ
        (hasDerivAt_neg γ))).log
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith))).ne').congr_deriv ?_
      dsimp only [Pi.sub_apply, Function.comp_def]
      rw [show (0 - (p : ℝ) ^ (-γ) * Real.log p * (-1)) / (1 - p ^ (-γ)) =
        p ^ (-γ) / (1 - p ^ (-γ)) * Real.log p by ring, (pB35 h1 hγ).1]; ring).neg,
      (HasDerivAt.fun_sum (u := S) fun p h => (hasDerivAt_const γ (Real.log (p : ℝ))).div
        ((pB38 (by exact_mod_cast (hp p h).pos) γ).sub (hasDerivAt_const γ 1))
        (sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast (hp p h).one_lt) hγ)).ne').congr_deriv
        (by dsimp only [Pi.sub_apply, V]; rw [smoothVariance, ← sum_neg_distrib]
            exact sum_congr rfl fun _ _ => by ring)⟩
  have hma := (pB39 hS hp).antitoneOn; have hva := (pB41 hS hp).antitoneOn
  have hβ := hα.trans_le hαβ
  have hvβ : 0 < V β := sum_pos (fun p h => by
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) β) (sq_pos_of_pos (Real.log_pos h1)))
      (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_rpow h1 hβ)))) hS
  let g : ℝ → ℝ := fun γ => γ * M α + smoothCumulant S γ
  have hdg : ∀ γ ∈ Set.Icc α β, HasDerivAt g (M α - M γ) γ := fun γ h =>
    (((hasDerivAt_id γ).mul_const _).add (hdv γ (hα.trans_le h.1)).1).congr_deriv (by ring)
  have hlo := pB0 hdg (fun γ h => sub_nonneg.mpr (hma hα (hα.trans_le h.1) h.1))
    ⟨le_rfl, hαβ⟩ ⟨hαβ, le_rfl⟩ hαβ
  let H : ℝ → ℝ := fun γ => (M α - M γ) ^ 2 / (2 * V β) - (g γ - g α)
  have hhi := pB0 (f := H) (f' := fun γ => (M α - M γ) * (V γ / V β - 1))
    (fun γ h => (((((hasDerivAt_const γ (M α)).sub (hdv γ (hα.trans_le h.1)).2).pow 2).div_const
      _).sub ((hdg γ h).sub (hasDerivAt_const γ (g α)))).congr_deriv
        (by dsimp only [Pi.sub_apply]; push_cast; field_simp [hvβ.ne']; ring))
    (fun γ h => mul_nonneg (sub_nonneg.mpr (hma hα (hα.trans_le h.1) h.1))
      (sub_nonneg.mpr ((one_le_div hvβ).mpr (hva (hα.trans_le h.1) hβ h.2))))
    ⟨le_rfl, hαβ⟩ ⟨hαβ, le_rfl⟩ hαβ
  rw [show H α = 0 by simp [H]] at hhi; dsimp only [H, g] at hlo hhi
  exact ⟨by linarith, by linarith⟩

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
        (smoothMean S α - smoothMean S β) ^ 2 / (2 * smoothVariance S β)) := by
  exact ⟨pB36 hpS, pB37 hS hpS, pB40 hS hpS, pB41 hS hpS, fun _ _ => pB42 hS hpS⟩

private theorem pB43 (k : ℕ) : k + 2 ≤ Nat.nth Nat.Prime k := by
  induction k with
  | zero => exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
  | succ n ih =>
    have : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime n.lt_succ_self; omega

private theorem pB44 (i : ℕ) (hi : 2 ≤ i) (β : ℝ) (hβ : 0 < β)
    (hM : smoothMean (firstPrimes i) β = Real.log (primorial i)) :
    2 < (Nat.nth Nat.Prime (i - 1) : ℝ) ^ β := by
  set y := Nat.nth Nat.Prime (i - 1); set c := (y : ℝ) ^ β; have hf := pB4 (by omega : 1 ≤ i)
  have : 3 ≤ y := by have := pB43 (i - 1); omega
  have hc1 : 0 < c - 1 := sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast show 1 < y by omega) hβ)
  have h2 : 2 ∈ firstPrimes i := hf ▸ mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
  have hl : Real.log (primorial i) = ∑ p ∈ firstPrimes i, Real.log (p : ℝ) := by
    rw [pB5 (by omega), chebyshevTheta, Nat.floor_natCast, ← hf]
  have ht : (∑ p ∈ firstPrimes i, Real.log (p : ℝ)) / (c - 1) < smoothMean (firstPrimes i) β := by
    rw [div_eq_mul_inv, sum_mul]; refine sum_lt_sum (fun p h => ?_) ⟨2, h2, ?_⟩
    · obtain ⟨r, q⟩ := mem_filter.mp (hf ▸ h); have h1 : (1 : ℝ) < p := by exact_mod_cast q.one_lt
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (Real.log_pos h1).le
        (sub_pos.mpr (Real.one_lt_rpow h1 hβ)) (sub_le_sub_right (Real.rpow_le_rpow (by linarith)
          (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp r)) hβ.le) 1)
    · rw [← div_eq_mul_inv]; exact div_lt_div_of_pos_left (Real.log_pos (by norm_num))
        (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hβ)) (sub_lt_sub_right
          (Real.rpow_lt_rpow (by norm_num) (by exact_mod_cast show 2 < y by omega) hβ) 1)
  have : 0 < ∑ p ∈ firstPrimes i, Real.log (p : ℝ) :=
    sum_pos (fun p h => Real.log_pos (by exact_mod_cast (mem_filter.mp (hf ▸ h)).2.one_lt)) ⟨2, h2⟩
  rw [hM, hl] at ht; nlinarith [(div_lt_iff₀ hc1).mp ht]

private theorem pB45 {c : ℝ} (hc : 2 ≤ c) : c * Real.log c / (c - 1) ^ 2 ≤ 2 * Real.log 2 := by
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
  have hl : Real.log c ≤ Real.log 2 + (c - 2) / 2 := by
    rw [show c = 2 * (c / 2) by ring, Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < c / 2)]
  linarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ c), mul_nonneg (by linarith : 0 ≤ c - 2)
    (show 0 ≤ (2 * c - 1) * Real.log 2 - c / 2 by nlinarith [pB2.1]),
    show 2 * Real.log 2 * (c - 1) ^ 2 - c * (Real.log 2 + (c - 2) / 2) =
      (c - 2) * ((2 * c - 1) * Real.log 2 - c / 2) by ring]

private theorem pB46 {y : ℕ} (hy : 1 ≤ y) :
    y - Real.log (y + 1) - 1 ≤ ∑ n ∈ Icc 1 y, Real.log ((y : ℝ) / n) ∧
    ∑ n ∈ Icc 1 y, Real.log ((y : ℝ) / n) ≤ y := by
  have hf : ∀ m : ℕ, ∑ n ∈ range m, Real.log ((n + 1 : ℕ) : ℝ) = pB7 m := fun m => by
    induction m with
    | zero => simp [pB7]
    | succ k ih => rw [sum_range_succ, ih, pB9]
  obtain ⟨a, b⟩ := pB22 y; unfold pB20 at a b
  rw [sum_congr rfl fun n h => Real.log_div (by exact_mod_cast show y ≠ 0 by omega)
      (by exact_mod_cast show n ≠ 0 by have := (mem_Icc.mp h).1; omega), sum_sub_distrib,
    sum_const, Nat.card_Icc, show y + 1 - 1 = y by omega, nsmul_eq_mul, pB12 y, hf y]
  exact ⟨by linarith, by linarith⟩

private noncomputable def pB47 (y : ℕ) (β t : ℝ) : ℝ := 1 / (t ^ β - 1) - 1 / (y ^ β - 1)
private noncomputable def pB48 (y : ℕ) (β : ℝ) : ℝ :=
  pB47 y β 2 + ∑ n ∈ Icc 2 (y - 1), pB47 y β n
private noncomputable def pB49 (y : ℕ) (β : ℝ) : ℝ :=
  ∑ p ∈ (range (y + 1)).filter Nat.Prime, pB47 y β p * Real.log p

private theorem pB50 {y : ℕ} (hy : 3 ≤ y) {β : ℝ} (hβ : 0 < β) (hc2 : 2 < (y : ℝ) ^ β) :
    pB47 y β 2 ≤ 3 * Real.log y ∧ (∀ t : ℝ, 2 ≤ t → t ≤ y → 0 ≤ pB47 y β t) ∧
    (∀ s t : ℝ, 2 ≤ s → s ≤ t → pB47 y β t ≤ pB47 y β s) ∧
    chebyshevConst * pB48 y β - 225 * √y * (Real.log y) ^ 3 ≤ pB49 y β ∧
    pB49 y β ≤ 6 / 5 * chebyshevConst * pB48 y β + 225 * (Real.log y) ^ 3 := by
  have hyp : (0 : ℝ) < y := by exact_mod_cast show 0 < y by omega
  set L := Real.log (y : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast show 1 < y by omega)
  have hanti : ∀ s t : ℝ, 2 ≤ s → s ≤ t → pB47 y β t ≤ pB47 y β s := fun s t hs hst =>
    sub_le_sub_right (one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_rpow (by linarith) hβ))
      (sub_le_sub_right (Real.rpow_le_rpow (by linarith) hst hβ.le) 1)) _
  have hfy : pB47 y β y = 0 := sub_self _
  have hf2 : pB47 y β 2 ≤ 3 * L := by
    have hβl : Real.log 2 / L < β := (div_lt_iff₀ hL).mpr
      (Real.log_rpow hyp β ▸ Real.log_lt_log (by norm_num) hc2)
    have h1 : Real.log 2 * β ≤ (2 : ℝ) ^ β - 1 := by
      rw [Real.rpow_def_of_pos (by norm_num)]; linarith [Real.add_one_le_exp (Real.log 2 * β)]
    have := pB2.1
    have h2 : (3 * L)⁻¹ < (2 : ℝ) ^ β - 1 := by
      rw [mul_inv, show (3 : ℝ)⁻¹ * L⁻¹ = (1 / 3) / L by ring]
      linarith [mul_lt_mul_of_pos_left hβl (by linarith : 0 < Real.log 2),
        div_le_div_of_nonneg_right (show (1 / 3 : ℝ) ≤ (Real.log 2) ^ 2 by nlinarith) hL.le,
        show Real.log 2 * (Real.log 2 / L) = (Real.log 2) ^ 2 / L by ring]
    exact (sub_le_self _ (one_div_nonneg.mpr (by linarith))).trans (by
      simpa only [one_div, inv_inv] using
        one_div_le_one_div_of_le (inv_pos.mpr (by linarith : 0 < 3 * L)) h2.le)
  let a : ℕ → ℝ := fun k => pB47 y β ((k + 1 : ℕ) : ℝ)
  let G : ℕ → ℝ := fun k => chebyshevTheta ((k + 1 : ℕ) : ℝ)
  have ha1 : a 1 = pB47 y β 2 := by dsimp only [a]; norm_num
  have hay : a (y - 2 + 1) = 0 := by dsimp only [a]; rw [show y - 2 + 1 + 1 = y by omega, hfy]
  have hSa : pB49 y β = ∑ m ∈ range (y - 2), G (m + 1) * (a (m + 1) - a (m + 2)) := by
    have d : ∀ m, G (m + 1) - G m = if (m + 2).Prime then Real.log (m + 2 : ℕ) else 0 := fun m => by
      dsimp only [G]; unfold chebyshevTheta
      rw [Nat.floor_natCast, Nat.floor_natCast, range_add_one, filter_insert]
      split_ifs with hp
      · rw [sum_insert fun h => by have := mem_range.mp (mem_filter.mp h).1; omega]; ring
      · exact sub_self _
    have h1 : pB49 y β = ∑ m ∈ range (y - 1), (G (m + 1) - G m) * a (m + 1) := by
      unfold pB49; rw [sum_filter, show y + 1 = 2 + (y - 1) by omega, sum_range_add,
        sum_eq_zero fun _ h => if_neg fun q => by have := q.two_le; have := mem_range.mp h; omega,
        zero_add]; refine sum_congr rfl fun m _ => ?_
      rw [add_comm 2 m, d m, ite_mul, zero_mul]; dsimp only [a]; split_ifs <;> ring
    have h0 : G 0 = 0 := sum_eq_zero fun _ h => by
      have := (mem_filter.mp h).2.two_le; have := mem_range.mp (mem_filter.mp h).1
      simp only [zero_add, Nat.cast_one, Nat.floor_one] at this; omega
    rw [h1, show y - 1 = y - 2 + 1 by omega, sum_range_succ, hay, mul_zero, add_zero,
      pB17 (y - 2) G a, h0, hay]; ring
  have z0 : ∑ m ∈ range (y - 2), (m + 2 : ℕ) * (a (m + 1) - a (m + 2)) = pB48 y β := by
    have hb := pB17 (y - 2) (fun k => (k + 1 : ℕ)) a
    simp_rw [show ∀ m : ℕ, ((m + 1 + 1 : ℕ) : ℝ) - (m + 1 : ℕ) = 1 from fun _ => by push_cast; ring,
      one_mul] at hb
    have hc := pB11 (y - 2) (by omega : 1 ≤ 2) (fun n => pB47 y β n)
    rw [show y - 2 + 2 - 1 = y - 1 by omega] at hc
    rw [hay, show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, ha1] at hb
    unfold pB48; rw [hc]; dsimp only [a] at hb ⊢; linarith
  have z1 : ∑ m ∈ range (y - 2), (a (m + 1) - a (m + 2)) = pB47 y β 2 := by
    rw [pB18 (y - 2) a, ha1, hay, sub_zero]
  have hd : ∀ m, 0 ≤ a (m + 1) - a (m + 2) := fun m => sub_nonneg.mpr
    (hanti _ _ (by exact_mod_cast show 2 ≤ m + 2 by omega)
      (by exact_mod_cast show m + 2 ≤ m + 3 by omega))
  have hbd : ∀ m ∈ range (y - 2),
      chebyshevConst * ((m + 2 : ℕ) : ℝ) - 75 * √y * L ^ 2 ≤ G (m + 1) ∧
      G (m + 1) ≤ (6 / 5 : ℝ) * chebyshevConst * ((m + 2 : ℕ) : ℝ) + 75 * L ^ 2 := fun m hm => by
    have hmy : ((m + 2 : ℕ) : ℝ) ≤ y := by
      exact_mod_cast show m + 2 ≤ y by have := mem_range.mp hm; omega
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast show 2 ≤ m + 2 by omega
    have hls := pow_le_pow_left₀ (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) hmy) 2
    have := mul_le_mul (Real.sqrt_le_sqrt hmy) hls (sq_nonneg _) (Real.sqrt_nonneg _)
    exact ⟨by linarith [(pB25 hm2).1], by linarith [(pB25 hm2).2]⟩
  refine ⟨hf2, fun t ht hty => hfy ▸ hanti t y ht hty, hanti, ?_, ?_⟩
  · have hlo : chebyshevConst * pB48 y β - 75 * √y * L ^ 2 * pB47 y β 2 ≤ pB49 y β := by
      rw [hSa, ← z0, ← z1, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_le_sum fun m hm => by
        rw [← mul_assoc chebyshevConst, ← sub_mul]
        exact mul_le_mul_of_nonneg_right (hbd m hm).1 (hd m)
    nlinarith [mul_nonneg (Real.sqrt_nonneg y) (sq_nonneg L)]
  · have hhi : pB49 y β ≤ (6 / 5 : ℝ) * chebyshevConst * pB48 y β + 75 * L ^ 2 * pB47 y β 2 := by
      rw [hSa, ← z0, ← z1, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun m hm => by
        rw [← mul_assoc ((6 / 5 : ℝ) * chebyshevConst), ← add_mul]
        exact mul_le_mul_of_nonneg_right (hbd m hm).2 (hd m)
    nlinarith [sq_nonneg L]

private theorem pB51 {c t : ℝ} (hc : 2 < c) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2500) :
    (2500 / 2501 : ℝ) * (c / (c - 1) ^ 2) * t ≤ 1 / (c * Real.exp (-t) - 1) - 1 / (c - 1) ∧
    1 / (c * Real.exp (-t) - 1) - 1 / (c - 1) ≤ (1001 / 1000 : ℝ) * (c / (c - 1) ^ 2) * t := by
  have hc1 : 0 < c - 1 := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hel := Real.add_one_le_exp (-t)
  have hdl : (1000 / 1001 : ℝ) * (c - 1) ≤ c * Real.exp (-t) - 1 := by nlinarith
  have hdp : 0 < c * Real.exp (-t) - 1 := by linarith
  have hdh : c * Real.exp (-t) - 1 ≤ c - 1 := by
    linarith [mul_le_of_le_one_right hc0 (Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0))]
  rw [div_sub_div _ _ hdp.ne' hc1.ne', show 1 * (c - 1) - (c * Real.exp (-t) - 1) * 1 =
    c * (1 - Real.exp (-t)) by ring]
  refine ⟨?_, (div_le_iff₀ (mul_pos hdp hc1)).mpr ?_⟩
  · have h1s : (2500 / 2501 : ℝ) * t ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ (1 + t)⁻¹ :=
        Real.exp_neg t ▸ inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
      have : (2500 / 2501 : ℝ) * t ≤ t / (1 + t) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
      linarith [show 1 - (1 + t)⁻¹ = t / (1 + t) by
        rw [eq_div_iff (by linarith), sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; ring]
    refine le_trans ?_ (div_le_div_of_nonneg_left (mul_nonneg hc0 (by linarith)) (mul_pos hdp hc1)
      (mul_le_mul_of_nonneg_right hdh hc1.le))
    rw [show (2500 / 2501 : ℝ) * (c / (c - 1) ^ 2) * t =
      c * (2500 / 2501 * t) / ((c - 1) * (c - 1)) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1s hc0) (mul_nonneg hc1.le hc1.le)
  · have hnn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1001 / 1000)
      (div_nonneg hc0 (sq_nonneg (c - 1)))) ht0.le
    linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - Real.exp (-t) ≤ t) hc0,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdl hc1.le) hnn,
      show (1001 / 1000 : ℝ) * (c / (c - 1) ^ 2) * t * (1000 / 1001 * (c - 1) * (c - 1)) =
        c * t by field_simp [hc1.ne']]

private theorem pB52 {y m : ℕ} (hy : 3 ≤ y) (hm : 1 ≤ m) (hmy : m + 1 ≤ y - 1)
    {β : ℝ} (hβ : 0 < β) (hc2 : 2 < (y : ℝ) ^ β) (hLb : (10 ^ 11 : ℝ) ≤ Real.log y)
    (hCL : 75 * (Real.log (y : ℝ)) ^ 2 ≤ 1 / 1000 * y)
    (her : 225 * √y * (Real.log y) ^ 3 ≤ 4 / 1000 * chebyshevConst * (y / Real.log y))
    (hmle : (m : ℝ) ≤ y / (Real.log y) ^ 3)
    (hFu : pB48 y β ≤ 1 / 500 * (y / Real.log y) + ∑ n ∈ Icc (m + 1) (y - 1), pB47 y β n)
    (hθ : 99 / 100 * chebyshevConst * y ≤ chebyshevTheta y ∧
      chebyshevTheta y ≤ 121 / 100 * chebyshevConst * y)
    (htn : ∀ n ∈ Icc (m + 1) (y - 1), 0 < β * Real.log ((y : ℝ) / n) ∧
      β * Real.log ((y : ℝ) / n) ≤ 1 / 2500 ∧
      (n : ℝ) ^ β = y ^ β * Real.exp (-(β * Real.log ((y : ℝ) / n))))
    (hSe : pB49 y β = (y ^ β - 2) / (y ^ β - 1) * chebyshevTheta y) :
    2 + 11 / 10 / Real.log y ≤ y ^ β ∧ (y : ℝ) ^ β ≤ 2 + 5 / 2 / Real.log y := by
  set c := (y : ℝ) ^ β; set L := Real.log y; set A := chebyshevConst; set T := Icc (m + 1) (y - 1)
  have hyp : (0 : ℝ) < y := by exact_mod_cast show 0 < y by omega
  have hLp : 0 < L := by linarith
  have hyl := div_pos hyp hLp; have hc1 : 0 < c - 1 := by linarith
  have hAl := pB3.1; have hAh := pB3.2; have z0 : 0 < A * (y / L) := mul_pos (by linarith) hyl
  have hβe : β = Real.log c / L := by rw [Real.log_rpow hyp β, mul_div_cancel_right₀ β hLp.ne']
  obtain ⟨_, hfnn, _, hSlo, hShi⟩ := pB50 hy hβ hc2
  have hcu : c ≤ 2 + 5 / 2 / L := by
    have hts : ∑ n ∈ T, β * Real.log ((y : ℝ) / n) ≤ β * y := by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
        (fun _ h => mem_Icc.mpr ⟨by have := (mem_Icc.mp h).1; omega,
          by have := (mem_Icc.mp h).2; omega⟩) fun n h _ =>
          Real.log_nonneg ((one_le_div (by exact_mod_cast (mem_Icc.mp h).1)).mpr
            (by exact_mod_cast (mem_Icc.mp h).2))).trans (pB46 (by omega)).2) hβ.le
    have h1 : ∑ n ∈ T, pB47 y β n ≤ 1001 / 1000 * (c / (c - 1) ^ 2) * (β * y) := le_trans
      (by rw [mul_sum]; exact sum_le_sum fun n h => by
            obtain ⟨a, b, d⟩ := htn n h; unfold pB47; rw [d]; exact (pB51 hc2 a b).2)
      (mul_le_mul_of_nonneg_left hts (mul_nonneg (by norm_num) (div_nonneg (by linarith)
        (sq_nonneg _))))
    have htl : ∑ n ∈ T, pB47 y β n ≤ 1388 / 1000 * (y / L) := h1.trans (by
      rw [hβe, show (1001 / 1000 : ℝ) * (c / (c - 1) ^ 2) * (Real.log c / L * y) =
        1001 / 1000 * (c * Real.log c / (c - 1) ^ 2) * (y / L) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [pB45 hc2.le, pB2.2]) hyl.le)
    have := le_mul_of_one_le_left (pow_nonneg hLp.le 3)
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast show 1 ≤ y by omega : (1 : ℝ) ≤ y))
    have : pB49 y β ≤ 17 / 10 * A * (y / L) := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : pB48 y β ≤ 139 / 100 * (y / L))
        (by linarith : 0 ≤ 6 / 5 * A)]
    have hr : (c - 2) / (c - 1) ≤ 2 / L := le_of_mul_le_mul_right (a := 99 / 100 * A * y)
      (by have := mul_le_mul_of_nonneg_left hθ.1 (div_nonneg (by linarith : 0 ≤ c - 2) hc1.le)
          linarith [show 2 / L * (99 / 100 * A * y) = 198 / 100 * (A * (y / L)) by ring])
      (mul_pos (mul_pos (by norm_num) (by linarith)) hyp)
    rw [← sub_le_iff_le_add', le_div_iff₀ hLp]; linarith [(div_le_div_iff₀ hc1 hLp).mp hr,
      mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 1 / 5 * L) (by linarith : 0 ≤ c - 2)]
  refine ⟨?_, hcu⟩
  have hts : (998 / 1000 : ℝ) * β * y ≤ ∑ n ∈ T, β * Real.log ((y : ℝ) / n) := by
    have hp : ∑ n ∈ Icc 1 y, Real.log ((y : ℝ) / n) =
        (∑ n ∈ Icc 1 m, Real.log ((y : ℝ) / n)) + ∑ n ∈ T, Real.log ((y : ℝ) / n) := by
      rw [show Icc 1 y = insert y (Icc 1 m ∪ T) by
          ext; simp only [T, mem_insert, mem_union, mem_Icc]; omega,
        sum_insert (by simp only [T, mem_union, mem_Icc]; omega), div_self hyp.ne', Real.log_one,
        zero_add, sum_union (disjoint_left.mpr fun _ a b => by
          have := mem_Icc.mp a; have := mem_Icc.mp b; omega)]
    have h2L : 2 * L ≤ L ^ 2 := by nlinarith
    have hhd' : ∑ n ∈ Icc 1 m, Real.log ((y : ℝ) / n) ≤ 1 / 1000 * y := by
      refine (sum_le_sum (g := fun _ => L) fun n h => Real.log_le_log
        (div_pos hyp (by exact_mod_cast (mem_Icc.mp h).1))
        (div_le_self hyp.le (by exact_mod_cast (mem_Icc.mp h).1))).trans ?_
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show m + 1 - 1 = m by omega]
      refine (mul_le_mul_of_nonneg_right hmle hLp.le).trans ?_
      rw [show (y : ℝ) / L ^ 3 * L = y / L ^ 2 by field_simp [hLp.ne'], div_le_iff₀ (pow_pos hLp 2)]
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1000 : ℝ) ≤ L ^ 2) hyp.le]
    have hly := Real.log_le_log (by linarith) (by linarith : (y : ℝ) + 1 ≤ 2 * y)
    rw [Real.log_mul (by norm_num) hyp.ne'] at hly
    have := (pB46 (by omega : 1 ≤ y)).1; have := pB2.2
    rw [← mul_sum, show (998 / 1000 : ℝ) * β * y = β * (998 / 1000 * y) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
  have hFl : (138 / 100 : ℝ) * (y / L) ≤ pB48 y β := by
    have hch : c - 1 ≤ 1001 / 1000 := by
      linarith [(div_le_iff₀ hLp).mpr (by linarith : (5 / 2 : ℝ) ≤ 1 / 1000 * L)]
    have hcf : (13834 / 10000 : ℝ) / L ≤ c / (c - 1) ^ 2 * β := by
      rw [hβe, div_mul_div_comm, ← div_div]; refine div_le_div_of_nonneg_right
        ((le_div_iff₀ (sq_pos_of_pos hc1)).mpr ?_) hLp.le
      nlinarith [pow_le_pow_left₀ hc1.le hch 2, Real.log_lt_log (by norm_num) hc2, pB2.1]
    have hsub : ∑ n ∈ T, pB47 y β n ≤ pB48 y β := by
      unfold pB48; linarith [hfnn 2 (by norm_num) (by exact_mod_cast show 2 ≤ y by omega),
        sum_le_sum_of_subset_of_nonneg (s := T) (t := Icc 2 (y - 1))
          (fun _ h => mem_Icc.mpr ⟨by have := (mem_Icc.mp h).1; omega, (mem_Icc.mp h).2⟩)
          fun n h _ => hfnn n (by exact_mod_cast (mem_Icc.mp h).1)
            (by exact_mod_cast show n ≤ y by have := (mem_Icc.mp h).2; omega)]
    have h1 : (2500 / 2501 : ℝ) * (c / (c - 1) ^ 2) * (998 / 1000 * β * y) ≤ pB48 y β :=
      (mul_le_mul_of_nonneg_left hts (mul_nonneg (by norm_num) (div_nonneg (by linarith)
        (sq_nonneg _)))).trans (le_trans (by
          rw [mul_sum]; exact sum_le_sum fun n h => by
            obtain ⟨a, b, d⟩ := htn n h; unfold pB47; rw [d]; exact (pB51 hc2 a b).1) hsub)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcf (by norm_num : (0 : ℝ) ≤ 2500 / 2501 * (998 / 1000))) hyp.le
    linarith [mul_le_mul_of_nonneg_right (by norm_num : (138 / 100 : ℝ) ≤
      2500 / 2501 * (998 / 1000) * (13834 / 10000)) hyl.le,
      show (2500 / 2501 : ℝ) * (998 / 1000) * (13834 / 10000 / L) * y =
        2500 / 2501 * (998 / 1000) * (13834 / 10000) * (y / L) by ring]
  have hSd : 137 / 100 * A * (y / L) ≤ pB49 y β := by
    linarith [mul_le_mul_of_nonneg_left hFl (by linarith : 0 ≤ A)]
  have hr : 11 / 10 / L ≤ (c - 2) / (c - 1) := le_of_mul_le_mul_right (a := 121 / 100 * A * y) (by
    have := mul_le_mul_of_nonneg_left hθ.2 (div_nonneg (by linarith : 0 ≤ c - 2) hc1.le)
    linarith [show 11 / 10 / L * (121 / 100 * A * y) = 1331 / 1000 * (A * (y / L)) by ring])
    (mul_pos (mul_pos (by norm_num) (by linarith)) hyp)
  linarith [div_le_self (by linarith : 0 ≤ c - 2) (by linarith : 1 ≤ c - 1)]

private theorem pB53 :
    ∃ I₀ : ℕ, 2 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i → ∀ β : ℝ, 0 < β →
      smoothMean (firstPrimes i) β = Real.log (primorial i) →
      2 + (11 / 10 : ℝ) / Real.log (Nat.nth Nat.Prime (i - 1)) ≤
        (Nat.nth Nat.Prime (i - 1) : ℝ) ^ β ∧
      (Nat.nth Nat.Prime (i - 1) : ℝ) ^ β ≤
        2 + (5 / 2 : ℝ) / Real.log (Nat.nth Nat.Prime (i - 1)) := by
  refine ⟨max 2 ⌈Real.exp 100000000000⌉₊, le_max_left _ _, fun i hi β hβ hM => ?_⟩
  set y := Nat.nth Nat.Prime (i - 1); set c := (y : ℝ) ^ β; set L := Real.log (y : ℝ)
  have hc2 : 2 < c := pB44 i ((le_max_left _ _).trans hi) β hβ hM
  have hc1 : 0 < c - 1 := by linarith
  have hy3 : 3 ≤ y := by have := pB43 (i - 1); omega
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast show 2 ≤ y by omega
  have hyp : (0 : ℝ) < y := by linarith
  have hLb : (10 ^ 11 : ℝ) ≤ L := by
    have hcy : ⌈Real.exp 100000000000⌉₊ ≤ y :=
      (le_max_right 2 _).trans (hi.trans (by have := pB43 (i - 1); omega))
    have := Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hcy))
    rw [Real.log_exp] at this; linarith
  have hLp : 0 < L := by linarith
  have hAl := pB3.1; have hAh := pB3.2
  have hSe : pB49 y β = (c - 2) / (c - 1) * chebyshevTheta y := by
    rw [show pB49 y β = chebyshevTheta y - chebyshevTheta y / (c - 1) by
        rw [show chebyshevTheta y / (c - 1) = ∑ p ∈ (range (y + 1)).filter Nat.Prime,
            Real.log (p : ℝ) * (c - 1)⁻¹ by
          unfold chebyshevTheta; rw [Nat.floor_natCast, div_eq_mul_inv, sum_mul],
          ← pB5 (by omega : 1 ≤ i), ← hM, smoothMean, pB4 (by omega)]
        unfold pB49 pB47; rw [← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by simp only [div_eq_mul_inv]; ring, sub_eq_iff_eq_add,
      show (c - 2) / (c - 1) * chebyshevTheta y + chebyshevTheta y / (c - 1) =
        (c - 1) / (c - 1) * chebyshevTheta y by ring, div_self hc1.ne', one_mul]
  have hlL : 3 * (Real.log L) ^ 2 / L ≤ 1 / 2500 := by
    have h4 : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by linarith [pB26 (a := 1 / 4) hLp (by norm_num)]
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h4 2
    rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLp.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hsq
    have : (300000 : ℝ) ≤ √L := (Real.le_sqrt (by norm_num) hLp.le).mpr (by linarith)
    rw [div_le_iff₀ hLp]; linarith [Real.mul_self_sqrt hLp.le,
      mul_le_mul_of_nonneg_right (by linarith : (48 : ℝ) ≤ 1 / 2500 * √L) (Real.sqrt_nonneg L)]
  have z2 : 75 * L ^ 4 ≤ 1 / 1000 * √y := by
    have h12 : L ≤ 12 * (y : ℝ) ^ (1 / 12 : ℝ) := by linarith [pB26 (a := 1 / 12) hyp (by norm_num)]
    have h4 := pow_le_pow_left₀ hLp.le h12 4
    rw [mul_pow, ← Real.rpow_natCast ((y : ℝ) ^ _), ← Real.rpow_mul hyp.le,
      show (1 / 12 : ℝ) * (4 : ℕ) = 1 / 3 by norm_num] at h4
    have h16 : (1555200000 : ℝ) ≤ y ^ (1 / 6 : ℝ) := by
      rw [Real.rpow_def_of_pos hyp]; linarith [Real.add_one_le_exp (L * (1 / 6))]
    have hm := mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hyp.le (1 / 3))
    rw [← Real.rpow_add hyp, show (1 / 6 : ℝ) + 1 / 3 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow] at hm; linarith
  have : √y ≤ y := by
    linarith [mul_le_mul_of_nonneg_right
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ y)) (Real.sqrt_nonneg y),
      Real.mul_self_sqrt hyp.le]
  have h1 : 1 ≤ L := by linarith
  have : L ≤ L ^ 2 := by simpa only [sq] using le_mul_of_one_le_left hLp.le h1
  have : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ h1 (by omega)
  have : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ h1 (by omega)
  have hsr := mul_le_mul_of_nonneg_right (by linarith : 75 * L ^ 4 ≤ 1 / 1000 * √y)
    (Real.sqrt_nonneg y)
  rw [mul_assoc (1 / 1000 : ℝ), Real.mul_self_sqrt hyp.le] at hsr
  have hθ : (99 / 100 : ℝ) * chebyshevConst * y ≤ chebyshevTheta y ∧
      chebyshevTheta y ≤ (121 / 100 : ℝ) * chebyshevConst * y := by
    have := mul_le_mul_of_nonneg_left (by linarith : L ^ 2 ≤ L ^ 4) (Real.sqrt_nonneg y)
    have := mul_le_mul_of_nonneg_right
      (show (1 / 1000 : ℝ) ≤ 1 / 100 * chebyshevConst by linarith) hyp.le
    exact ⟨by linarith [(pB25 hy2).1], by linarith [(pB25 hy2).2]⟩
  have her : 225 * √y * L ^ 3 ≤ (4 / 1000 : ℝ) * chebyshevConst * (y / L) := by
    rw [← mul_div_assoc, le_div_iff₀ hLp]
    linarith [mul_le_mul_of_nonneg_right
      (show (3 / 1000 : ℝ) ≤ 4 / 1000 * chebyshevConst by linarith) hyp.le,
      show 225 * √y * L ^ 3 * L = 3 * (75 * L ^ 4 * √y) by ring]
  have z1 : 0 < L ^ 3 := pow_pos hLp 3
  set m := ⌊(y : ℝ) / L ^ 3⌋₊
  have z3 : (m : ℝ) ≤ y / L ^ 3 := Nat.floor_le (div_nonneg hyp.le z1.le)
  have z5 : (y : ℝ) / L ^ 3 < m + 1 := Nat.lt_floor_add_one _
  have z0 : √y ≤ y / L ^ 3 := (le_div_iff₀ z1).mpr (by
    simpa only [Real.mul_self_sqrt hyp.le] using
      mul_le_mul_of_nonneg_left (by linarith : L ^ 3 ≤ √y) (Real.sqrt_nonneg y))
  have hm1 : 1 ≤ m := by
    have : 2 < m + 1 := by exact_mod_cast show (2 : ℝ) < m + 1 by linarith
    omega
  have hmy : m + 1 ≤ y - 1 := by
    have : (y : ℝ) / L ^ 3 ≤ 1 / 1000 * y := (div_le_iff₀ z1).mpr
      (by linarith [mul_le_mul_of_nonneg_left (by linarith : (1000 : ℝ) ≤ L ^ 3) hyp.le])
    have : m + 2 ≤ y := by exact_mod_cast show (m : ℝ) + 2 ≤ y by linarith
    omega
  obtain ⟨hf2, _, hanti, _, hShi⟩ := pB50 hy3 hβ hc2
  have z4 : pB48 y β ≤ 1 / 500 * (y / L) + ∑ n ∈ Icc (m + 1) (y - 1), pB47 y β n := by
    have hsp : ∑ n ∈ Icc 2 (y - 1), pB47 y β n =
        (∑ n ∈ Icc 2 m, pB47 y β n) + ∑ n ∈ Icc (m + 1) (y - 1), pB47 y β n := by
      rw [← sum_union (disjoint_left.mpr fun _ a b => by
        have := mem_Icc.mp a; have := mem_Icc.mp b; omega)]
      congr 1; ext; simp only [mem_union, mem_Icc]; omega
    have hhd : ∑ n ∈ Icc 2 m, pB47 y β n ≤ 1 / 1000 * (y / L) := by
      refine (sum_le_sum (s := Icc 2 m) (g := fun _ => 3 * L) fun n h =>
        (hanti 2 n (by norm_num) (by exact_mod_cast (mem_Icc.mp h).1)).trans hf2).trans ?_
      have hc : ((Icc 2 m).card : ℝ) ≤ m := by
        exact_mod_cast show (Icc 2 m).card ≤ m by rw [Nat.card_Icc]; omega
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hc.trans z3) (by linarith)).trans ?_
      rw [show (y : ℝ) / L ^ 3 * (3 * L) = 3 / L * (y / L) by field_simp [hLp.ne']]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hLp).mpr (by linarith)) (div_pos hyp hLp).le
    have : pB47 y β 2 ≤ 1 / 1000 * (y / L) :=
      hf2.trans (by rw [← mul_div_assoc, le_div_iff₀ hLp]; linarith)
    unfold pB48; linarith
  have hcL : c ≤ L := by
    by_contra hnot; have hlt : L < c := lt_of_not_ge hnot
    have htl : ∑ n ∈ Icc (m + 1) (y - 1), pB47 y β n ≤ (1 / 49 : ℝ) * y := by
      refine (sum_le_sum (g := fun _ => (1 / 49 : ℝ)) fun n hn => ?_).trans ?_
      · have hnm : (y : ℝ) / L ^ 3 < n := z5.trans_le (by exact_mod_cast (mem_Icc.mp hn).1)
        have h50 : (50 : ℝ) ≤ (n : ℝ) ^ β := by
          rcases le_or_gt (3 * β * Real.log L) (1 / 2) with hb | hb
          · have he : ((y : ℝ) / L ^ 3) ^ β = c * Real.exp (-(3 * β * Real.log L)) := by
              rw [Real.div_rpow hyp.le z1.le, div_eq_mul_inv, Real.rpow_def_of_pos z1,
                Real.log_pow, ← Real.exp_neg]; congr 2; push_cast; ring
            have he' : 1 / 2 ≤ Real.exp (-(3 * β * Real.log L)) := by
              linarith [Real.add_one_le_exp (-(3 * β * Real.log L))]
            exact (by linarith [mul_le_mul_of_nonneg_left he' (by linarith : 0 ≤ c)] :
              (50 : ℝ) ≤ _).trans (he ▸ Real.rpow_le_rpow (div_nonneg hyp.le z1.le) hnm.le hβ.le)
          · have he : (√y) ^ β = Real.exp (β * L / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hyp.le, Real.rpow_def_of_pos hyp]
              congr 1; ring
            have hll : Real.log L ≤ 1 / 1000 * L := by
              linarith [(div_le_iff₀ hLp).mp hlL, sq_nonneg (Real.log L - 1 / 2)]
            have : 100 ≤ β * L := by
              linarith [mul_le_mul_of_nonneg_left hll (by linarith : 0 ≤ 3 * β)]
            exact ((by linarith : (50 : ℝ) ≤ _).trans (Real.add_one_le_exp (β * L / 2))).trans
              (he ▸ Real.rpow_le_rpow (Real.sqrt_nonneg y) (z0.trans hnm.le) hβ.le)
        exact (sub_le_self _ (one_div_nonneg.mpr hc1.le)).trans
          (one_div_le_one_div_of_le (by norm_num) (by linarith))
      · rw [sum_const, nsmul_eq_mul, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact_mod_cast show (Icc (m + 1) (y - 1)).card ≤ y by rw [Nat.card_Icc]; omega
    have hFu : pB48 y β ≤ (1 / 25 : ℝ) * y := by linarith [div_le_self hyp.le h1]
    have hαl : (1 / 2 : ℝ) ≤ (c - 2) / (c - 1) := by
      rw [div_le_div_iff₀ (by norm_num) hc1]; linarith
    linarith [mul_pos (by linarith : 0 < chebyshevConst) hyp,
      mul_le_mul hαl hθ.1 (by linarith) (by linarith),
      mul_le_mul_of_nonneg_left hFu (by linarith : 0 ≤ (6 / 5 : ℝ) * chebyshevConst),
      mul_le_mul_of_nonneg_right
        (show (3 / 1000 : ℝ) ≤ 1 / 100 * chebyshevConst by linarith) hyp.le]
  refine pB52 hy3 hm1 hmy hβ hc2 hLb (by linarith) her z3 z4 hθ (fun n hn => ?_) hSe
  obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast show 0 < n by omega
  have hlr : 0 < Real.log ((y : ℝ) / n) :=
    Real.log_pos ((one_lt_div hnp).mpr (by exact_mod_cast show n < y by omega))
  have hnm := (div_lt_iff₀ z1).mp (z5.trans_le (by exact_mod_cast hn1 : _ ≤ (n : ℝ)))
  have hru : Real.log ((y : ℝ) / n) ≤ 3 * Real.log L := by
    have := Real.log_le_log (div_pos hyp hnp)
      ((div_le_iff₀ hnp).mpr (by linarith : (y : ℝ) ≤ L ^ 3 * n))
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hβu : β ≤ Real.log L / L := by
    rw [show β = Real.log c / L by rw [Real.log_rpow hyp β, mul_div_cancel_right₀ β hLp.ne']]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hcL) hLp.le
  refine ⟨mul_pos hβ hlr, (mul_le_mul hβu hru hlr.le
    (div_nonneg (Real.log_nonneg h1) hLp.le)).trans (by
      rwa [show Real.log L / L * (3 * Real.log L) = 3 * (Real.log L) ^ 2 / L by ring]), ?_⟩
  rw [Real.exp_neg, ← Real.log_rpow (div_pos hyp hnp),
    Real.exp_log (Real.rpow_pos_of_pos (div_pos hyp hnp) β), Real.div_rpow hyp.le hnp.le,
    inv_div, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyp β).ne']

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
        2 + (5 / 2 : ℝ) / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) := by
  exact ⟨pB44, pB53⟩

private theorem pC0 (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private theorem pC1 : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem pC2 (k : ℕ) : k + 2 ≤ Nat.nth Nat.Prime k := by
  induction k with
  | zero => exact (pC0 0).two_le
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := pC1 (Nat.lt_succ_self k)
    omega

private theorem pC3 {i p : ℕ} (hp : p ∈ firstPrimes i) : p.Prime := by
  rcases mem_image.mp hp with ⟨k, _, rfl⟩
  exact pC0 k

private theorem pC4 (i : ℕ) : (firstPrimes i).card = i := by
  rw [firstPrimes, card_image_of_injective _ pC1.injective, card_range]

private theorem pC5 {i : ℕ} (hi : 1 ≤ i) : (firstPrimes i).Nonempty := by
  rw [← card_pos, pC4]
  omega

private theorem pC6 {i : ℕ} (hi : 1 ≤ i) :
    firstPrimes i = (range (Nat.nth Nat.Prime (i - 1) + 1)).filter Nat.Prime := by
  ext p
  simp only [firstPrimes, mem_image, mem_range, mem_filter]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, pC0 k⟩
    have hle : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (i - 1) := pC1.monotone (by omega)
    omega
  · rintro ⟨hlt, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    by_contra hge
    have hle : Nat.nth Nat.Prime (i - 1) ≤ p := by
      rw [← Nat.nth_count hp]
      exact pC1.monotone (by omega)
    have hne : p = Nat.nth Nat.Prime (i - 1) := by omega
    subst hne
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hge
    omega

private theorem pC7 (i : ℕ) :
    primorial i = ∏ p ∈ firstPrimes i, p := by
  rw [firstPrimes, Finset.prod_image (fun a _ b _ h => pC1.injective h), primorial]

private theorem pC8 (i : ℕ) : 0 < primorial i :=
  prod_pos fun k _ => (pC0 k).pos

private theorem pC9 {S : Finset ℕ} (hpS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p ∧ Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S ∧
      divisorCount (∏ p ∈ S, p) = 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by norm_num, squarefree_one, ?_, ?_⟩
    · simp
    · simp [divisorCount]
  | @insert q T hq ih =>
    have hpq : q.Prime := hpS q (Finset.mem_insert_self q T)
    have hpT : ∀ p ∈ T, p.Prime := fun p hp => hpS p (Finset.mem_insert_of_mem hp)
    rcases ih hpT with ⟨hpos, hsq, hpf, hdiv⟩
    have z0 : ¬ q ∣ ∏ p ∈ T, p := by
      intro hd
      have z1 : q ∈ (∏ p ∈ T, p).primeFactors := Nat.mem_primeFactors.mpr ⟨hpq, hd, hpos.ne'⟩
      rw [hpf] at z1
      exact hq z1
    have z3 : Nat.Coprime q (∏ p ∈ T, p) := hpq.coprime_iff_not_dvd.mpr z0
    rw [prod_insert hq]
    refine ⟨Nat.mul_pos hpq.pos hpos, ?_, ?_, ?_⟩
    · intro d hd
      have hcg : Nat.Coprime (Nat.gcd d q) (∏ p ∈ T, p) :=
        z3.coprime_dvd_left (Nat.gcd_dvd_right d q)
      have hd1 : Nat.gcd d q * Nat.gcd d q ∣ q :=
        (hcg.mul_left hcg).dvd_of_dvd_mul_right
          (Nat.dvd_trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left d q) (Nat.gcd_dvd_left d q)) hd)
      have hcd : Nat.Coprime d q := Nat.isUnit_iff.mp (hpq.squarefree _ hd1)
      exact hsq d ((hcd.mul_left hcd).dvd_of_dvd_mul_left hd)
    · rw [Nat.Coprime.primeFactors_mul z3, hpq.primeFactors, hpf, Finset.singleton_union]
    · simp only [divisorCount] at hdiv ⊢
      have hdm : (q * ∏ p ∈ T, p).divisors =
          (q.divisors ×ˢ (∏ p ∈ T, p).divisors).image fun x => x.1 * x.2 := by
        ext d
        simp only [Nat.mem_divisors, mem_image, Finset.mem_product,
          (Nat.mul_pos hpq.pos hpos).ne', hpq.ne_zero, hpos.ne', ne_eq, not_false_eq_true,
          and_true]
        refine ⟨fun hd => ?_, ?_⟩
        · rcases Nat.dvd_mul.mp hd with ⟨a, b, ha, hb, rfl⟩
          exact ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          exact mul_dvd_mul ha hb
      have z4 : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
          ((q.divisors ×ˢ (∏ p ∈ T, p).divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
        dsimp only at heq
        have hc1 : Nat.Coprime a₁ b₂ := (z3.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
        have hc2 : Nat.Coprime a₂ b₁ := (z3.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
        have z5 : a₁ ∣ a₂ := hc1.dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩
        have z2 : a₂ ∣ a₁ := hc2.dvd_of_dvd_mul_right ⟨b₂, by rw [heq]⟩
        have ha : a₁ = a₂ := Nat.dvd_antisymm z5 z2
        subst ha
        have ha0 : 0 < a₁ := Nat.pos_of_dvd_of_pos h1.1.1 hpq.pos
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha0 heq)
      rw [hdm, Finset.card_image_of_injOn z4, Finset.card_product, hpq.divisors,
        Finset.card_pair hpq.ne_one.symm, hdiv, Finset.card_insert_of_notMem hq, pow_succ']

private theorem pC10 (i : ℕ) :
    1 ≤ primorial i ∧ Squarefree (primorial i) ∧ (primorial i).primeFactors = firstPrimes i ∧
      divisorCount (primorial i) = 2 ^ i := by
  rw [pC7]
  rcases pC9 (fun p hp => pC3 hp) with ⟨h1, h2, h3, h4⟩
  rw [pC4] at h4
  exact ⟨h1, h2, h3, h4⟩

private theorem pC11 {m : ℕ} (hm : 1 ≤ m) : 0 < divisorCount m := by
  rw [divisorCount, card_pos]
  exact ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩

private theorem pC12 {m : ℕ} (hm : 1 ≤ m) : 0 < regularCount m := by
  have hle := (regularCount_support_recurrence_and_compression.2.2.2.2.2.1 m hm).1
  exact lt_of_lt_of_le (pC11 hm) hle

private theorem pC13 {m : ℕ} (hm : 1 ≤ m) : 1 ≤ regularDivisorRatio m := by
  rw [regularDivisorRatio, one_le_div (Nat.cast_pos.mpr (pC11 hm))]
  exact Nat.cast_le.mpr (regularCount_support_recurrence_and_compression.2.2.2.2.2.1 m hm).1

private theorem pC14 {m : ℕ} (hm : 1 ≤ m) : 0 < regularDivisorRatio m :=
  lt_of_lt_of_le zero_lt_one (pC13 hm)

private theorem pC15 (X : ℕ) :
    BddAbove (regularDivisorRatio '' Set.Icc 1 X) :=
  ((Set.finite_Icc 1 X).image regularDivisorRatio).bddAbove

private theorem pC16 {m X : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    regularDivisorRatio m ≤ maxRegularDivisorRatio X :=
  le_csSup (pC15 X) ⟨m, ⟨hm1, hmX⟩, rfl⟩

private theorem pC17 {X : ℕ} (hX : 1 ≤ X) {B : ℝ}
    (hB : ∀ m : ℕ, 1 ≤ m → m ≤ X → regularDivisorRatio m ≤ B) :
    maxRegularDivisorRatio X ≤ B := by
  refine csSup_le ⟨regularDivisorRatio 1, ⟨1, ⟨le_rfl, hX⟩, rfl⟩⟩ ?_
  rintro _ ⟨m, ⟨hm1, hmX⟩, rfl⟩
  exact hB m hm1 hmX

private theorem pC18 {X : ℕ} (hX : 1 ≤ X) : 1 ≤ maxRegularDivisorRatio X :=
  le_trans (pC13 le_rfl) (pC16 le_rfl hX)

private theorem pC19 {S T : Finset ℕ} (hST : S ⊆ T) (x : ℕ) :
    smoothCount S x ≤ smoothCount T x :=
  card_le_card fun _ hk =>
    mem_filter.mpr ⟨(mem_filter.mp hk).1,
      Finset.Subset.trans (mem_filter.mp hk).2 hST⟩

private theorem pC20 {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m.primeFactors.card ≤ divisorCount m := by
  have hm0 : m ≠ 0 := by omega
  have hpf : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have z4 : m.primeFactors.powerset.image (fun A : Finset ℕ => ∏ p ∈ A, p) ⊆ m.divisors := by
    intro d hd
    rcases mem_image.mp hd with ⟨A, hA, rfl⟩
    have z1 := Finset.mem_powerset.mp hA
    have z0 : (∏ p ∈ A, p) ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ z1
    have z2 : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
    exact Nat.mem_divisors.mpr ⟨dvd_trans z0 z2, hm0⟩
  have z3 : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p)
      (m.primeFactors.powerset : Set (Finset ℕ)) := by
    intro A hA B hB heq
    have hAp := fun p hp => hpf p (Finset.mem_powerset.mp hA hp)
    have hBp := fun p hp => hpf p (Finset.mem_powerset.mp hB hp)
    have h1 := (pC9 hAp).2.2.1
    have h2 := (pC9 hBp).2.2.1
    dsimp only at heq
    rw [← h1, heq, h2]
  calc 2 ^ m.primeFactors.card = m.primeFactors.powerset.card := (Finset.card_powerset _).symm
    _ = (m.primeFactors.powerset.image fun A : Finset ℕ => ∏ p ∈ A, p).card :=
        (Finset.card_image_of_injOn z3).symm
    _ ≤ divisorCount m := card_le_card z4

private theorem pC21 {S : Finset ℕ} (hpS : ∀ p ∈ S, p.Prime)
    {M y : ℕ} (hyS : ∀ p ∈ S, p ≤ y) (hy2 : 2 ≤ y)
    (hprod : (∏ p ∈ S, p) * (2 * y + 5) ≤ M) :
    ∃ q : ℕ, q.Prime ∧ y < q ∧
      Squarefree ((∏ p ∈ S, p) * q) ∧
      ((∏ p ∈ S, p) * q).primeFactors = insert q S ∧
      ((∏ p ∈ S, p) * q).primeFactors.card = S.card + 1 ∧
      divisorCount ((∏ p ∈ S, p) * q) = 2 ^ (S.card + 1) ∧
      M ≤ 2 * ((∏ p ∈ S, p) * q) ∧ (∏ p ∈ S, p) * q < M ∧
      smoothCount S ((∏ p ∈ S, p) * q) ≤ regularCount ((∏ p ∈ S, p) * q) := by
  set P := ∏ p ∈ S, p
  rcases pC9 hpS with ⟨hPpos, hPsq, hPpf, hPdiv⟩
  set B := (M - 1) / P
  have z3 : 2 * y + 4 ≤ B := by
    dsimp only [B]
    rw [Nat.le_div_iff_mul_le hPpos]
    have h1 : (2 * y + 4) * P + P = P * (2 * y + 5) := by ring
    change P * (2 * y + 5) ≤ M at hprod
    have h2 : (2 * y + 4) * P + P ≤ M := by linarith
    change (2 * y + 4) * P ≤ M - 1
    omega
  set n := B / 2
  have z5 : y + 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul n hn0 with ⟨q, hqp, hnq, hq2n⟩
  have hyq : y < q := by omega
  have z0 : q ∉ S := fun hmem => absurd (hyS q hmem) (by omega)
  have z1 : 1 ≤ M := le_trans (Nat.mul_pos hPpos (by omega)) hprod
  have z6 : P * q < M := by
    have hqB : q ≤ B := le_trans hq2n (Nat.mul_div_le B 2)
    have z4 : P * q ≤ P * B := Nat.mul_le_mul_left P hqB
    have hBM : P * B ≤ M - 1 := Nat.mul_div_le (M - 1) P
    omega
  have hM2 : M ≤ 2 * (P * q) := by
    have h2q : B + 1 ≤ 2 * q := by dsimp only [n] at hnq; omega
    have hMB : M - 1 < P * (B + 1) := Nat.lt_mul_div_succ (M - 1) hPpos
    have z4 : P * (B + 1) ≤ P * (2 * q) := Nat.mul_le_mul_left P h2q
    have heq : P * (2 * q) = 2 * (P * q) := by ring
    omega
  have hins : ∀ p ∈ insert q S, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hqp
    · exact hpS p hp
  rcases pC9 hins with ⟨hmpos, hmsq, hmpf, hmdiv⟩
  have z2 : ∏ p ∈ insert q S, p = P * q := by rw [prod_insert z0, mul_comm]
  rw [z2] at hmpos hmsq hmpf hmdiv
  rw [Finset.card_insert_of_notMem z0] at hmdiv
  refine ⟨q, hqp, hyq, hmsq, hmpf, ?_, hmdiv, hM2, z6, ?_⟩
  · rw [hmpf, Finset.card_insert_of_notMem z0]
  · rw [regularCount_support_recurrence_and_compression.2.1 (P * q) hmpos, hmpf]
    exact pC19 (Finset.subset_insert q S) (P * q)

private theorem pC22 : Real.exp 1 < 3 := by
  have h1 : (1 - (1 / 12 : ℝ)) ^ (12 : ℕ) ≤ (Real.exp (-1 / 12 : ℝ)) ^ (12 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 12 : ℝ)]) 12
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1
  have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

private theorem pC23 : (69 / 100 : ℝ) < Real.log 2 ∧ Real.log 2 < 70 / 100 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt zero_lt_two]
    have h1 : (1 - (69 / 8000 : ℝ)) ^ (80 : ℕ) ≤ (Real.exp (-69 / 8000 : ℝ)) ^ (80 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-69 / 8000 : ℝ)]) 80
    rw [← Real.exp_nat_mul] at h1
    have h2 : (1 / 2 : ℝ) < (1 - (69 / 8000 : ℝ)) ^ (80 : ℕ) := by norm_num
    have h3 : Real.exp (-69 / 100 : ℝ) * Real.exp (69 / 100 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h4 : (12 : ℕ) * 0 = 0 := rfl
    have _ := h4
    have h5 : (80 : ℕ) * (-69 / 8000 : ℝ) = -69 / 100 := by norm_num
    rw [h5] at h1
    nlinarith [Real.exp_pos (69 / 100 : ℝ)]
  · rw [Real.log_lt_iff_lt_exp zero_lt_two]
    have h1 : (1 + (7 / 400 : ℝ)) ^ (40 : ℕ) ≤ (Real.exp (7 / 400 : ℝ)) ^ (40 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (7 / 400 : ℝ)]) 40
    rw [← Real.exp_nat_mul] at h1
    have h2 : (2 : ℝ) < (1 + (7 / 400 : ℝ)) ^ (40 : ℕ) := by norm_num
    have h3 : (40 : ℕ) * (7 / 400 : ℝ) = 70 / 100 := by norm_num
    rw [h3] at h1
    linarith

private theorem pC24 (u : ℝ) : 1 - u ≤ Real.exp (-u) := by
  have h := Real.add_one_le_exp (-u)
  linarith

private theorem pC25 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (2 / 3 : ℝ) * t ≤ Real.log (1 + t) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  have h1 : 1 - (2 / 3 : ℝ) * t ≤ Real.exp (-(2 / 3 : ℝ) * t) := by
    have := pC24 ((2 / 3 : ℝ) * t)
    simpa [neg_mul] using this
  have z0 : 0 < 1 - (2 / 3 : ℝ) * t := by linarith
  have z1 : (1 - (2 / 3 : ℝ) * t) * (1 + t) ≥ 1 := by nlinarith
  have z2 : Real.exp ((2 / 3 : ℝ) * t) * Real.exp (-(2 / 3 : ℝ) * t) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : Real.exp ((2 / 3 : ℝ) * t) * (1 - (2 / 3 : ℝ) * t) ≤ 1 := by
    nlinarith [Real.exp_pos ((2 / 3 : ℝ) * t)]
  nlinarith

private theorem pC26 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -2 * t ≤ Real.log (1 - t) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  have h1 : (1 + t / 2) ^ (4 : ℕ) ≤ (Real.exp (t / 2)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (t / 2)]) 4
  rw [← Real.exp_nat_mul, show (4 : ℕ) * (t / 2) = 2 * t by ring] at h1
  have h2 : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
  have h3 : 1 ≤ (1 - t) * (1 + t / 2) ^ (4 : ℕ) := by
    have ht2 : t ^ 2 ≤ t / 2 := by nlinarith
    have ht3 : t ^ 3 ≤ t / 4 := by nlinarith
    have ht4 : t ^ 4 ≤ t / 8 := by nlinarith
    have ht5 : t ^ 5 ≤ t / 16 := by nlinarith
    linarith
  have h4 : Real.exp (-2 * t) * (1 + t / 2) ^ (4 : ℕ) ≤ 1 := by nlinarith [Real.exp_pos (-2 * t)]
  have h5 : (1 + t / 2) ^ (4 : ℕ) > 0 := pow_pos (by linarith) 4
  nlinarith [Real.exp_pos (-2 * t)]

private theorem pC27 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have z0 : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos z0 _)) (by linarith)
  rw [Real.log_rpow z0] at h1
  linarith

private theorem pC28 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have z0 : 0 < x := by linarith
  have z1 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := pC27 hx
  have hsq : (Real.log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ z1 h1 2
  have hrp : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul z0.le, Real.sqrt_eq_rpow]
    norm_num
  calc (Real.log x) ^ 2 ≤ 16 * (x ^ (1 / 4 : ℝ)) ^ 2 := by linarith
    _ = 16 * Real.sqrt x := by rw [hrp]

private theorem pC29 {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * (Real.log x) ^ 2 ≤ 16 * x ^ (3 / 4 : ℝ) ∨ x < 1 := by
  rcases lt_or_ge x 1 with h | h
  · exact Or.inr h
  · refine Or.inl ?_
    have h1 := pC27 h
    have h2 : (Real.log x) ^ 2 ≤ 16 * (x ^ (1 / 4 : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.log_nonneg h) h1 2
      linarith
    have h3 : Real.sqrt x * (x ^ (1 / 4 : ℝ)) ^ 2 = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
        ← Real.rpow_add hx]
      norm_num
    have h18 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)) (by linarith)
    rw [Real.log_rpow hx] at h18
    have z2 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith
    have _ := h2
    have _ := h3
    have h4 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    have _ := h4
    have z1 : Real.log (x ^ (1 / 16 : ℝ)) ≤ x ^ (1 / 16 : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)) (by linarith)
    rw [Real.log_rpow hx] at z1
    have _ := z1
    have _ := z2
    have z4 : Real.log x ≤ 4 * x ^ (1 / 8 : ℝ) := by
      have ht : 0 < (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) := by
        exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hx _)
      have hl : Real.log ((1 / 2 : ℝ) * x ^ (1 / 8 : ℝ)) ≤ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos ht
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at hl
      have hl2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
      rw [hl2] at hl
      have := pC23.2
      linarith
    have hsq : (Real.log x) ^ 2 ≤ 16 * x ^ (1 / 4 : ℝ) := by
      have hp := pow_le_pow_left₀ (Real.log_nonneg h) z4 2
      have hr : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        norm_num
      calc (Real.log x) ^ 2 ≤ 16 * (x ^ (1 / 8 : ℝ)) ^ 2 := by linarith
        _ = 16 * x ^ (1 / 4 : ℝ) := by rw [hr]
    have z3 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg x)
    have z0 : Real.sqrt x * (16 * x ^ (1 / 4 : ℝ)) = 16 * x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hx]
      norm_num
    rwa [z0] at z3

private theorem pC30 :
    ∃ X₁ : ℝ, 16 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      (92 / 100 : ℝ) * x ≤ chebyshevTheta x ∧ chebyshevTheta x ≤ (111 / 100 : ℝ) * x := by
  rcases chebyshev_theta_two_sided_sandwich with ⟨hA1, hA2, _, ⟨C, hCpos, hC⟩, _⟩
  set B : ℝ := max 16 ((16000 * C) ^ 4 + 1)
  refine ⟨B, le_max_left _ _, fun x hx => ?_⟩
  have z3 : (16 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxB : (16000 * C) ^ 4 < x := by
    have hm := le_max_right (16 : ℝ) ((16000 * C) ^ 4 + 1)
    linarith
  have z2 : 16000 * C < x ^ (1 / 4 : ℝ) := by
    have h1 : ((16000 * C) ^ 4) ^ (1 / 4 : ℝ) < x ^ (1 / 4 : ℝ) :=
      Real.rpow_lt_rpow (pow_nonneg (by linarith) 4) hxB (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h1
    norm_num at h1
    exact h1
  have z0 : C * Real.sqrt x * (Real.log x) ^ 2 ≤ (1 / 1000 : ℝ) * x := by
    rcases pC29 hxpos with hq | hlt
    · have h1 : C * (Real.sqrt x * (Real.log x) ^ 2) ≤ 16 * C * x ^ (3 / 4 : ℝ) := by nlinarith
      have h2 : x = x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      have h3 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
      have h4 := mul_le_mul_of_nonneg_right z2.le h3.le
      linarith
    · linarith
  have z1 : C * (Real.log x) ^ 2 ≤ (1 / 1000 : ℝ) * x := by
    have hs : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hnn : 0 ≤ C * (Real.log x) ^ 2 := mul_nonneg hCpos.le (sq_nonneg _)
    nlinarith
  rcases hC x hx2 with ⟨hl, hu⟩
  have h1 := mul_le_mul_of_nonneg_right hA1.le hxpos.le
  have h2 := mul_le_mul_of_nonneg_right hA2.le hxpos.le
  constructor <;> linarith

private theorem pC31 :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → chebyshevTheta x ≤ K * x := by
  rcases chebyshev_theta_two_sided_sandwich with ⟨_, hA2, _, ⟨C, hCpos, hC⟩, _⟩
  refine ⟨2 + 16 * C, by linarith, fun x hx => ?_⟩
  have hu := (hC x hx).2
  have hls := pC28 (by linarith : (1 : ℝ) ≤ x)
  have hsq : Real.sqrt x ≤ x := by
    have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
    have h2 : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  nlinarith

private theorem pC32 (x : ℝ) :
    (((range (⌊x⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤ max x 0 + 1 := by
  have z0 : (range (⌊x⌋₊ + 1)).filter Nat.Prime ⊆ range (⌊x⌋₊ + 1) := filter_subset _ _
  have h1 : (((range (⌊x⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
    have hc : ((range (⌊x⌋₊ + 1)).filter Nat.Prime).card ≤ ⌊x⌋₊ + 1 := by
      simpa using card_le_card z0
    exact_mod_cast hc
  rcases le_or_gt 0 x with hx | hx
  · have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    rw [max_eq_left hx]
    linarith
  · have h2 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [h2] at h1 ⊢
    push_cast at h1
    rw [max_eq_right hx.le]
    linarith

private theorem pC33 :
    ∃ I₁ : ℕ, 4 ≤ I₁ ∧ ∀ i : ℕ, I₁ ≤ i →
      let y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
      (1 / 2 : ℝ) * y / Real.log y ≤ (i : ℝ) ∧
      (i : ℝ) ≤ 3 * y / Real.log y ∧
      (1 / 2 : ℝ) * Real.log y ≤ Real.log (i : ℝ) ∧
      Real.log (i : ℝ) ≤ Real.log y ∧
      (1 / 12 : ℝ) * ((i : ℝ) / (Real.log (i : ℝ)) ^ 2) ≤ y / (Real.log y) ^ 3 ∧
      (1 / 2 : ℝ) * (y / (Real.log y) ^ 3) ≤ (i : ℝ) / (Real.log (i : ℝ)) ^ 2 := by
  rcases pC30 with ⟨X₁, hX₁, hth⟩
  set Y₀ : ℝ := max X₁ 10000
  refine ⟨⌊Y₀⌋₊ + 4, by omega, fun i hi => ?_⟩
  intro y
  have v2 : Y₀ ≤ y := by
    have h1 : i - 1 + 2 ≤ Nat.nth Nat.Prime (i - 1) := pC2 (i - 1)
    have h2 : ⌊Y₀⌋₊ + 1 ≤ Nat.nth Nat.Prime (i - 1) := by omega
    have h3 : Y₀ < (⌊Y₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y₀
    have h4 : (⌊Y₀⌋₊ : ℝ) + 1 ≤ y := by dsimp only [y]; exact_mod_cast h2
    linarith
  have hy1 : X₁ ≤ y := le_trans (le_max_left _ _) v2
  have hy2 : (10000 : ℝ) ≤ y := le_trans (le_max_right _ _) v2
  have w6 : 0 < y := by linarith
  have hly : 1 < Real.log y := by
    have : Real.exp 1 < y := lt_trans pC22 (by linarith)
    exact (Real.lt_log_iff_exp_lt w6).mpr this
  have w1 : 0 < Real.log y := by linarith
  rcases hth y hy1 with ⟨hthl, hthu⟩
  have w9 : firstPrimes i = (range (⌊y⌋₊ + 1)).filter Nat.Prime := by
    have hf : ⌊y⌋₊ = Nat.nth Nat.Prime (i - 1) := Nat.floor_natCast _
    rw [hf, pC6 (by omega)]
  have z8 : chebyshevTheta y = ∑ p ∈ firstPrimes i, Real.log (p : ℝ) := by rw [chebyshevTheta, w9]
  have w0 : chebyshevTheta y ≤ (i : ℝ) * Real.log y := by
    rw [z8]
    have : ∑ p ∈ firstPrimes i, Real.log (p : ℝ) ≤ ∑ _p ∈ firstPrimes i, Real.log y := by
      refine sum_le_sum fun p hp => ?_
      rw [w9, mem_filter, mem_range] at hp
      have hpy : (p : ℝ) ≤ y := by
        have hf : ⌊y⌋₊ = Nat.nth Nat.Prime (i - 1) := Nat.floor_natCast _
        rw [hf] at hp
        dsimp only [y]; exact_mod_cast Nat.le_of_lt_succ hp.1
      exact Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) hpy
    simpa [sum_const, nsmul_eq_mul, pC4] using this
  have w4 : (1 / 2 : ℝ) * y / Real.log y ≤ (i : ℝ) := by
    rw [div_le_iff₀ w1]
    linarith
  have w7 : (i : ℝ) ≤ 3 * y / Real.log y := by
    set S_lo := (firstPrimes i).filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt y
    set S_hi := (firstPrimes i).filter fun p : ℕ => Real.sqrt y < (p : ℝ)
    have w5 : (i : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
      have : (firstPrimes i).card = S_lo.card + S_hi.card := by
        simpa [S_lo, S_hi, not_le] using
          (card_filter_add_card_filter_not (s := firstPrimes i)
            (fun p : ℕ => (p : ℝ) ≤ Real.sqrt y)).symm
      rw [pC4] at this
      exact_mod_cast this
    have z7 : S_lo ⊆ (range (⌊Real.sqrt y⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp1, hps⟩
      refine mem_filter.mpr ⟨mem_range.mpr ?_, pC3 hp1⟩
      exact Nat.lt_succ_of_le (Nat.le_floor hps)
    have z6 : (S_lo.card : ℝ) ≤ Real.sqrt y + 1 := by
      have w2 : (S_lo.card : ℝ) ≤
          (((range (⌊Real.sqrt y⌋₊ + 1)).filter Nat.Prime).card : ℝ) :=
        by exact_mod_cast card_le_card z7
      have h2 := pC32 (Real.sqrt y)
      rw [max_eq_left (Real.sqrt_nonneg y)] at h2
      linarith
    have z9 : (S_hi.card : ℝ) * ((1 / 2 : ℝ) * Real.log y) ≤ chebyshevTheta y := by
      have h1 : ∑ _p ∈ S_hi, ((1 / 2 : ℝ) * Real.log y) ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hgt : Real.sqrt y < (p : ℝ) := (mem_filter.mp hp).2
        have hls : Real.log (Real.sqrt y) ≤ Real.log (p : ℝ) :=
          Real.log_le_log (Real.sqrt_pos.mpr w6) hgt.le
        rw [Real.log_sqrt w6.le] at hls
        linarith
      have h2 : ∑ p ∈ S_hi, Real.log (p : ℝ) ≤ ∑ p ∈ firstPrimes i, Real.log (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
          Real.log_nonneg (Nat.one_le_cast.mpr (pC3 hp).one_le)
      rw [← z8] at h2
      simpa [sum_const, nsmul_eq_mul] using le_trans h1 h2
    have z4 : (S_hi.card : ℝ) ≤ (222 / 100 : ℝ) * y / Real.log y := by
      rw [le_div_iff₀ w1]
      linarith
    have z0 : (Real.sqrt y + 1) * Real.log y ≤ (78 / 100 : ℝ) * y := by
      have hls : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := pC27 (by linarith)
      have v3 : (100 : ℝ) ≤ Real.sqrt y := by
        have : Real.sqrt 10000 ≤ Real.sqrt y := Real.sqrt_le_sqrt hy2
        have w8 : Real.sqrt 10000 = 100 := by
          rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have v0 : (10 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
        have : (10000 : ℝ) ^ (1 / 4 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hy2 (by norm_num)
        have h10 : (10000 : ℝ) ^ (1 / 4 : ℝ) = 10 := by
          rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have z5 : Real.sqrt y * (y ^ (1 / 4 : ℝ)) ^ 2 = y := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul w6.le,
          ← Real.rpow_add w6]
        norm_num
      have h1 : (Real.sqrt y + 1) * Real.log y ≤ (101 / 100 : ℝ) * Real.sqrt y *
          (4 * y ^ (1 / 4 : ℝ)) := by nlinarith
      nlinarith [Real.rpow_pos_of_pos w6 (1 / 4 : ℝ)]
    rw [le_div_iff₀ w1, w5, add_mul]
    have v1 : (S_hi.card : ℝ) * Real.log y ≤ (222 / 100 : ℝ) * y := (le_div_iff₀ w1).mp z4
    have v4 : (S_lo.card : ℝ) * Real.log y ≤ (78 / 100 : ℝ) * y :=
      le_trans (mul_le_mul_of_nonneg_right z6 w1.le) z0
    linarith
  have z3 : Real.log (i : ℝ) ≤ Real.log y := by
    refine Real.log_le_log (Nat.cast_pos.mpr (by omega)) ?_
    have h1 : i - 1 + 2 ≤ Nat.nth Nat.Prime (i - 1) := pC2 (i - 1)
    dsimp only [y]; exact_mod_cast (by omega : i ≤ Nat.nth Nat.Prime (i - 1))
  have z2 : (1 / 2 : ℝ) * Real.log y ≤ Real.log (i : ℝ) := by
    have w3 : Real.sqrt y ≤ (1 / 2 : ℝ) * y / Real.log y := by
      rw [le_div_iff₀ w1]
      have hls : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := pC27 (by linarith)
      have v0 : (10 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
        have : (10000 : ℝ) ^ (1 / 4 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hy2 (by norm_num)
        have h10 : (10000 : ℝ) ^ (1 / 4 : ℝ) = 10 := by
          rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have z5 : Real.sqrt y * (y ^ (1 / 4 : ℝ)) ^ 2 = y := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul w6.le,
          ← Real.rpow_add w6]
        norm_num
      have hq : 2 * Real.log y ≤ (y ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg y)
      linarith
    have hls : Real.log (Real.sqrt y) ≤ Real.log (i : ℝ) :=
      Real.log_le_log (Real.sqrt_pos.mpr w6) (le_trans w3 w4)
    rw [Real.log_sqrt w6.le] at hls
    linarith
  have z1 : 0 < Real.log (i : ℝ) := by linarith
  refine ⟨w4, w7, z2, z3, ?_, ?_⟩
  · have h1 : (i : ℝ) / (Real.log (i : ℝ)) ^ 2 ≤
        (3 * y / Real.log y) / ((1 / 2 : ℝ) * Real.log y) ^ 2 := by
      refine div_le_div₀ (by linarith) w7 (by nlinarith) ?_
      exact pow_le_pow_left₀ (by linarith) z2 2
    have heq : (3 * y / Real.log y) / ((1 / 2 : ℝ) * Real.log y) ^ 2 =
        12 * (y / (Real.log y) ^ 3) := by
      field_simp
      ring
    rw [heq] at h1
    linarith
  · have h1 : ((1 / 2 : ℝ) * y / Real.log y) / (Real.log y) ^ 2 ≤
        (i : ℝ) / (Real.log (i : ℝ)) ^ 2 := by
      refine div_le_div₀ (Nat.cast_nonneg i) w4 (sq_pos_of_pos z1) ?_
      exact pow_le_pow_left₀ z1.le z3 2
    have heq : ((1 / 2 : ℝ) * y / Real.log y) / (Real.log y) ^ 2 =
        (1 / 2 : ℝ) * (y / (Real.log y) ^ 3) := by
      field_simp
    rwa [heq] at h1

private theorem pC34 {S : Finset ℕ} (hpS : ∀ p ∈ S, p.Prime)
    {y α : ℝ} (hy : 100 ≤ y) (hSy : ∀ p ∈ S, (p : ℝ) ≤ y)
    (hαpos : 0 < α) (hyα : 3 / 2 ≤ y ^ α) (hyα3 : y ^ α ≤ 4)
    (hth : chebyshevTheta y ≤ 2 * y) :
    smoothVariance S α ≤ 100 * y * Real.log y := by
  have z8 : 0 < y := by linarith
  have hly : 1 < Real.log y := by
    have : Real.exp 1 < y := lt_trans pC22 (by linarith)
    exact (Real.lt_log_iff_exp_lt z8).mpr this
  have hαlb : (1 / 3 : ℝ) / Real.log y ≤ α := by
    have h1 : Real.log (3 / 2 : ℝ) ≤ Real.log (y ^ α) := Real.log_le_log (by norm_num) hyα
    rw [Real.log_rpow z8] at h1
    have h32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
      have := pC25 (t := 1 / 2) (by norm_num) (by norm_num)
      norm_num at this ⊢
      exact this
    rw [div_le_iff₀ (by linarith)]
    linarith
  set S_lo := S.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt y
  set S_hi := S.filter fun p : ℕ => Real.sqrt y < (p : ℝ)
  have z2 : smoothVariance S α =
      (∑ p ∈ S_lo, (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2) +
      (∑ p ∈ S_hi, (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2) := by
    simpa [smoothVariance, S_lo, S_hi, not_le] using
      (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ Real.sqrt y)
        (fun p => (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2)).symm
  have hlo : ∑ p ∈ S_lo, (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2 ≤
      36 * y * Real.log y := by
    have z4 : ∀ p ∈ S_lo,
        (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2 ≤
          36 * (Real.log y) ^ 2 := by
      intro p hp
      have hpp : p.Prime := hpS p (mem_filter.mp hp).1
      have z6 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
      have hpα_ub : (p : ℝ) ^ α ≤ 4 :=
        le_trans (Real.rpow_le_rpow z6.le (hSy p (mem_filter.mp hp).1) hαpos.le) hyα3
      have hpα_lb : α * Real.log (p : ℝ) ≤ (p : ℝ) ^ α - 1 := by
        rw [Real.rpow_def_of_pos z6]
        have := Real.add_one_le_exp (Real.log (p : ℝ) * α)
        linarith
      have z0 : 0 < α * Real.log (p : ℝ) := mul_pos hαpos hlp
      have hsq : (α * Real.log (p : ℝ)) ^ 2 ≤ ((p : ℝ) ^ α - 1) ^ 2 :=
        pow_le_pow_left₀ z0.le hpα_lb 2
      have h1 : (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2 ≤
          4 * (Real.log (p : ℝ)) ^ 2 / (α * Real.log (p : ℝ)) ^ 2 := by
        refine div_le_div₀ (by nlinarith) (by nlinarith) (sq_pos_of_pos z0) hsq
      have h2 : 4 * (Real.log (p : ℝ)) ^ 2 / (α * Real.log (p : ℝ)) ^ 2 = 4 / α ^ 2 := by
        have w2 : Real.log (p : ℝ) ≠ 0 := hlp.ne'
        field_simp
      have h3 : 4 / α ^ 2 ≤ 36 * (Real.log y) ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hαpos)]
        have h4 : (1 / 3 : ℝ) ≤ α * Real.log y := (div_le_iff₀ (by linarith)).mp hαlb
        have h5 : (1 / 3 : ℝ) ^ 2 ≤ (α * Real.log y) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
        nlinarith
      linarith
    have z7 : ∑ p ∈ S_lo, (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2 ≤
        (S_lo.card : ℝ) * (36 * (Real.log y) ^ 2) := by
      simpa [sum_const, nsmul_eq_mul] using sum_le_sum z4
    have w4 : S_lo ⊆ (range (⌊Real.sqrt y⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp1, hps⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hps)),
        hpS p hp1⟩
    have z5 : (S_lo.card : ℝ) ≤ Real.sqrt y + 1 := by
      have z1 : (S_lo.card : ℝ) ≤
          (((range (⌊Real.sqrt y⌋₊ + 1)).filter Nat.Prime).card : ℝ) :=
        by exact_mod_cast card_le_card w4
      have h2 := pC32 (Real.sqrt y)
      rw [max_eq_left (Real.sqrt_nonneg y)] at h2
      linarith
    have hsy : (Real.sqrt y + 1) * Real.log y ≤ y := by
      have hls : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := pC27 (by linarith)
      have h10 : (10 : ℝ) ≤ Real.sqrt y := by
        have : Real.sqrt 100 ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
        have hr : Real.sqrt 100 = 10 := by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have h14 : (3 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
        have : (81 : ℝ) ^ (1 / 4 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        have h81 : (81 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
          rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hsp : Real.sqrt y * (y ^ (1 / 4 : ℝ)) ^ 2 = y := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul z8.le,
          ← Real.rpow_add z8]
        norm_num
      have h9 : (Real.sqrt y + 1) * Real.log y ≤ (11 / 10 : ℝ) * Real.sqrt y *
          (4 * y ^ (1 / 4 : ℝ)) := by nlinarith
      rcases lt_or_ge y 625 with h625 | h625
      · have w1 : Real.log y ≤ 7 := by
          have : y < Real.exp 7 := by
            have he : (2 : ℝ) ^ (10 : ℕ) < Real.exp 7 := by
              have h2e : Real.log (2 ^ 10 : ℝ) < 7 := by
                rw [Real.log_pow]
                have := pC23.2
                norm_num
                linarith
              rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2 ^ 10)]
              exact Real.exp_lt_exp.mpr h2e
            linarith [show (625 : ℝ) < 2 ^ 10 by norm_num]
          exact ((Real.log_lt_iff_lt_exp z8).mpr this).le
        have z9 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt z8.le
        nlinarith
      · have h5 : (5 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
          have ht : (625 : ℝ) ^ (1 / 4 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) h625 (by norm_num)
          have h625' : (625 : ℝ) ^ (1 / 4 : ℝ) = 5 := by
            rw [show (625 : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          linarith
        nlinarith [Real.sqrt_nonneg y]
    nlinarith
  have hhi : ∑ p ∈ S_hi, (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2 ≤
      64 * y * Real.log y := by
    have z4 : ∀ p ∈ S_hi,
        (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2 ≤
          32 * Real.log y * Real.log (p : ℝ) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS1, hgt⟩
      have hpp : p.Prime := hpS p hpS1
      have z6 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le)
      have w0 : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log z6 (hSy p hpS1)
      have hpα : 6 / 5 ≤ (p : ℝ) ^ α := by
        have h1 : (Real.sqrt y) ^ α ≤ (p : ℝ) ^ α :=
          Real.rpow_le_rpow (Real.sqrt_nonneg y) hgt.le hαpos.le
        have h2 : (Real.sqrt y) ^ α = (y ^ α) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul z8.le, mul_comm, Real.rpow_mul z8.le]
        have h3 : (6 / 5 : ℝ) ≤ (y ^ α) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have : (6 / 5 : ℝ) ^ 2 ≤ y ^ α := by linarith
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
          exact Real.sqrt_le_sqrt this
        linarith
      have w3 : (p : ℝ) ^ α / ((p : ℝ) ^ α - 1) ^ 2 ≤ 32 := by
        rw [div_le_iff₀ (by nlinarith)]
        nlinarith
      have h1 : (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2 =
          ((p : ℝ) ^ α / ((p : ℝ) ^ α - 1) ^ 2) * (Real.log (p : ℝ) * Real.log (p : ℝ)) := by
        ring
      rw [h1]
      nlinarith
    have z7 : ∑ p ∈ S_hi, (p : ℝ) ^ α * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ α - 1) ^ 2 ≤
        32 * Real.log y * ∑ p ∈ S_hi, Real.log (p : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum z4
    have w4 : S_hi ⊆ (range (⌊y⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      have hp1 := (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (hSy p hp1))), hpS p hp1⟩
    have z3 : ∑ p ∈ S_hi, Real.log (p : ℝ) ≤ chebyshevTheta y :=
      sum_le_sum_of_subset_of_nonneg w4 fun p hp _ =>
        Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.one_le)
    nlinarith
  linarith

private theorem pC35 {s : ℕ} {y β : ℝ} (hy : 16 ≤ y)
    (hs_cov : (39 / 50 : ℝ) * y ≤ (Nat.nth Nat.Prime (s - 1) : ℝ)) (hs1 : 1 ≤ s)
    (hSy : ∀ p ∈ firstPrimes s, (p : ℝ) ≤ y)
    (hβ : 0 < β) (hyβ : y ^ β ≤ 3)
    (hth_lo : (92 / 100 : ℝ) * ((39 / 50 : ℝ) * y) ≤ chebyshevTheta ((39 / 50 : ℝ) * y))
    (hth_hi : chebyshevTheta (y / 2) ≤ (111 / 100 : ℝ) * (y / 2)) :
    (1 / 20 : ℝ) * y * Real.log y ≤ smoothVariance (firstPrimes s) β := by
  have z6 : 0 < y := by linarith
  have hly : 2 < Real.log y := by
    have : (2 : ℝ) ^ (4 : ℕ) ≤ y := by norm_num; linarith
    have hl : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log y := Real.log_le_log (by norm_num) this
    rw [Real.log_pow] at hl
    have := pC23.1
    norm_num at hl
    linarith
  set W := ((range (⌊(39 / 50 : ℝ) * y⌋₊ + 1)).filter Nat.Prime).filter
    fun p : ℕ => y / 2 < (p : ℝ)
  have z5 : W ⊆ firstPrimes s := by
    rw [pC6 hs1]
    intro p hp
    rcases mem_filter.mp (mem_filter.mp hp).1 with ⟨hr, hpp⟩
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hpp⟩
    have h1 : p ≤ ⌊(39 / 50 : ℝ) * y⌋₊ := Nat.le_of_lt_succ (mem_range.mp hr)
    have h2 : ⌊(39 / 50 : ℝ) * y⌋₊ ≤ Nat.nth Nat.Prime (s - 1) := by
      have : (⌊(39 / 50 : ℝ) * y⌋₊ : ℝ) ≤ (Nat.nth Nat.Prime (s - 1) : ℝ) :=
        le_trans (Nat.floor_le (by linarith)) hs_cov
      exact_mod_cast this
    omega
  have z7 : chebyshevTheta ((39 / 50 : ℝ) * y) - chebyshevTheta (y / 2) ≤
      ∑ p ∈ W, Real.log (p : ℝ) := by
    set A := (range (⌊(39 / 50 : ℝ) * y⌋₊ + 1)).filter Nat.Prime
    set B := (range (⌊y / 2⌋₊ + 1)).filter Nat.Prime
    have z0 : ∑ p ∈ A, Real.log (p : ℝ) =
        (∑ p ∈ W, Real.log (p : ℝ)) +
        ∑ p ∈ A.filter (fun p : ℕ => ¬ y / 2 < (p : ℝ)), Real.log (p : ℝ) := by
      simpa [W] using (Finset.sum_filter_add_sum_filter_not A
        (fun p : ℕ => y / 2 < (p : ℝ)) (fun p => Real.log (p : ℝ))).symm
    have z4 : A.filter (fun p : ℕ => ¬ y / 2 < (p : ℝ)) ⊆ B := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpA, hle⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (not_lt.mp hle))), (mem_filter.mp hpA).2⟩
    have w1 : ∑ p ∈ A.filter (fun p : ℕ => ¬ y / 2 < (p : ℝ)), Real.log (p : ℝ) ≤
        chebyshevTheta (y / 2) :=
      sum_le_sum_of_subset_of_nonneg z4 fun p hp _ =>
        Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.one_le)
    change ∑ p ∈ A, Real.log (p : ℝ) - chebyshevTheta (y / 2) ≤ _
    linarith
  have z2 : (16 / 100 : ℝ) * y ≤ ∑ p ∈ W, Real.log (p : ℝ) := by linarith
  have z1 : ∀ p ∈ W,
      (3 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.log y) * Real.log (p : ℝ) ≤
        (p : ℝ) ^ β * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ β - 1) ^ 2 := by
    intro p hp
    have hpS : p ∈ firstPrimes s := z5 hp
    have hpp : p.Prime := pC3 hpS
    have z3 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hgt : y / 2 < (p : ℝ) := (mem_filter.mp hp).2
    have hlp : (1 / 2 : ℝ) * Real.log y ≤ Real.log (p : ℝ) := by
      have h1 : Real.log (y / 2) ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hgt.le
      rw [Real.log_div z6.ne' (by norm_num)] at h1
      have := pC23.2
      linarith
    have hpβ1 : 1 < (p : ℝ) ^ β := Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hβ
    have hpβ3 : (p : ℝ) ^ β ≤ 3 := le_trans (Real.rpow_le_rpow z3.le (hSy p hpS) hβ.le) hyβ
    have z8 : (3 / 4 : ℝ) ≤ (p : ℝ) ^ β / ((p : ℝ) ^ β - 1) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
      nlinarith
    have w0 : (p : ℝ) ^ β * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ β - 1) ^ 2 =
        ((p : ℝ) ^ β / ((p : ℝ) ^ β - 1) ^ 2) * (Real.log (p : ℝ) * Real.log (p : ℝ)) := by
      ring
    rw [w0]
    have z9 : 0 ≤ Real.log (p : ℝ) := by linarith
    have h1 : (3 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.log y) ≤
        ((p : ℝ) ^ β / ((p : ℝ) ^ β - 1) ^ 2) * Real.log (p : ℝ) := by nlinarith
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 z9
  have h1 : (3 / 8 : ℝ) * Real.log y * ∑ p ∈ W, Real.log (p : ℝ) ≤
      ∑ p ∈ W, (p : ℝ) ^ β * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ β - 1) ^ 2 := by
    have heq : (3 / 8 : ℝ) * Real.log y = (3 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.log y) := by ring
    rw [heq, mul_sum]
    exact sum_le_sum z1
  have h2 : ∑ p ∈ W, (p : ℝ) ^ β * (Real.log (p : ℝ)) ^ 2 / ((p : ℝ) ^ β - 1) ^ 2 ≤
      smoothVariance (firstPrimes s) β := by
    unfold smoothVariance
    refine sum_le_sum_of_subset_of_nonneg z5 fun p _ _ => ?_
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) β) (sq_nonneg _))
      (sq_nonneg _)
  nlinarith

private theorem pC36 {K : ℝ} (hK : 2 ≤ K)
    (hth : ∀ t : ℝ, 2 ≤ t → chebyshevTheta t ≤ K * t) {x : ℝ} (hx : 4 ≤ x) :
    ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime,
        Real.log (x / (p : ℝ)) * Real.log (p : ℝ) ≤ 2 * K * x := by
  set N := ⌊x⌋₊
  have hN4 : 4 ≤ N := Nat.le_floor hx
  have z4 : 0 < x := by linarith
  have w3 : (N : ℝ) ≤ x := Nat.floor_le z4.le
  have w7 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have z0 : ∀ p ∈ (range (N + 1)).filter Nat.Prime,
      Real.log (x / (p : ℝ)) ≤ (∑ n ∈ Ico p N, (1 : ℝ) / (n : ℝ)) + 1 / (N : ℝ) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hr, hpp⟩
    have hpN : p ≤ N := Nat.le_of_lt_succ (mem_range.mp hr)
    have z7 : 0 < p := hpp.pos
    have z1 : Real.log ((N : ℝ) / (p : ℝ)) ≤ ∑ n ∈ Ico p N, (1 : ℝ) / (n : ℝ) := by
      have w6 : ∀ m : ℕ, p ≤ m →
          Real.log ((m : ℝ) / (p : ℝ)) ≤ ∑ n ∈ Ico p m, (1 : ℝ) / (n : ℝ) := by
        intro m hpm
        induction m, hpm using Nat.le_induction with
        | base => rw [div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp z7))]; simp
        | succ m hpm ih =>
          have z5 : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le z7 hpm)
          have w5 : ((m + 1 : ℕ) : ℝ) / (p : ℝ) =
              ((m : ℝ) / (p : ℝ)) * (1 + 1 / (m : ℝ)) := by
            push_cast
            field_simp
          rw [Finset.sum_Ico_succ_top hpm, w5,
            Real.log_mul (div_pos z5 (Nat.cast_pos.mpr z7)).ne'
              (ne_of_gt (add_pos zero_lt_one (one_div_pos.mpr z5)))]
          have hl1 : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
            have := Real.log_le_sub_one_of_pos (add_pos zero_lt_one (one_div_pos.mpr z5))
            linarith
          linarith
      exact w6 N hpN
    have w1 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have z2 : Real.log (x / (N : ℝ)) ≤ 1 / (N : ℝ) := by
      have h1 : Real.log (x / (N : ℝ)) ≤ x / (N : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos z4 w1)
      have h2 : x / (N : ℝ) - 1 ≤ 1 / (N : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ w1]
        have : (1 / (N : ℝ) + 1) * (N : ℝ) = (N : ℝ) + 1 := by field_simp; ring
        linarith
      exact le_trans h1 h2
    have w2 : x / (p : ℝ) = ((N : ℝ) / (p : ℝ)) * (x / (N : ℝ)) := by field_simp
    rw [w2, Real.log_mul (div_pos w1 (Nat.cast_pos.mpr z7)).ne' (div_pos z4 w1).ne']
    linarith
  set P := (range (N + 1)).filter Nat.Prime
  have h1 : ∑ p ∈ P, Real.log (x / (p : ℝ)) * Real.log (p : ℝ) ≤
      (∑ p ∈ P, (∑ n ∈ Ico p N, (1 : ℝ) / (n : ℝ)) * Real.log (p : ℝ)) +
      (1 / (N : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hlp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    have hb := z0 p hp
    have := mul_le_mul_of_nonneg_right hb hlp
    linarith
  have z6 : ∑ p ∈ P, (∑ n ∈ Ico p N, (1 : ℝ) / (n : ℝ)) * Real.log (p : ℝ) =
      ∑ n ∈ Ico 2 N, (1 / (n : ℝ)) *
        ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    trans ∑ p ∈ P, ∑ n ∈ Ico p N, (1 / (n : ℝ)) * Real.log (p : ℝ)
    · refine Finset.sum_congr rfl fun p _ => by rw [sum_mul]
    trans ∑ n ∈ Ico 2 N, ∑ p ∈ P.filter (fun p => p ≤ n),
        (1 / (n : ℝ)) * Real.log (p : ℝ)
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ => ⟨s.2, s.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨p, n⟩ h
        simp only [Finset.mem_sigma, mem_filter, mem_Ico, P, mem_range] at h ⊢
        exact ⟨⟨le_trans h.1.2.two_le h.2.1, h.2.2⟩, ⟨⟨h.1.1, h.1.2⟩, h.2.1⟩⟩
      · rintro ⟨p₁, n₁⟩ _ ⟨p₂, n₂⟩ _ h
        simp only [Sigma.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · rintro ⟨n, p⟩ h
        simp only [Finset.mem_sigma, mem_filter, mem_Ico, P, mem_range] at h
        exact ⟨⟨p, n⟩, Finset.mem_sigma.mpr ⟨mem_filter.mpr
          ⟨mem_range.mpr h.2.1.1, h.2.1.2⟩, mem_Ico.mpr ⟨h.2.2, h.1.2⟩⟩, rfl⟩
      · rintro ⟨p, n⟩ _
        rfl
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [← mul_sum]
      congr 2
      ext p
      simp only [P, mem_filter, mem_range]
      have hnN : n < N := (mem_Ico.mp hn).2
      exact ⟨fun h => ⟨by omega, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, by omega⟩⟩
  have z8 : ∑ n ∈ Ico 2 N, (1 / (n : ℝ)) *
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ K * (N : ℝ) := by
    have hle : ∑ n ∈ Ico 2 N, (1 / (n : ℝ)) *
        ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
        ∑ _n ∈ Ico 2 N, K := by
      refine sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
      have z9 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have htn : ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) =
          chebyshevTheta (n : ℝ) := by
        rw [chebyshevTheta, Nat.floor_natCast]
      rw [htn]
      have hb := hth (n : ℝ) (by exact_mod_cast hn2)
      have : (1 / (n : ℝ)) * (K * (n : ℝ)) = K := by field_simp
      nlinarith [one_div_pos.mpr z9]
    have z3 : ((Ico 2 N).card : ℝ) ≤ (N : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le N 2
    have w4 : ∑ _n ∈ Ico 2 N, K = ((Ico 2 N).card : ℝ) * K := by simp [sum_const, nsmul_eq_mul]
    rw [w4] at hle
    nlinarith
  have w0 : (1 / (N : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) ≤ K * x := by
    have w1 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (1 / (N : ℝ)) ≤ 1 := by
      rw [div_le_one w1]
      exact_mod_cast (by omega : 1 ≤ N)
    have h2 : ∑ p ∈ P, Real.log (p : ℝ) = chebyshevTheta x := rfl
    rw [h2]
    have h3 : 0 ≤ chebyshevTheta x :=
      sum_nonneg fun p hp =>
        Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.one_le)
    nlinarith [hth x (by linarith)]
  have hKN : K * (N : ℝ) ≤ K * x := mul_le_mul_of_nonneg_left w3 (by linarith)
  change ∑ p ∈ P, Real.log (x / (p : ℝ)) * Real.log (p : ℝ) ≤ 2 * K * x
  linarith

private theorem pC37 {K : ℝ} (hK : 2 ≤ K)
    (hth : ∀ t : ℝ, 2 ≤ t → chebyshevTheta t ≤ K * t)
    {z : ℝ} (hz : 100 ≤ z) :
    let γ : ℝ := Real.log 2 / Real.log z
    ∑ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime,
        (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤
      64 * K * z / (Real.log z) ^ 2 := by
  intro γ
  have w0 : 0 < z := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlz : 4 < Real.log z := by
    have h64 : (2 : ℝ) ^ (6 : ℕ) < z := by norm_num; linarith
    have hl : Real.log ((2 : ℝ) ^ (6 : ℕ)) < Real.log z := Real.log_lt_log (by norm_num) h64
    rw [Real.log_pow] at hl
    have := pC23.1
    norm_num at hl
    linarith
  have hγpos : 0 < γ := div_pos hl2 (by linarith)
  have hzγ : z ^ γ = 2 := by
    rw [Real.rpow_def_of_pos w0]
    have : Real.log z * (Real.log 2 / Real.log z) = Real.log 2 := mul_div_cancel₀ _ (by linarith)
    rw [this, Real.exp_log (by norm_num)]
  set P := (range (⌊z⌋₊ + 1)).filter Nat.Prime
  set P_lo := P.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt z
  set P_hi := P.filter fun p : ℕ => Real.sqrt z < (p : ℝ)
  have z1 : ∑ p ∈ P, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) =
      (∑ p ∈ P_lo, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2)) +
      (∑ p ∈ P_hi, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2)) := by
    simpa [P_lo, P_hi, not_le] using
      (Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ Real.sqrt z)
        (fun p => -Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2)).symm
  have z0 : ∀ p ∈ P,
      -Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2 =
        -Real.log (2 * (1 - (p : ℝ) ^ (-γ))) := by
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlt : (p : ℝ) ^ (-γ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)]
    ring
  have hlo : ∑ p ∈ P_lo, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤
      32 * K * z / (Real.log z) ^ 2 := by
    have w1 : ∀ p ∈ P_lo,
        -Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2 ≤ 2 * Real.log z := by
      intro p hp
      have hpP := (mem_filter.mp hp).1
      have hpp := (mem_filter.mp hpP).2
      rw [z0 p hpP]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hpr : (p : ℝ) ^ (-γ) ≤ (2 : ℝ) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by linarith)
      have h2γ : (1 : ℝ) + γ * Real.log 2 ≤ (2 : ℝ) ^ γ := by
        rw [Real.rpow_def_of_pos zero_lt_two]
        have := Real.add_one_le_exp (Real.log 2 * γ)
        linarith
      have z4 : (2 : ℝ) ^ (-γ) = 1 / (2 : ℝ) ^ γ := by rw [Real.rpow_neg zero_le_two, one_div]
      have hγl2 : γ * Real.log 2 ≤ 1 := by
        have := pC23.2
        have : γ * Real.log 2 = (Real.log 2) ^ 2 / Real.log z := by dsimp [γ]; ring
        rw [this, div_le_one (by linarith)]
        nlinarith
      have hlb : γ * Real.log 2 ≤ 2 * (1 - (p : ℝ) ^ (-γ)) := by
        have h1 : 2 * (1 - (2 : ℝ) ^ (-γ)) ≤ 2 * (1 - (p : ℝ) ^ (-γ)) := by linarith
        have h2 : γ * Real.log 2 ≤ 2 * (1 - 1 / (2 : ℝ) ^ γ) := by
          have hp2γ : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos zero_lt_two γ
          have v5 : 1 - 1 / (2 : ℝ) ^ γ = ((2 : ℝ) ^ γ - 1) / (2 : ℝ) ^ γ := by field_simp
          rw [v5, ← mul_div_assoc, le_div_iff₀ hp2γ]
          have h2γ_ub : (2 : ℝ) ^ γ ≤ 2 := by
            have hr := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2)
              (show γ ≤ 1 by
                dsimp [γ]; rw [div_le_one (by linarith)]; linarith [pC23.2])
            rwa [Real.rpow_one] at hr
          have h2γ_lb : 1 + γ * Real.log 2 ≤ (2 : ℝ) ^ γ := by
            rw [Real.rpow_def_of_pos zero_lt_two]
            linarith [Real.add_one_le_exp (Real.log 2 * γ)]
          have : γ * Real.log 2 * (2 : ℝ) ^ γ ≤ 2 * ((2 : ℝ) ^ γ - 1) := by
            have hm := mul_le_mul_of_nonneg_left h2γ_ub (mul_nonneg hγpos.le hl2.le)
            linarith
          linarith
        rw [z4] at h1
        linarith
      have v2 : Real.exp (-2 * Real.log z) ≤ γ * Real.log 2 := by
        have hr : Real.exp (-2 * Real.log z) = 1 / z ^ 2 := by
          rw [show -2 * Real.log z = Real.log (1 / z ^ 2) by
            rw [one_div, Real.log_inv, Real.log_pow]; ring,
            Real.exp_log (one_div_pos.mpr (sq_pos_of_pos w0))]
        rw [hr]
        dsimp [γ]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos w0) (by linarith)]
        have z8 : Real.log z ≤ z := le_trans (Real.log_le_sub_one_of_pos w0) (by linarith)
        have w5 : (4 / 10 : ℝ) ≤ Real.log 2 * Real.log 2 := by nlinarith [pC23.1]
        nlinarith [sq_nonneg (z - 4)]
      have v4 := Real.log_le_log (Real.exp_pos _) (le_trans v2 hlb)
      rw [Real.log_exp] at v4
      linarith
    have w8 : ∑ p ∈ P_lo, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤
        (P_lo.card : ℝ) * (2 * Real.log z) := by
      simpa [sum_const, nsmul_eq_mul] using sum_le_sum w1
    have v5 : P_lo ⊆ (range (⌊Real.sqrt z⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpP, hps⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hps)),
        (mem_filter.mp hpP).2⟩
    have z3 : (P_lo.card : ℝ) ≤ Real.sqrt z + 1 := by
      have h1 : (P_lo.card : ℝ) ≤
          (((range (⌊Real.sqrt z⌋₊ + 1)).filter Nat.Prime).card : ℝ) :=
        by exact_mod_cast card_le_card v5
      have h2 := pC32 (Real.sqrt z)
      rw [max_eq_left (Real.sqrt_nonneg z)] at h2
      linarith
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
    have hls : (Real.log z) ^ 3 ≤ 64 * z ^ (3 / 8 : ℝ) := by
      have h1 : Real.log (z ^ (1 / 8 : ℝ)) ≤ z ^ (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos w0 _)
      rw [Real.log_rpow w0] at h1
      have z5 : Real.log z ≤ 4 * z ^ (1 / 8 : ℝ) := by
        have ht : 0 < (1 / 2 : ℝ) * z ^ (1 / 8 : ℝ) :=
          mul_pos (by norm_num) (Real.rpow_pos_of_pos w0 _)
        have hl := Real.log_le_sub_one_of_pos ht
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos w0 _).ne',
          Real.log_rpow w0, show Real.log (1 / 2 : ℝ) = -Real.log 2 by simp] at hl
        have := pC23.2
        linarith
      have hp := pow_le_pow_left₀ (by linarith) z5 3
      have hr : (z ^ (1 / 8 : ℝ)) ^ 3 = z ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w0.le]
        norm_num
      calc (Real.log z) ^ 3 ≤ 64 * (z ^ (1 / 8 : ℝ)) ^ 3 := by linarith
        _ = 64 * z ^ (3 / 8 : ℝ) := by rw [hr]
    have h10 : (10 : ℝ) ≤ Real.sqrt z := by
      have : Real.sqrt 100 ≤ Real.sqrt z := Real.sqrt_le_sqrt hz
      have hr : Real.sqrt 100 = 10 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have w3 : Real.sqrt z * z ^ (3 / 8 : ℝ) ≤ z := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add w0]
      conv_rhs => rw [← Real.rpow_one z]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have v7 : Real.sqrt z + 1 ≤ (11 / 10 : ℝ) * Real.sqrt z := by linarith
    have _ := hls
    have hbd : (P_lo.card : ℝ) * (2 * Real.log z) * (Real.log z) ^ 2 ≤
        (11 / 5 : ℝ) * (Real.sqrt z * (Real.log z) ^ 3) := by
      have hnn : 0 ≤ (Real.log z) ^ 3 := pow_nonneg (by linarith) 3
      have hm := mul_le_mul_of_nonneg_right (le_trans z3 v7) hnn
      linarith
    have v9 : Real.sqrt z * (Real.log z) ^ 3 ≤ 28 * z := by
      have h1 : Real.log ((1 / 3 : ℝ) * z ^ (1 / 6 : ℝ)) ≤
          (1 / 3 : ℝ) * z ^ (1 / 6 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos w0 _))
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos w0 _).ne',
        Real.log_rpow w0] at h1
      have hl3 : -Real.log 3 < Real.log (1 / 3 : ℝ) + 1 / 100 := by simp
      have v3 : Real.log 3 < 115 / 100 := by
        have h3 : (3 : ℝ) < Real.exp (115 / 100) := by
          have h5' : (1 + (115 / 2000 : ℝ)) ^ (20 : ℕ) ≤ (Real.exp (115 / 2000 : ℝ)) ^ (20 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (115 / 2000 : ℝ)]) 20
          rw [← Real.exp_nat_mul, show (20 : ℕ) * (115 / 2000 : ℝ) = 115 / 100 by norm_num] at h5'
          have h5n : (3 : ℝ) < (1 + (115 / 2000 : ℝ)) ^ (20 : ℕ) := by norm_num
          linarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h3
      have _ := hl3
      have v0 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by simp
      rw [v0] at h1
      have z6 : Real.log z ≤ 2 * z ^ (1 / 6 : ℝ) + 1 := by linarith
      have z7 : Real.log z ≤ 3 * z ^ (1 / 6 : ℝ) := by
        have h1z : (1 : ℝ) ≤ z ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hp3 := pow_le_pow_left₀ (by linarith) z7 3
      have hr6 : (z ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt z := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w0.le, Real.sqrt_eq_rpow]
        norm_num
      have h27 : (Real.log z) ^ 3 ≤ 27 * Real.sqrt z := by
        calc (Real.log z) ^ 3 ≤ 27 * (z ^ (1 / 6 : ℝ)) ^ 3 := by linarith
          _ = 27 * Real.sqrt z := by rw [hr6]
      have v6 := mul_le_mul_of_nonneg_left h27 (Real.sqrt_nonneg z)
      have hzz : Real.sqrt z * (27 * Real.sqrt z) = 27 * z := by
        rw [mul_left_comm, Real.mul_self_sqrt w0.le]
      linarith
    have _ := w3
    nlinarith
  have hhi : ∑ p ∈ P_hi, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤
      32 * K * z / (Real.log z) ^ 2 := by
    have w1 : ∀ p ∈ P_hi,
        -Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2 ≤
          (16 * γ / Real.log z) * (Real.log (z / (p : ℝ)) * Real.log (p : ℝ)) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpP, hgt⟩
      have hpp := (mem_filter.mp hpP).2
      have w9 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hpz : (p : ℝ) ≤ z := by
        have h1 : p ≤ ⌊z⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hpP).1)
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le w0.le)
      rw [z0 p hpP]
      have hpγ_lb : (7 / 5 : ℝ) ≤ (p : ℝ) ^ γ := by
        have h1 : (Real.sqrt z) ^ γ ≤ (p : ℝ) ^ γ :=
          Real.rpow_le_rpow (Real.sqrt_nonneg z) hgt.le hγpos.le
        have h2 : (Real.sqrt z) ^ γ = Real.sqrt 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w0.le, mul_comm, Real.rpow_mul w0.le,
            hzγ, ← Real.sqrt_eq_rpow]
        have h3 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hpγ_ub : (p : ℝ) ^ γ ≤ 2 := by
        rw [← hzγ]
        exact Real.rpow_le_rpow w9.le hpz hγpos.le
      set t : ℝ := (2 - (p : ℝ) ^ γ) / (p : ℝ) ^ γ
      have z9 : 2 * (1 - (p : ℝ) ^ (-γ)) = 1 - t := by
        dsimp [t]
        rw [Real.rpow_neg w9.le]
        have hpγ0 : (p : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos w9 γ).ne'
        field_simp
        ring
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 / 2 := by
        dsimp [t]
        rw [div_le_iff₀ (by linarith)]
        linarith
      have v4 := pC26 ht0 ht1
      rw [z9]
      have w6 : t ≤ 2 * γ * Real.log (z / (p : ℝ)) := by
        have z2 : (p : ℝ) ^ γ = 2 * Real.exp (-γ * Real.log (z / (p : ℝ))) := by
          have hr : z / (p : ℝ) > 0 := div_pos w0 w9
          rw [show -γ * Real.log (z / (p : ℝ)) = Real.log ((p : ℝ) / z) * γ by
            rw [Real.log_div w9.ne' w0.ne', Real.log_div w0.ne' w9.ne']; ring,
            ← Real.rpow_def_of_pos (div_pos w9 w0),
            Real.div_rpow w9.le w0.le, hzγ]
          field_simp
        have v2 : 1 - γ * Real.log (z / (p : ℝ)) ≤ Real.exp (-γ * Real.log (z / (p : ℝ))) :=
          by simpa [neg_mul] using pC24 (γ * Real.log (z / (p : ℝ)))
        have w7 : 2 - (p : ℝ) ^ γ ≤ 2 * γ * Real.log (z / (p : ℝ)) := by linarith
        have hnn : 0 ≤ γ * Real.log (z / (p : ℝ)) :=
          mul_nonneg hγpos.le (Real.log_nonneg ((one_le_div w9).mpr hpz))
        dsimp [t]
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hlp : (1 / 2 : ℝ) * Real.log z ≤ Real.log (p : ℝ) := by
        have := Real.log_le_log (Real.sqrt_pos.mpr w0) hgt.le
        rw [Real.log_sqrt w0.le] at this
        linarith
      have h1 : 1 ≤ 2 * Real.log (p : ℝ) / Real.log z := by
        rw [one_le_div (by linarith)]
        linarith
      have hnn : 0 ≤ 4 * γ * Real.log (z / (p : ℝ)) :=
        mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div w9).mpr hpz))
      have h2 : -Real.log (1 - t) ≤ 4 * γ * Real.log (z / (p : ℝ)) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h1 hnn
      have v8 : 4 * γ * Real.log (z / (p : ℝ)) * (2 * Real.log (p : ℝ) / Real.log z) =
          (8 * γ / Real.log z) * (Real.log (z / (p : ℝ)) * Real.log (p : ℝ)) := by ring
      rw [v8] at h3
      have q0 : 0 ≤ (8 * γ / Real.log z) * (Real.log (z / (p : ℝ)) * Real.log (p : ℝ)) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith))
          (mul_nonneg (Real.log_nonneg ((one_le_div w9).mpr hpz)) (by linarith))
      have w4 : (16 * γ / Real.log z) * (Real.log (z / (p : ℝ)) * Real.log (p : ℝ)) =
          2 * ((8 * γ / Real.log z) * (Real.log (z / (p : ℝ)) * Real.log (p : ℝ))) := by ring
      linarith
    have w8 : ∑ p ∈ P_hi, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤
        (16 * γ / Real.log z) *
          ∑ p ∈ P, Real.log (z / (p : ℝ)) * Real.log (p : ℝ) := by
      have v5 : ∑ p ∈ P_hi, Real.log (z / (p : ℝ)) * Real.log (p : ℝ) ≤
          ∑ p ∈ P, Real.log (z / (p : ℝ)) * Real.log (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ P) fun p hp _ => by
          rcases mem_filter.mp hp with ⟨hr, hpp⟩
          have w9 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
          have hpz : (p : ℝ) ≤ z := le_trans
            (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr)) (Nat.floor_le w0.le)
          exact mul_nonneg (Real.log_nonneg ((one_le_div w9).mpr hpz))
            (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le))
      calc ∑ p ∈ P_hi, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2)
          ≤ (16 * γ / Real.log z) * ∑ p ∈ P_hi, Real.log (z / (p : ℝ)) * Real.log (p : ℝ) := by
            rw [mul_sum]; exact sum_le_sum w1
        _ ≤ _ := mul_le_mul_of_nonneg_left v5 (div_nonneg (by linarith) (by linarith))
    have w2 := pC36 hK hth (by linarith : (4 : ℝ) ≤ z)
    have hγ1 : γ ≤ 1 / Real.log z := by
      dsimp [γ]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      linarith [pC23.2]
    have w3 : (16 * γ / Real.log z) * (2 * K * z) ≤ 32 * K * z / (Real.log z) ^ 2 := by
      have h1 : 16 * γ / Real.log z ≤ 16 / (Real.log z) ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]
        have := mul_le_mul_of_nonneg_right hγ1 (sq_nonneg (Real.log z))
        have v8 : (1 / Real.log z) * (Real.log z) ^ 2 = Real.log z := by field_simp
        rw [v8] at this
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith : 0 ≤ 2 * K) w0.le)
      calc (16 * γ / Real.log z) * (2 * K * z) ≤ (16 / (Real.log z) ^ 2) * (2 * K * z) := h2
        _ = 32 * K * z / (Real.log z) ^ 2 := by ring
    exact le_trans w8 (le_trans (mul_le_mul_of_nonneg_left w2
      (div_nonneg (by linarith) (by linarith))) w3)
  have v1 : ∑ p ∈ P_lo, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤
      32 * K * z / (Real.log z) ^ 2 := le_trans hlo (by
    have hnn : 0 ≤ z / (Real.log z) ^ 2 := div_nonneg w0.le (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right (show K ≤ 32 * K by linarith) hnn
    have h1 : K * (z / (Real.log z) ^ 2) = K * z / (Real.log z) ^ 2 := by ring
    have h2 : 32 * K * (z / (Real.log z) ^ 2) = 32 * K * z / (Real.log z) ^ 2 := by ring
    linarith [h1, h2, hm])
  have q1 : 32 * K * z / (Real.log z) ^ 2 + 32 * K * z / (Real.log z) ^ 2 =
      64 * K * z / (Real.log z) ^ 2 := by ring
  exact le_trans (by rw [z1]; exact add_le_add v1 hhi) (le_of_eq q1)

private theorem pC38 {z : ℝ} (hz : 2 ≤ z) {m : ℕ} (hm : 1 ≤ m) :
    let γ : ℝ := Real.log 2 / Real.log z
    Real.log (regularDivisorRatio m) ≤
      γ * Real.log (m : ℝ) +
        (∑ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime,
          (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2)) -
        Real.log ((divisorCount m : ℝ) / (2 : ℝ) ^ m.primeFactors.card) := by
  intro γ
  have z6 : 0 < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hγ : 0 < γ := div_pos (Real.log_pos one_lt_two) hlz
  have hzγ : z ^ γ = 2 := by
    rw [Real.rpow_def_of_pos z6, mul_div_cancel₀ _ hlz.ne', Real.exp_log zero_lt_two]
  have z3 : 0 < (divisorCount m : ℝ) := Nat.cast_pos.mpr (pC11 hm)
  have z2 : 0 < (regularCount m : ℝ) := Nat.cast_pos.mpr (pC12 hm)
  have z5 : 0 < (2 : ℝ) ^ m.primeFactors.card := pow_pos zero_lt_two _
  have w5 : Real.log (regularDivisorRatio m) =
      Real.log (regularCount m : ℝ) - (m.primeFactors.card : ℝ) * Real.log 2 -
        Real.log ((divisorCount m : ℝ) / (2 : ℝ) ^ m.primeFactors.card) := by
    rw [regularDivisorRatio, Real.log_div z2.ne' z3.ne',
      Real.log_div z3.ne' z5.ne', Real.log_pow]
    ring
  rw [w5]
  have hsum_nn : ∀ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime,
      0 ≤ -Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2 := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hr, hpp⟩
    have z4 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hpz : (p : ℝ) ≤ z := le_trans
      (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr)) (Nat.floor_le z6.le)
    have hpγ : (p : ℝ) ^ γ ≤ 2 := by rw [← hzγ]; exact Real.rpow_le_rpow z4.le hpz hγ.le
    have z7 : (1 / 2 : ℝ) ≤ (p : ℝ) ^ (-γ) := by
      rw [Real.rpow_neg z4.le, one_div, inv_le_inv₀ zero_lt_two (Real.rpow_pos_of_pos z4 γ)]
      exact hpγ
    have hlt : (p : ℝ) ^ (-γ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
    have w4 : Real.log (1 - (p : ℝ) ^ (-γ)) ≤ Real.log (1 / 2 : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    simp only [one_div, Real.log_inv] at w4
    linarith
  rcases m.primeFactors.eq_empty_or_nonempty with hemp | hne
  · have hm1 : m = 1 := by
      by_contra hne1
      have hp := Nat.minFac_prime hne1
      have w0 : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
      rw [hemp] at w0
      exact Finset.notMem_empty _ w0
    subst hm1
    have hr1 : regularCount 1 = 1 := by
      have h := regularCount_support_recurrence_and_compression.2.2.2.2.2.1 1 le_rfl
      have hd1 : divisorCount 1 = 1 := by simp [divisorCount]
      have h1 : (1 : ℕ).primeFactors.card ≤ 1 := by simp
      rw [h.2.mpr h1, hd1]
    have hd1 : divisorCount 1 = 1 := by simp [divisorCount]
    have w2 : (1 : ℕ).primeFactors = ∅ := by simp
    simp only [hr1, hd1, w2, Finset.card_empty, Nat.cast_one,
      Nat.cast_zero, pow_zero, div_one, Real.log_one, mul_zero, zero_mul, sub_zero, zero_add]
    exact sum_nonneg hsum_nn
  · have hpS : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have z8 := (smoothCount_rankin_tilted_chebyshev_and_convexity m.primeFactors hne hpS).1
      m hm γ hγ
    rw [← regularCount_support_recurrence_and_compression.2.1 m hm] at z8
    have w4 := (Real.log_le_iff_le_exp z2).mpr z8
    have w1 : smoothCumulant m.primeFactors γ - (m.primeFactors.card : ℝ) * Real.log 2 =
        ∑ p ∈ m.primeFactors, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) := by
      simp [smoothCumulant, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have z0 : ∑ p ∈ m.primeFactors, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤
        ∑ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime,
          (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) := by
      set Q := m.primeFactors.filter fun p : ℕ => (p : ℝ) ≤ z
      have h1 : ∑ p ∈ m.primeFactors, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤
          ∑ p ∈ Q, (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) := by
        have hsp := (Finset.sum_filter_add_sum_filter_not m.primeFactors
          (fun p : ℕ => (p : ℝ) ≤ z)
          (fun p => -Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2)).symm
        have w3 : ∑ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z),
            (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) ≤ 0 := by
          refine Finset.sum_nonpos fun p hp => ?_
          rcases mem_filter.mp hp with ⟨hpm, hgt⟩
          have hpp := hpS p hpm
          have z4 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
          have hpγ : 2 < (p : ℝ) ^ γ := by
            rw [← hzγ]
            exact Real.rpow_lt_rpow z6.le (not_le.mp hgt) hγ
          have z7 : (p : ℝ) ^ (-γ) < 1 / 2 := by
            rw [Real.rpow_neg z4.le, one_div,
              inv_lt_inv₀ (Real.rpow_pos_of_pos z4 γ) zero_lt_two]
            exact hpγ
          have z9 : Real.log (1 / 2 : ℝ) ≤ Real.log (1 - (p : ℝ) ^ (-γ)) :=
            Real.log_le_log (by norm_num) (by linarith)
          simp only [one_div, Real.log_inv] at z9
          linarith
        linarith
      have z1 : Q ⊆ (range (⌊z⌋₊ + 1)).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_floor (mem_filter.mp hp).2)), hpS p (mem_filter.mp hp).1⟩
      exact le_trans h1 (sum_le_sum_of_subset_of_nonneg z1 fun p hp _ => hsum_nn p hp)
    linarith

private theorem pC39 {T : Finset ℕ} {k : ℕ} {y β : ℝ}
    (hypos : 0 < y) (hly : 34 < Real.log y) (hβ : 0 < β)
    (hyβ_lo : 2 + (11 / 10 : ℝ) / Real.log y ≤ y ^ β) (hyβ_ub3 : y ^ β ≤ 21 / 10)
    (hβ_ub : β ≤ (3 / 4 : ℝ) / Real.log y)
    (hT_card : T.card = k)
    (hk_ub : (k : ℝ) ≤ (1 / 200 : ℝ) * y / (Real.log y) ^ 2)
    (hk_lb : (15 / 3200 : ℝ) * y / (Real.log y) ^ 2 ≤ (k : ℝ))
    (hT_range : ∀ p ∈ T, (39 / 50 : ℝ) * y < (p : ℝ) ∧ (p : ℝ) ≤ y) :
    ((1 / 1600 : ℝ) * y / (Real.log y) ^ 3 ≤
      ∑ p ∈ T, (Real.log (1 - (p : ℝ) ^ (-β)) + Real.log 2)) ∧
    smoothMean T β ≤ (1 / 200 : ℝ) * y / Real.log y ∧
    (1 / 1000 : ℝ) * y / Real.log y ≤ smoothMean T β := by
  have z3 : 0 < Real.log y := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have z1 : Real.log (50 / 39 : ℝ) ≤ 1 / 4 := by
      have : (50 / 39 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
        have h2a : (10642 / 10000 : ℝ) ≤ (1 + (1 / 128 : ℝ)) ^ (8 : ℕ) := by norm_num
        have h2b : (1 + (1 / 128 : ℝ)) ^ (8 : ℕ) ≤ Real.exp (1 / 16 : ℝ) := by
          have h1e : (1 : ℝ) + 1 / 128 ≤ Real.exp (1 / 128 : ℝ) := by
            have := Real.add_one_le_exp (1 / 128 : ℝ); linarith
          have ht := pow_le_pow_left₀ (by norm_num) h1e 8
          rwa [← Real.exp_nat_mul, show (8 : ℕ) * (1 / 128 : ℝ) = 1 / 16 by norm_num] at ht
        have h2c : (10642 / 10000 : ℝ) ^ (4 : ℕ) ≤ (Real.exp (1 / 16 : ℝ)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10642 / 10000) (le_trans h2a h2b) 4
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (1 / 16 : ℝ) = 1 / 4 by norm_num] at h2c
        linarith [show (50 / 39 : ℝ) ≤ (10642 / 10000 : ℝ) ^ (4 : ℕ) by norm_num]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have z4 : ∀ p ∈ T,
        (2 / 15 : ℝ) / Real.log y ≤ Real.log (1 - (p : ℝ) ^ (-β)) + Real.log 2 := by
      intro p hp
      rcases hT_range p hp with ⟨hplo, hphi⟩
      have z6 : 0 < (p : ℝ) := by linarith
      have z0 : 1 - (3 / 16 : ℝ) / Real.log y ≤ ((p : ℝ) / y) ^ β := by
        have h1 : (39 / 50 : ℝ) ^ β ≤ ((p : ℝ) / y) ^ β :=
          Real.rpow_le_rpow (by norm_num) (by rw [le_div_iff₀ hypos]; linarith) hβ.le
        have h2 : (39 / 50 : ℝ) ^ β = Real.exp (-β * Real.log (50 / 39 : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num),
            show Real.log (39 / 50 : ℝ) = -Real.log (50 / 39 : ℝ) by
              rw [show (39 / 50 : ℝ) = (50 / 39 : ℝ)⁻¹ by norm_num, Real.log_inv]]
          congr 1; ring
        have h3 : 1 - β * Real.log (50 / 39 : ℝ) ≤ Real.exp (-β * Real.log (50 / 39 : ℝ)) :=
          by simpa [neg_mul] using pC24 (β * Real.log (50 / 39 : ℝ))
        have h4 : β * Real.log (50 / 39 : ℝ) ≤ (3 / 16 : ℝ) / Real.log y := by
          have hnn : 0 ≤ Real.log (50 / 39 : ℝ) := Real.log_nonneg (by norm_num)
          calc β * Real.log (50 / 39 : ℝ) ≤ ((3 / 4 : ℝ) / Real.log y) * (1 / 4) :=
                mul_le_mul hβ_ub z1 hnn (div_nonneg (by norm_num) z3.le)
            _ = (3 / 16 : ℝ) / Real.log y := by ring
        linarith
      have hpβ_lo : 2 + (7 / 10 : ℝ) / Real.log y ≤ (p : ℝ) ^ β := by
        have heq : (p : ℝ) ^ β = y ^ β * ((p : ℝ) / y) ^ β := by
          rw [Real.div_rpow z6.le hypos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hypos β).ne']
        rw [heq]
        have hnn : 0 ≤ 1 - (3 / 16 : ℝ) / Real.log y := by
          have : (3 / 16 : ℝ) / Real.log y ≤ 1 := (div_le_one z3).mpr (by linarith)
          linarith
        have hm := mul_le_mul hyβ_lo z0 hnn (by linarith [Real.rpow_pos_of_pos hypos β])
        have z9 : (2 + (11 / 10 : ℝ) / Real.log y) * (1 - (3 / 16 : ℝ) / Real.log y) =
            2 + (29 / 40 : ℝ) / Real.log y - (33 / 160 : ℝ) / (Real.log y) ^ 2 := by
          field_simp; ring
        have z2 : (33 / 160 : ℝ) / (Real.log y) ^ 2 ≤ (1 / 40 : ℝ) / Real.log y := by
          rw [div_le_div_iff₀ (sq_pos_of_pos z3) z3]
          nlinarith
        have w4 : (29 / 40 : ℝ) / Real.log y - (1 / 40 : ℝ) / Real.log y =
            (7 / 10 : ℝ) / Real.log y := by ring
        linarith
      have hpβ_hi : (p : ℝ) ^ β ≤ 3 := le_trans (Real.rpow_le_rpow z6.le hphi hβ.le) (by linarith)
      set u : ℝ := ((p : ℝ) ^ β - 2) / (p : ℝ) ^ β
      have z5 : (1 / 5 : ℝ) / Real.log y ≤ u := by
        have hpβ_pos : 0 < (p : ℝ) ^ β := Real.rpow_pos_of_pos z6 β
        dsimp [u]
        rw [div_le_div_iff₀ z3 hpβ_pos]
        have w1 : (7 / 10 : ℝ) ≤ ((p : ℝ) ^ β - 2) * Real.log y := (div_le_iff₀ z3).mp (by linarith)
        nlinarith
      have z7 : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_iff₀ (Real.rpow_pos_of_pos z6 β)]; linarith
      have hu0 : 0 ≤ u := le_trans (div_nonneg (by norm_num) z3.le) z5
      have w3 : Real.log (1 - (p : ℝ) ^ (-β)) + Real.log 2 = Real.log (1 + u) := by
        have hpβ0 : (p : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos z6 β).ne'
        have hlt : (p : ℝ) ^ (-β) < 1 := by
          rw [Real.rpow_neg z6.le]
          exact inv_lt_one_of_one_lt₀ (lt_of_lt_of_le one_lt_two
            (le_trans (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) z3.le])
              hpβ_lo))
        rw [← Real.log_mul (by linarith) zero_lt_two.ne']
        congr 1
        dsimp [u]
        rw [Real.rpow_neg z6.le]
        field_simp
        ring
      rw [w3]
      have hlg := pC25 hu0 z7
      calc (2 / 15 : ℝ) / Real.log y = (2 / 3 : ℝ) * ((1 / 5 : ℝ) / Real.log y) := by ring
        _ ≤ (2 / 3 : ℝ) * u := mul_le_mul_of_nonneg_left z5 (by norm_num)
        _ ≤ Real.log (1 + u) := hlg
    have w2 : (k : ℝ) * ((2 / 15 : ℝ) / Real.log y) ≤
        ∑ p ∈ T, (Real.log (1 - (p : ℝ) ^ (-β)) + Real.log 2) := by
      rw [← hT_card]
      simpa [sum_const, nsmul_eq_mul] using sum_le_sum z4
    have z8 : (1 / 1600 : ℝ) * y / (Real.log y) ^ 3 ≤
        (k : ℝ) * ((2 / 15 : ℝ) / Real.log y) := by
      have hm := mul_le_mul_of_nonneg_right hk_lb (div_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 15)
        z3.le)
      have heq : ((15 / 3200 : ℝ) * y / (Real.log y) ^ 2) * ((2 / 15 : ℝ) / Real.log y) =
          (1 / 1600 : ℝ) * y / (Real.log y) ^ 3 := by field_simp; ring
      rwa [heq] at hm
    exact le_trans z8 w2
  · have z4 : ∀ p ∈ T, Real.log (p : ℝ) / ((p : ℝ) ^ β - 1) ≤ Real.log y := by
      intro p hp
      rcases hT_range p hp with ⟨hplo, hphi⟩
      have z6 : 0 < (p : ℝ) := by linarith
      have hpβ2 : 2 ≤ (p : ℝ) ^ β := by
        have h1 : ((39 / 50 : ℝ) * y) ^ β ≤ (p : ℝ) ^ β :=
          Real.rpow_le_rpow (by linarith) hplo.le hβ.le
        rw [Real.mul_rpow (by norm_num) hypos.le] at h1
        have h2 : 1 - (1 / 4 : ℝ) / Real.log y ≤ (39 / 50 : ℝ) ^ β := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          have hs := pC24 (-Real.log (39 / 50 : ℝ) * β)
          have hl : -Real.log (39 / 50 : ℝ) ≤ 1 / 3 := by
            rw [show (39 / 50 : ℝ) = (50 / 39 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 39)
            linarith
          have : -Real.log (39 / 50 : ℝ) * β ≤ (1 / 4 : ℝ) / Real.log y := by
            calc -Real.log (39 / 50 : ℝ) * β ≤ (1 / 3) * ((3 / 4 : ℝ) / Real.log y) :=
                  mul_le_mul hl hβ_ub hβ.le (by norm_num)
              _ = (1 / 4 : ℝ) / Real.log y := by ring
          have hr : Real.log (39 / 50 : ℝ) * β = -(-Real.log (39 / 50 : ℝ) * β) := by ring
          rw [hr]
          linarith
        have h3 : 2 ≤ (2 + (11 / 10 : ℝ) / Real.log y) * (1 - (1 / 4 : ℝ) / Real.log y) := by
          have z9 : (2 + (11 / 10 : ℝ) / Real.log y) * (1 - (1 / 4 : ℝ) / Real.log y) =
              2 + (6 / 10 : ℝ) / Real.log y - (11 / 40 : ℝ) / (Real.log y) ^ 2 := by
            field_simp; ring
          rw [z9]
          have : (11 / 40 : ℝ) / (Real.log y) ^ 2 ≤ (6 / 10 : ℝ) / Real.log y := by
            rw [div_le_div_iff₀ (sq_pos_of_pos z3) z3]; nlinarith
          linarith
        have hnn : 0 ≤ 1 - (1 / 4 : ℝ) / Real.log y := by
          have : (1 / 4 : ℝ) / Real.log y ≤ 1 := (div_le_one z3).mpr (by linarith)
          linarith
        have hm := mul_le_mul hyβ_lo h2 hnn (by linarith [Real.rpow_pos_of_pos hypos β])
        linarith
      rw [div_le_iff₀ (by linarith)]
      have w0 : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log z6 hphi
      nlinarith
    have h1 : smoothMean T β ≤ (k : ℝ) * Real.log y := by
      rw [smoothMean, ← hT_card]
      simpa [sum_const, nsmul_eq_mul] using sum_le_sum z4
    have h2 := mul_le_mul_of_nonneg_right hk_ub z3.le
    rw [div_mul_eq_mul_div, show (1 / 200 : ℝ) * y * Real.log y / (Real.log y) ^ 2 =
      (1 / 200 : ℝ) * y / Real.log y by field_simp] at h2
    linarith
  · have z4 : ∀ p ∈ T, (1 / 4 : ℝ) * Real.log y ≤ Real.log (p : ℝ) / ((p : ℝ) ^ β - 1) := by
      intro p hp
      rcases hT_range p hp with ⟨hplo, hphi⟩
      have z6 : 0 < (p : ℝ) := by linarith
      have hpβ3 : (p : ℝ) ^ β ≤ 3 := le_trans (Real.rpow_le_rpow z6.le hphi hβ.le) (by linarith)
      have hlp : (1 / 2 : ℝ) * Real.log y ≤ Real.log (p : ℝ) := by
        have h1 : Real.log (y / 2) ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_div hypos.ne' two_ne_zero] at h1
        linarith [pC23.2]
      have hpβ1 : 1 < (p : ℝ) ^ β := by
        have hy2 : (2 : ℝ) < y := by
          by_contra hle; have := Real.log_le_log hypos (not_lt.mp hle)
          linarith [pC23.2]
        exact Real.one_lt_rpow (by linarith) hβ
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h1 : (k : ℝ) * ((1 / 4 : ℝ) * Real.log y) ≤ smoothMean T β := by
      rw [smoothMean, ← hT_card]
      simpa [sum_const, nsmul_eq_mul] using sum_le_sum z4
    have h2 := mul_le_mul_of_nonneg_right hk_lb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
      z3.le)
    have heq : ((15 / 3200 : ℝ) * y / (Real.log y) ^ 2) * ((1 / 4 : ℝ) * Real.log y) =
        (15 / 12800 : ℝ) * y / Real.log y := by field_simp; ring
    rw [heq] at h2
    have h3 : (1 / 1000 : ℝ) * y / Real.log y ≤ (15 / 12800 : ℝ) * y / Real.log y := by
      refine div_le_div_of_nonneg_right ?_ z3.le
      linarith
    linarith

private theorem pC40 {y : ℝ} (hy_big110 : (2 : ℝ) ^ (110 : ℕ) ≤ y) :
    (Real.log y) ^ 4 ≤ y ^ (1 / 2 : ℝ) ∧ (2 : ℝ) ^ (25 : ℕ) ≤ y / (Real.log y) ^ 4 := by
  have z0 : (2 : ℝ) ^ (50 : ℕ) ≤ y := le_trans (by norm_num) hy_big110
  have z3 : 0 < y := lt_of_lt_of_le (by norm_num) z0
  have z1 : 0 < Real.log y := Real.log_pos (lt_of_lt_of_le (by norm_num) z0)
  have h4 : (Real.log y) ^ 4 ≤ y ^ (1 / 2 : ℝ) := by
    have ht := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 10)
      (Real.rpow_pos_of_pos z3 (1 / 8 : ℝ)))
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos z3 _).ne', Real.log_rpow z3,
      show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num, Real.log_inv] at ht
    have z4 : Real.log (10 : ℝ) ≤ 3 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 10) (show (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)
        by norm_num)
      rw [Real.log_pow] at h; push_cast at h; linarith [pC23.2]
    have h80 : (80 : ℝ) ≤ y ^ (1 / 8 : ℝ) := by
      have h56 : (2 : ℝ) ^ (56 : ℕ) ≤ y := le_trans (by norm_num) hy_big110
      have h1 := Real.rpow_le_rpow (by norm_num) h56 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (56 : ℕ) * (1 / 8 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast] at h1
      linarith [show (80 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) by norm_num]
    have z2 : Real.log y ≤ y ^ (1 / 8 : ℝ) := by linarith
    calc (Real.log y) ^ 4 ≤ (y ^ (1 / 8 : ℝ)) ^ 4 := pow_le_pow_left₀ z1.le z2 4
      _ = y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul z3.le]; norm_num
  refine ⟨h4, (le_div_iff₀ (pow_pos z1 4)).mpr ?_⟩
  have h25 : (2 : ℝ) ^ (25 : ℕ) ≤ y ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) z0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (50 : ℕ) * (1 / 2 : ℝ) = (25 : ℕ) by norm_num, Real.rpow_natCast] at h1
  calc (2 : ℝ) ^ (25 : ℕ) * (Real.log y) ^ 4
      ≤ y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
        mul_le_mul h25 h4 (pow_nonneg z1.le 4) (Real.rpow_nonneg z3.le _)
    _ = y := by rw [← Real.rpow_add z3]; norm_num

private theorem pC41 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt (a * b) / b = Real.sqrt (a / b) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [Real.sqrt_mul ha, Real.sqrt_div ha, div_eq_iff hb.ne',
    show Real.sqrt a / Real.sqrt b * b = Real.sqrt a / Real.sqrt b * (Real.sqrt b * Real.sqrt b)
      from by rw [Real.mul_self_sqrt hb.le],
    ← mul_assoc, div_mul_cancel₀ _ hsb.ne']

private theorem pC42 {y : ℝ} (hy_big110 : (2 : ℝ) ^ (110 : ℕ) ≤ y)
    (hly_fourth : (Real.log y) ^ 4 ≤ y ^ (1 / 2 : ℝ)) :
    20 * Real.sqrt (y * Real.log y) ≤ (1 / 10000 : ℝ) * y / Real.log y := by
  have z1 : 0 < y := lt_of_lt_of_le (by norm_num) hy_big110
  have hly : 1 < Real.log y := (Real.lt_log_iff_exp_lt z1).mpr
    (lt_of_lt_of_le pC22 (le_trans (by norm_num) hy_big110))
  have z0 : 0 < Real.log y := by linarith
  rw [le_div_iff₀ z0]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) z1.le)
  have hrw : (20 * Real.sqrt (y * Real.log y) * Real.log y) ^ 2 =
      400 * y * (Real.log y) ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos z1 z0).le]; ring
  rw [hrw]
  have hl3 : (Real.log y) ^ 3 ≤ y ^ (1 / 2 : ℝ) := le_trans (by
    have := mul_le_mul_of_nonneg_left hly.le (pow_nonneg z0.le 3)
    linarith [show Real.log y * (Real.log y) ^ 3 = (Real.log y) ^ 4 by ring]) hly_fourth
  have h1 := mul_le_mul_of_nonneg_left hl3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) z1.le)
  have h2 : (400 * 10000 ^ 2 : ℝ) ≤ y ^ (1 / 2 : ℝ) := by
    have h80 : (2 : ℝ) ^ (80 : ℕ) ≤ y := le_trans (by norm_num) hy_big110
    have ht := Real.rpow_le_rpow (by norm_num) h80 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (2 : ℝ) 80, ← Real.rpow_mul (by norm_num),
      show (80 : ℕ) * (1 / 2 : ℝ) = (40 : ℕ) by norm_num, Real.rpow_natCast] at ht
    exact le_trans (by norm_num) ht
  have h3 := mul_le_mul_of_nonneg_right h2
    (mul_nonneg z1.le (Real.rpow_nonneg z1.le (1 / 2 : ℝ)))
  have hsp : y ^ (1 / 2 : ℝ) * (y * y ^ (1 / 2 : ℝ)) = y ^ 2 := by
    have hr : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by rw [← Real.rpow_add z1]; norm_num
    calc y ^ (1 / 2 : ℝ) * (y * y ^ (1 / 2 : ℝ))
        = y * (y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) := by ring
      _ = y ^ 2 := by rw [hr]; ring
  rw [hsp] at h3; linarith

private theorem pC43 {s i k : ℕ} {T : Finset ℕ} {y : ℝ}
    (hs1 : 1 ≤ s) (hy_big110 : (2 : ℝ) ^ (110 : ℕ) ≤ y)
    (hly_fourth : (Real.log y) ^ 4 ≤ y ^ (1 / 2 : ℝ))
    (hdisj : Disjoint (firstPrimes s) T) (hunion : firstPrimes i = firstPrimes s ∪ T)
    (hT_card : T.card = k) (hk_lb : (15 / 3200 : ℝ) * y / (Real.log y) ^ 2 ≤ (k : ℝ))
    (hT_range : ∀ p ∈ T, (39 / 50 : ℝ) * y < (p : ℝ) ∧ (p : ℝ) ≤ y)
    (hS_le_y : ∀ p ∈ firstPrimes s, (p : ℝ) ≤ y) :
    (∏ p ∈ firstPrimes s, p) * (2 * Nat.nth Nat.Prime (s - 1) + 5) ≤ primorial i := by
  have z5 : 0 < y := lt_of_lt_of_le (by norm_num) hy_big110
  have hly : 34 < Real.log y := by
    have hl := Real.log_le_log (by norm_num) (le_trans (by norm_num : (2 : ℝ) ^ (50 : ℕ) ≤
      (2 : ℝ) ^ (110 : ℕ)) hy_big110)
    rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.1]
  have z3 : 0 < Real.log y := by linarith
  rw [pC7, hunion, prod_union hdisj]
  refine Nat.mul_le_mul_left _ ?_
  have z1 : (Nat.nth Nat.Prime (s - 1) : ℝ) ≤ y :=
    hS_le_y _ (mem_image.mpr ⟨s - 1, mem_range.mpr (by omega), rfl⟩)
  have z2 : 0 < ∏ p ∈ T, p := prod_pos fun p hp => by
    have := (hT_range p hp).1; exact_mod_cast (show (0 : ℝ) < (p : ℝ) by linarith)
  have z4 : (15 / 6400 : ℝ) * y / Real.log y ≤ Real.log ((∏ p ∈ T, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp =>
      ne_of_gt (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 39 / 50) z5) (hT_range p hp).1)]
    have ht : ∀ p ∈ T, Real.log y ≤ 2 * Real.log (p : ℝ) := fun p hp => by
      have hl := Real.log_le_log (by linarith)
        (show y / 2 ≤ (p : ℝ) by linarith [(hT_range p hp).1])
      rw [Real.log_div z5.ne' two_ne_zero] at hl; linarith [pC23.2]
    have hs : (k : ℝ) * ((1 / 2 : ℝ) * Real.log y) ≤ ∑ p ∈ T, Real.log (p : ℝ) :=
      calc (k : ℝ) * ((1 / 2 : ℝ) * Real.log y)
          = ∑ _p ∈ T, (1 / 2 : ℝ) * Real.log y := by simp [hT_card]
        _ ≤ ∑ p ∈ T, Real.log (p : ℝ) := sum_le_sum fun p hp => by linarith [ht p hp]
    have hm := mul_le_mul_of_nonneg_right hk_lb
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) z3.le)
    have hr : ((15 / 3200 : ℝ) * y / (Real.log y) ^ 2) * ((1 / 2 : ℝ) * Real.log y) =
        (15 / 6400 : ℝ) * y / Real.log y := by field_simp; ring
    have _ := hs; rw [hr] at hm; exact le_trans hm hs
  have z0 : Real.log ((2 * Nat.nth Nat.Prime (s - 1) + 5 : ℕ) : ℝ) ≤
      (15 / 6400 : ℝ) * y / Real.log y := by
    have h1 : ((2 * Nat.nth Nat.Prime (s - 1) + 5 : ℕ) : ℝ) ≤ 3 * y := by push_cast; linarith
    have h2 : Real.log ((2 * Nat.nth Nat.Prime (s - 1) + 5 : ℕ) : ℝ) ≤ 2 * Real.log y := by
      calc Real.log ((2 * Nat.nth Nat.Prime (s - 1) + 5 : ℕ) : ℝ)
          ≤ Real.log (3 * y) := Real.log_le_log (Nat.cast_pos.mpr (by omega)) h1
        _ = Real.log 3 + Real.log y := Real.log_mul (by norm_num) z5.ne'
        _ ≤ 2 * Real.log y := by
            have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4)
            have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
            linarith [pC23.2]
    refine le_trans h2 ((le_div_iff₀ z3).mpr ?_)
    have h4 : (Real.log y) ^ 2 ≤ y ^ (1 / 2 : ℝ) := le_trans (by
      have h1' : (1 : ℝ) ≤ (Real.log y) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log y)]) hly_fourth
    have h5 : (2 * 6400 / 15 : ℝ) ≤ y ^ (1 / 2 : ℝ) := by
      have h20 : (2 : ℝ) ^ (20 : ℕ) ≤ y := le_trans (by norm_num) hy_big110
      have ht := Real.rpow_le_rpow (by norm_num) h20 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num),
        show (20 : ℕ) * (1 / 2 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast] at ht
      exact le_trans (by norm_num) ht
    have hm := mul_le_mul h5 h4 (sq_nonneg _) (Real.rpow_nonneg z5.le _)
    have hsp : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by rw [← Real.rpow_add z5]; norm_num
    rw [hsp] at hm; linarith
  exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr z2)).mp (le_trans z0 z4)

private theorem pC44 {S : Finset ℕ} (hS : S.Nonempty) (hpS : ∀ p ∈ S, p.Prime)
    {α β : ℝ} (hβ : 0 < β) (hM : smoothMean S β ≤ smoothMean S α) : α ≤ β := by
  by_contra hgt
  have hlt : β < α := not_le.mp hgt
  rcases hS with ⟨q, hq⟩
  have z0 : smoothMean S α < smoothMean S β := sum_lt_sum (fun p hp => by
    have hpp := hpS p hp
    exact div_le_div_of_nonneg_left (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le))
      (sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hβ))
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hpp.one_le)
        hlt.le) 1)) ⟨q, hq, by
    have hqp := hpS q hq
    exact div_lt_div_of_pos_left (Real.log_pos (by exact_mod_cast hqp.one_lt))
      (sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast hqp.one_lt) hβ))
      (sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hqp.one_lt) hlt) 1)⟩
  linarith

private theorem pC45 {y β α T₀ L : ℝ} (hy_big110 : (2 : ℝ) ^ (110 : ℕ) ≤ y)
    (hly : 34 < Real.log y) (hly_fourth : (Real.log y) ^ 4 ≤ y ^ (1 / 2 : ℝ))
    (hy_over_log4 : (2 : ℝ) ^ (25 : ℕ) ≤ y / (Real.log y) ^ 4)
    (hα_le_β : α ≤ β) (hβ_ub : β ≤ (3 / 4 : ℝ) / Real.log y)
    (hLT_nn : 0 ≤ L - T₀) (hLT_ub : L - T₀ ≤ Real.log 2 + 20 * Real.sqrt (y * Real.log y)) :
    β * (L - T₀) + α * (20 * Real.sqrt (y * Real.log y)) + 2 * Real.log 2 ≤
      (1 / 8000 : ℝ) * y / (Real.log y) ^ 3 := by
  have z2 : 0 < y := lt_of_lt_of_le (by norm_num) hy_big110
  have z1 : 0 < Real.log y := by linarith
  set Δ : ℝ := 20 * Real.sqrt (y * Real.log y)
  have hΔpos : 0 < Δ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos z2 z1))
  have h2 : β * (L - T₀) + α * Δ ≤ ((3 / 4 : ℝ) / Real.log y) * (Real.log 2 + 2 * Δ) := by
    have hαb : α ≤ (3 / 4 : ℝ) / Real.log y := le_trans hα_le_β hβ_ub
    have hm1 := mul_le_mul hβ_ub hLT_ub hLT_nn (div_nonneg (by norm_num) z1.le)
    have hm2 := mul_le_mul_of_nonneg_right hαb hΔpos.le
    linarith
  have hΔ_tiny : ((3 / 4 : ℝ) / Real.log y) * (2 * Δ) ≤ (1 / 16000 : ℝ) * y / (Real.log y) ^ 3 := by
    rw [show ((3 / 4 : ℝ) / Real.log y) * (2 * Δ) = (3 / 2 : ℝ) * Δ / Real.log y by ring,
      div_le_div_iff₀ z1 (pow_pos z1 3)]
    have hsq : ((3 / 2 : ℝ) * Δ * (Real.log y) ^ 3) ^ 2 ≤
        ((1 / 16000 : ℝ) * y * Real.log y) ^ 2 := by
      have z4 : ((3 / 2 : ℝ) * Δ * (Real.log y) ^ 3) ^ 2 = 900 * y * (Real.log y) ^ 7 := by
        dsimp [Δ]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos z2 z1).le]; ring
      rw [z4]
      have hle : Real.log y ≤ y ^ (1 / 8 : ℝ) := by
        by_contra hgt
        have hp := pow_lt_pow_left₀ (not_le.mp hgt) (Real.rpow_nonneg z2.le _)
          (by norm_num : 4 ≠ 0)
        rw [← Real.rpow_natCast, ← Real.rpow_mul z2.le,
          show (1 / 8 : ℝ) * (4 : ℕ) = 1 / 2 by norm_num] at hp
        linarith
      have z3 : (Real.log y) ^ 5 ≤ y ^ (5 / 8 : ℝ) :=
        calc (Real.log y) ^ 5 ≤ (y ^ (1 / 8 : ℝ)) ^ 5 := pow_le_pow_left₀ z1.le hle 5
          _ = y ^ (5 / 8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul z2.le]; norm_num
      have h38 : (900 * 16000 ^ 2 : ℝ) ≤ y ^ (3 / 8 : ℝ) :=
        calc (900 * 16000 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (38 : ℕ) := by norm_num
          _ = ((2 : ℝ) ^ (110 : ℕ)) ^ ((38 : ℝ) / 110) := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ ((2 : ℝ) ^ (110 : ℕ)) ^ (3 / 8 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ y ^ (3 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) hy_big110 (by norm_num)
      have hbd : (900 * 16000 ^ 2 : ℝ) * (Real.log y) ^ 5 ≤ y :=
        calc (900 * 16000 ^ 2 : ℝ) * (Real.log y) ^ 5
            ≤ y ^ (3 / 8 : ℝ) * y ^ (5 / 8 : ℝ) :=
              mul_le_mul h38 z3 (pow_nonneg z1.le 5) (Real.rpow_nonneg z2.le _)
          _ = y := by rw [← Real.rpow_add z2]; norm_num
      have z5 := mul_le_mul_of_nonneg_right hbd (mul_nonneg z2.le (sq_nonneg (Real.log y)))
      linarith [show (900 : ℝ) * y * (Real.log y) ^ 7 =
          (1 / 16000 ^ 2) * ((900 * 16000 ^ 2 * (Real.log y) ^ 5) * (y * (Real.log y) ^ 2)) by ring,
        show ((1 / 16000 : ℝ) * y * Real.log y) ^ 2 =
          (1 / 16000 ^ 2) * (y * (y * (Real.log y) ^ 2)) by ring]
    exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (by norm_num) z2.le) z1.le)
  have z0 : ((3 / 4 : ℝ) / Real.log y) * Real.log 2 + 2 * Real.log 2 ≤
      (1 / 16000 : ℝ) * y / (Real.log y) ^ 3 := by
    have h3 : ((3 / 4 : ℝ) / Real.log y) * Real.log 2 + 2 * Real.log 2 ≤ 2 := by
      have ha : (3 / 4 : ℝ) / Real.log y ≤ 1 / 4 := by rw [div_le_iff₀ z1]; linarith
      have hb := mul_le_mul_of_nonneg_right ha (Real.log_pos one_lt_two).le
      linarith [pC23.2]
    have h4 : (2 : ℝ) ≤ (1 / 16000 : ℝ) * y / (Real.log y) ^ 3 := by
      rw [le_div_iff₀ (pow_pos z1 3)]
      have h5 := (le_div_iff₀ (pow_pos z1 4)).mp hy_over_log4
      have h6 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log y by linarith)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ)) (pow_nonneg z1.le 3))
      linarith [show (2 : ℝ) ^ (25 : ℕ) * (Real.log y) ^ 4 =
        (Real.log y) * ((2 : ℝ) ^ (25 : ℕ) * (Real.log y) ^ 3) by ring,
        pow_pos z1 3]
    linarith
  linarith [show ((3 / 4 : ℝ) / Real.log y) * (Real.log 2 + 2 * Δ) =
      ((3 / 4 : ℝ) / Real.log y) * Real.log 2 + ((3 / 4 : ℝ) / Real.log y) * (2 * Δ) by ring,
    show (1 / 16000 : ℝ) * y / (Real.log y) ^ 3 + (1 / 16000 : ℝ) * y / (Real.log y) ^ 3 =
      (1 / 8000 : ℝ) * y / (Real.log y) ^ 3 by ring]

private theorem pC46 {s m : ℕ} (hs1 : 1 ≤ s) (hm1 : 1 ≤ m)
    (hmdiv : divisorCount m = 2 ^ (s + 1)) (hsm_le : smoothCount (firstPrimes s) m ≤ regularCount m)
    {y β : ℝ} (hy_big110 : (2 : ℝ) ^ (110 : ℕ) ≤ y) (hly : 34 < Real.log y)
    (hly_fourth : (Real.log y) ^ 4 ≤ y ^ (1 / 2 : ℝ))
    (hy_over_log4 : (2 : ℝ) ^ (25 : ℕ) ≤ y / (Real.log y) ^ 4)
    (hβ : 0 < β) (hyβ_ub : y ^ β ≤ 3) (hβ_ub : β ≤ (3 / 4 : ℝ) / Real.log y)
    (hps_lb : (39 / 50 : ℝ) * y < (Nat.nth Nat.Prime (s - 1) : ℝ))
    (hS_le_y : ∀ p ∈ firstPrimes s, (p : ℝ) ≤ y)
    (hth_y : (92 / 100 : ℝ) * y ≤ chebyshevTheta y ∧ chebyshevTheta y ≤ (111 / 100 : ℝ) * y)
    (hth_78 : (92 / 100 : ℝ) * ((39 / 50 : ℝ) * y) ≤ chebyshevTheta ((39 / 50 : ℝ) * y))
    (hth_50 : chebyshevTheta (y / 2) ≤ (111 / 100 : ℝ) * (y / 2))
    (hlogm_lb : chebyshevTheta y - Real.log 2 ≤ Real.log (m : ℝ))
    (hlogm_ub : Real.log (m : ℝ) ≤ chebyshevTheta y)
    (hMS_gap1 : Real.log 2 + 20 * Real.sqrt (y * Real.log y) <
      chebyshevTheta y - smoothMean (firstPrimes s) β)
    (hMS_gap2 : chebyshevTheta y - smoothMean (firstPrimes s) β ≤
      (1 / 200 : ℝ) * y / Real.log y) :
    β * chebyshevTheta y + smoothCumulant (firstPrimes s) β - (s : ℝ) * Real.log 2 -
        (3 / 8000 : ℝ) * y / (Real.log y) ^ 3 ≤
      Real.log (regularDivisorRatio m) := by
  have z7 : 0 < y := lt_of_lt_of_le (by norm_num) hy_big110
  have z5 : 0 < Real.log y := by linarith
  set Δ : ℝ := 20 * Real.sqrt (y * Real.log y)
  have hΔpos : 0 < Δ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos z7 z5))
  have hΔ_small : Δ ≤ (1 / 10000 : ℝ) * y / Real.log y := pC42 hy_big110 hly_fourth
  set T₀ : ℝ := Real.log (m : ℝ) - Δ
  have hT₀_pos : 0 < T₀ := by
    have : (1 / 10000 : ℝ) * y / Real.log y ≤ y / 10 := by
      rw [div_le_div_iff₀ z5 (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log y by linarith) z7.le]
    linarith [hth_y.1, pC23.2]
  have hS_calc := smoothCount_rankin_tilted_chebyshev_and_convexity (firstPrimes s)
    (pC5 hs1) (fun p hp => pC3 hp)
  rcases hS_calc.2.2.1 T₀ hT₀_pos with ⟨α, ⟨hαpos, hαeq⟩, _⟩
  have z4 : smoothMean (firstPrimes s) β < T₀ := by dsimp [T₀]; linarith
  have hα_le_β : α ≤ β := pC44 (pC5 hs1)
    (fun p hp => pC3 hp) hβ (by linarith)
  have z3 : (1 / 20 : ℝ) * y * Real.log y ≤ smoothVariance (firstPrimes s) β :=
    pC35 (by linarith) hps_lb.le hs1 hS_le_y hβ hyβ_ub hth_78 hth_50
  have z1 : (β * T₀ + smoothCumulant (firstPrimes s) β) -
      (α * T₀ + smoothCumulant (firstPrimes s) α) ≤
      (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 := by
    have ht := (hS_calc.2.2.2.2 α β hαpos hα_le_β).2
    rw [hαeq] at ht
    have z8 : (T₀ - smoothMean (firstPrimes s) β) ^ 2 ≤ ((1 / 200 : ℝ) * y / Real.log y) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by dsimp [T₀]; linarith) 2
    have hfr := div_le_div₀ (sq_nonneg _) z8
      (mul_pos two_pos (mul_pos (mul_pos (by norm_num) z7) z5)) (by linarith :
        2 * ((1 / 20 : ℝ) * y * Real.log y) ≤ 2 * smoothVariance (firstPrimes s) β)
    rw [show ((1 / 200 : ℝ) * y / Real.log y) ^ 2 / (2 * ((1 / 20 : ℝ) * y * Real.log y)) =
      (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 from by field_simp; ring] at hfr
    exact le_trans ht hfr
  have hyα_lb : 3 / 2 ≤ y ^ α := by
    by_contra hlt
    set A78 := (range (⌊(39 / 50 : ℝ) * y⌋₊ + 1)).filter Nat.Prime
    have w0 : A78 ⊆ firstPrimes s := by
      rw [pC6 hs1]; intro p hp
      rcases mem_filter.mp hp with ⟨hr, hpp⟩
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hpp⟩
      have h2 := le_trans (Nat.floor_le (by linarith : (0 : ℝ) ≤ (39 / 50) * y)) hps_lb.le
      have h3 : ⌊(39 / 50 : ℝ) * y⌋₊ ≤ Nat.nth Nat.Prime (s - 1) := by exact_mod_cast h2
      have := mem_range.mp hr; omega
    have ha : 2 * chebyshevTheta ((39 / 50 : ℝ) * y) ≤
        ∑ p ∈ A78, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) := by
      change 2 * ∑ p ∈ A78, Real.log (p : ℝ) ≤ _
      rw [mul_sum]; refine sum_le_sum fun p hp => ?_
      have hpp := (mem_filter.mp hp).2
      have hpα : (p : ℝ) ^ α < 3 / 2 := lt_of_le_of_lt
        (Real.rpow_le_rpow (Nat.cast_nonneg p) (hS_le_y p (w0 hp)) hαpos.le) (not_le.mp hlt)
      have hp1 : 1 < (p : ℝ) ^ α := Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hαpos
      rw [le_div_iff₀ (by linarith)]
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      linarith [mul_le_mul_of_nonneg_left (show (p : ℝ) ^ α - 1 ≤ 1 / 2 by linarith) hlp]
    have hb : ∑ p ∈ A78, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤ smoothMean (firstPrimes s) α :=
      sum_le_sum_of_subset_of_nonneg w0 fun p hp _ => by
        have h1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (pC3 hp).one_le
        exact div_nonneg (Real.log_nonneg h1) (sub_nonneg.mpr (Real.one_le_rpow h1 hαpos.le))
    linarith [le_trans ha hb, hth_78, hth_y.2]
  have hVS_α : smoothVariance (firstPrimes s) α ≤ Δ ^ 2 / 4 := by
    have hv := pC34 (fun p hp => pC3 hp) (by linarith) hS_le_y
      hαpos hyα_lb (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le_β)
        (by linarith)) (by linarith [hth_y.2])
    have hd : Δ ^ 2 / 4 = 100 * y * Real.log y := by
      dsimp [Δ]; rw [mul_pow, Real.sq_sqrt (mul_pos z7 z5).le]; ring
    linarith
  have z6 := hS_calc.2.1 m hm1 α Δ hαpos hΔpos (by rw [hαeq]; dsimp [T₀]; linarith) hVS_α
  have hrm : (1 / 2 : ℝ) * Real.exp (α * (T₀ - Δ) + smoothCumulant (firstPrimes s) α) ≤
      (regularCount m : ℝ) := by
    rw [hαeq] at z6; exact le_trans z6 (Nat.cast_le.mpr hsm_le)
  have z2 : α * T₀ + smoothCumulant (firstPrimes s) α - α * Δ - Real.log 2 ≤
      Real.log (regularCount m : ℝ) := by
    have h1 := Real.log_le_log (mul_pos (by norm_num) (Real.exp_pos _)) hrm
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    simp only [one_div, Real.log_inv] at h1; linarith
  have z0 : Real.log (regularDivisorRatio m) =
      Real.log (regularCount m : ℝ) - ((s : ℝ) + 1) * Real.log 2 := by
    rw [regularDivisorRatio, Real.log_div (Nat.cast_pos.mpr (pC12 hm1)).ne'
      (Nat.cast_pos.mpr (pC11 hm1)).ne', hmdiv]
    push_cast; rw [Real.log_pow]; push_cast; ring
  have z9 := pC45 (T₀ := T₀) (L := chebyshevTheta y) hy_big110 hly hly_fourth
    hy_over_log4 hα_le_β hβ_ub (by dsimp [T₀]; linarith) (by dsimp [T₀]; linarith)
  linarith [show β * T₀ = β * chebyshevTheta y - β * (chebyshevTheta y - T₀) by ring,
    show (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 + (1 / 8000 : ℝ) * y / (Real.log y) ^ 3 =
      (3 / 8000 : ℝ) * y / (Real.log y) ^ 3 by ring,
    show ((s : ℝ) + 1) * Real.log 2 = (s : ℝ) * Real.log 2 + Real.log 2 by ring]

private theorem pC47 {y : ℝ} (hypos : 0 < y) (hly : 34 < Real.log y)
    (hy_over_log4 : (2 : ℝ) ^ (25 : ℕ) ≤ y / (Real.log y) ^ 4) :
    let k : ℕ := ⌊(1 / 200 : ℝ) * y / (Real.log y) ^ 2⌋₊
    (k : ℝ) ≤ (1 / 200 : ℝ) * y / (Real.log y) ^ 2 ∧
    (15 / 3200 : ℝ) * y / (Real.log y) ^ 2 ≤ (k : ℝ) ∧
    2 ≤ k ∧ (k : ℝ) + 2 ≤ (1 / 40 : ℝ) * y / Real.log y := by
  intro k
  have z2 : 0 < Real.log y := by linarith
  have h5 := (le_div_iff₀ (pow_pos z2 4)).mp hy_over_log4
  have z0 : (Real.log y) ^ 2 ≤ (Real.log y) ^ 4 := by
    have hm := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ Real.log y by
      linarith)) (sq_nonneg (Real.log y))
    linarith [show (Real.log y) ^ 2 * (Real.log y) ^ 2 = (Real.log y) ^ 4 by ring]
  have z1 : (2 : ℝ) ^ (25 : ℕ) * (Real.log y) ^ 2 ≤ y :=
    le_trans (mul_le_mul_of_nonneg_left z0 (by norm_num)) h5
  have z3 : (k : ℝ) ≤ (1 / 200 : ℝ) * y / (Real.log y) ^ 2 :=
    Nat.floor_le (div_nonneg (by linarith) (sq_nonneg _))
  have z4 : (15 / 3200 : ℝ) * y / (Real.log y) ^ 2 ≤ (k : ℝ) := by
    have h1 : (1 / 200 : ℝ) * y / (Real.log y) ^ 2 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (1 : ℝ) ≤ (1 / 3200 : ℝ) * y / (Real.log y) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos z2)]
      have h3 : (1 : ℝ) ≤ (Real.log y) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    linarith [show (1 / 200 : ℝ) * y / (Real.log y) ^ 2 - (1 / 3200 : ℝ) * y / (Real.log y) ^ 2 =
      (15 / 3200 : ℝ) * y / (Real.log y) ^ 2 by ring]
  have hk2 : 2 ≤ k := by
    have h1 : (3 : ℝ) ≤ (15 / 3200 : ℝ) * y / (Real.log y) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos z2)]
      have h3 : (1 : ℝ) ≤ (Real.log y) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (k : ℝ))
  have z6 : (k : ℝ) + 2 ≤ (1 / 40 : ℝ) * y / Real.log y := by
    have ha : (1 / 200 : ℝ) * y / (Real.log y) ^ 2 ≤ (1 / 80 : ℝ) * y / Real.log y := by
      rw [div_le_div_iff₀ (sq_pos_of_pos z2) z2]
      have hm := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Real.log y by linarith)
        (mul_nonneg hypos.le z2.le)
      linarith [mul_nonneg hypos.le z2.le,
        show (y * Real.log y) * Real.log y = y * (Real.log y) ^ 2 by ring]
    have hb : (2 : ℝ) ≤ (1 / 80 : ℝ) * y / Real.log y := by
      rw [le_div_iff₀ z2]
      have z5 : Real.log y ≤ (Real.log y) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Real.log y by linarith) z2.le
        linarith [sq (Real.log y)]
      linarith
    linarith [show (1 / 80 : ℝ) * y / Real.log y + (1 / 80 : ℝ) * y / Real.log y =
      (1 / 40 : ℝ) * y / Real.log y by ring]
  exact ⟨z3, z4, hk2, z6⟩

private theorem pC48 :
    ∃ I₀ : ℕ, 4 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i →
      let y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
      (∀ β : ℝ, 0 < β → smoothMean (firstPrimes i) β = Real.log (primorial i : ℝ) →
        ∃ k q : ℕ, 2 ≤ k ∧ k < i ∧ q.Prime ∧ Nat.nth Nat.Prime (i - k - 1) < q ∧
          Squarefree (primorial (i - k) * q) ∧
          (primorial (i - k) * q).primeFactors.card = i - k + 1 ∧
          primorial i ≤ 2 * (primorial (i - k) * q) ∧
          primorial (i - k) * q < primorial i ∧
          β * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) β -
              (i : ℝ) * Real.log 2 + (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 ≤
            Real.log (regularDivisorRatio (primorial (i - k) * q))) := by
  rcases chebyshev_theta_two_sided_sandwich with ⟨hA1, hA2, hlogP, _, hshort⟩
  rcases hshort (39 / 50) (by norm_num) (by norm_num) with ⟨X_sh, _, hX_sh⟩
  rcases pC30 with ⟨X_th, _, hX_th⟩
  rcases pC33 with ⟨I_idx, _, hI_idx⟩
  rcases primorial_saddle_point_asymptotics with ⟨_, ⟨I_sp, _, hI_sp⟩⟩
  set Y_min : ℝ := max (max X_sh (2 * X_th)) ((2 : ℝ) ^ (110 : ℕ))
  set I₀ : ℕ := max (max I_idx I_sp) (⌊Y_min⌋₊ + 10)
  refine ⟨I₀, by omega, fun i hi => ?_⟩
  intro y β hβ hβeq
  have hi_sp : I_sp ≤ i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
  have w8 : Y_min ≤ y := by
    have h1 : i - 1 + 2 ≤ Nat.nth Nat.Prime (i - 1) := pC2 (i - 1)
    have h2 : ⌊Y_min⌋₊ + 1 ≤ Nat.nth Nat.Prime (i - 1) := by
      have : ⌊Y_min⌋₊ + 10 ≤ i := le_trans (le_max_right _ _) hi
      omega
    exact le_trans (Nat.lt_floor_add_one Y_min).le (by dsimp only [y]; exact_mod_cast h2)
  have w9 : X_sh ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w8
  have w4 : 2 * X_th ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w8
  have hy_big110 : (2 : ℝ) ^ (110 : ℕ) ≤ y := le_trans (le_max_right _ _) w8
  have w2 : (2 : ℝ) ^ (50 : ℕ) ≤ y := le_trans (by norm_num) hy_big110
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) w2
  have hly : 34 < Real.log y := by
    have hl := Real.log_le_log (by norm_num) w2
    rw [Real.log_pow] at hl
    have := pC23.1
    norm_num at hl
    linarith
  have w1 : 0 < Real.log y := by linarith
  rcases pC40 hy_big110 with ⟨hly_fourth, hy_over_log4⟩
  rcases hI_sp i hi_sp β hβ hβeq with ⟨hyβ_lo, hyβ_hi⟩
  have hyβ_ub3 : y ^ β ≤ 21 / 10 := by
    have : (5 / 2 : ℝ) / Real.log y ≤ 1 / 10 := by rw [div_le_iff₀ w1]; linarith
    linarith
  have hβ_ub : β ≤ (3 / 4 : ℝ) / Real.log y := by
    have h1 : Real.log (y ^ β) ≤ Real.log (21 / 10 : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hypos β) hyβ_ub3
    rw [Real.log_rpow hypos] at h1
    have h21 : Real.log (21 / 10 : ℝ) ≤ 3 / 4 := by
      have : Real.log (21 / 10 : ℝ) = Real.log 2 + Real.log (21 / 20 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h20 : Real.log (21 / 20 : ℝ) ≤ 1 / 20 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 20)
        linarith
      linarith [pC23.2]
    rw [le_div_iff₀ w1]
    linarith
  set k : ℕ := ⌊(1 / 200 : ℝ) * y / (Real.log y) ^ 2⌋₊
  rcases pC47 hypos hly hy_over_log4 with ⟨hk_ub, hk_lb, hk2, hk_w⟩
  set W_tail := (range (⌊y⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ (39 / 50 : ℝ) * y < (p : ℝ)
  have z6 : (1 / 40 : ℝ) * y / Real.log y ≤ (W_tail.card : ℝ) :=
    le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hypos.le) w1.le) (hX_sh y w9)
  have z9 : k + 2 ≤ W_tail.card := by exact_mod_cast le_trans hk_w z6
  have w7 : W_tail ⊆ firstPrimes i := by
    rw [pC6 (by omega)]
    have hf : ⌊y⌋₊ = Nat.nth Nat.Prime (i - 1) := Nat.floor_natCast _
    rw [← hf]
    exact fun p hp => mem_filter.mpr
      ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hki : k + 1 < i := by
    have := card_le_card w7
    rw [pC4] at this
    omega
  set s : ℕ := i - k
  have hs1 : 1 ≤ s := by omega
  have w6 : (39 / 50 : ℝ) * y < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
    by_contra hle
    have v4 : W_tail ⊆ (Ico s i).image (Nat.nth Nat.Prime) := by
      intro p hp
      have hp1 : p ∈ firstPrimes i := w7 hp
      rcases mem_image.mp hp1 with ⟨j, hj, rfl⟩
      refine mem_image.mpr ⟨j, mem_Ico.mpr ⟨?_, mem_range.mp hj⟩, rfl⟩
      by_contra hjs
      have v3 : Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime (s - 1) := pC1.monotone (by omega)
      have v0 : (Nat.nth Nat.Prime j : ℝ) ≤ (Nat.nth Nat.Prime (s - 1) : ℝ) := by exact_mod_cast v3
      have hgt : (39 / 50 : ℝ) * y < (Nat.nth Nat.Prime j : ℝ) := (mem_filter.mp hp).2.2
      exact absurd (lt_of_lt_of_le hgt (le_trans v0 (not_lt.mp hle))) (lt_irrefl _)
    have h1 := card_le_card v4
    have h2 : ((Ico s i).image (Nat.nth Nat.Prime)).card ≤ i - s := by
      simpa only [Nat.card_Ico] using Finset.card_image_le (s := Ico s i)
        (f := Nat.nth Nat.Prime)
    omega
  set T : Finset ℕ := (Ico s i).image (Nat.nth Nat.Prime)
  have v1 : Disjoint (firstPrimes s) T := by
    rw [disjoint_left]
    intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨a, ha, rfl⟩
    rcases mem_image.mp hp2 with ⟨b, hb, heq⟩
    have hab := pC1.injective heq
    have ha' := mem_range.mp ha
    have hb' := mem_Ico.mp hb
    omega
  have w0 : firstPrimes i = firstPrimes s ∪ T := by
    have hru : range i = range s ∪ Ico s i := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    dsimp only [firstPrimes, T]; rw [hru, image_union]
  have hT_card : T.card = k := by
    rw [card_image_of_injective _ pC1.injective, Nat.card_Ico]
    omega
  have hT_range : ∀ p ∈ T, (39 / 50 : ℝ) * y < (p : ℝ) ∧ (p : ℝ) ≤ y := by
    intro p hp
    rcases mem_image.mp hp with ⟨j, hj, rfl⟩
    rcases mem_Ico.mp hj with ⟨hjs, hji⟩
    constructor
    · have : (Nat.nth Nat.Prime (s - 1) : ℝ) < (Nat.nth Nat.Prime j : ℝ) :=
        by exact_mod_cast pC1 (by omega)
      linarith
    · dsimp only [y]; exact_mod_cast pC1.monotone (by omega)
  have z8 : ∀ p ∈ firstPrimes s, (p : ℝ) ≤ y := by
    intro p hp
    rcases mem_image.mp hp with ⟨j, hj, rfl⟩
    have hj' := mem_range.mp hj
    dsimp only [y]; exact_mod_cast pC1.monotone (by omega)
  rcases pC39 hypos hly hβ hyβ_lo hyβ_ub3 hβ_ub hT_card hk_ub hk_lb hT_range
    with ⟨hT_gain, hMT_ub, hMT_lb⟩
  have z0 : (∏ p ∈ firstPrimes s, p) * (2 * Nat.nth Nat.Prime (s - 1) + 5) ≤
      primorial i :=
    pC43 hs1 hy_big110 hly_fourth v1 w0 hT_card hk_lb hT_range z8
  have z7 : 2 ≤ Nat.nth Nat.Prime (s - 1) := (pC0 (s - 1)).two_le
  rcases pC21 (fun p hp => pC3 hp)
    (fun p hp => by
      rcases mem_image.mp hp with ⟨j, hj, rfl⟩
      exact pC1.monotone (by have := mem_range.mp hj; omega))
    z7 z0 with
    ⟨q, hqp, hpsq, hmsq, _, hmcard, hmdiv, hP2m, hmP, hsm_le⟩
  rw [← pC7 s] at hmsq hmcard hmdiv hP2m hmP hsm_le
  rw [pC4] at hmcard hmdiv
  set m : ℕ := primorial s * q
  have hm1 : 1 ≤ m := Nat.mul_pos (pC8 s) hqp.pos
  set Δ : ℝ := 20 * Real.sqrt (y * Real.log y)
  have hΔpos : 0 < Δ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hypos w1))
  have hΔ_small : Δ ≤ (1 / 10000 : ℝ) * y / Real.log y := pC42 hy_big110 hly_fourth
  have v2 := hX_th y (by linarith)
  have w5 := hX_th ((39 / 50 : ℝ) * y) (by linarith)
  have w3 := hX_th (y / 2) (by linarith)
  have z4 : Real.log (primorial i : ℝ) = chebyshevTheta y := hlogP i (by omega)
  have z3 : Real.log (primorial i : ℝ) - Real.log 2 ≤ Real.log (m : ℝ) := by
    have v0 : (primorial i : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hP2m
    have hl := Real.log_le_log (Nat.cast_pos.mpr (pC8 i)) v0
    rw [Real.log_mul two_ne_zero (Nat.cast_pos.mpr hm1).ne'] at hl
    linarith
  have z5 : Real.log (m : ℝ) ≤ Real.log (primorial i : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hm1) (by exact_mod_cast hmP.le)
  have z2 : smoothMean (firstPrimes i) β = smoothMean (firstPrimes s) β + smoothMean T β :=
    by rw [smoothMean, w0, sum_union v1]; rfl
  have hl2_le_Δ : Real.log 2 ≤ Δ := by
    dsimp only [Δ]
    have h1 : (1 : ℝ) ≤ Real.sqrt (y * Real.log y) :=
      (Real.le_sqrt zero_le_one (mul_nonneg hypos.le w1.le)).mpr
        (le_trans (show (1 : ℝ) ^ 2 ≤ y * 1 by linarith)
          (mul_le_mul_of_nonneg_left (by linarith) hypos.le))
    linarith [pC23.2]
  have v5 := pC46 hs1 hm1 hmdiv hsm_le hy_big110 hly hly_fourth hy_over_log4
    hβ (by linarith) hβ_ub w6 z8 v2 w5.1 w3.2
    (by linarith) (by linarith)
    (by rw [← z4, ← hβeq, z2]; dsimp only [Δ] at hl2_le_Δ hΔ_small
        linarith [div_pos hypos w1,
          show (1 / 10000 : ℝ) * y / Real.log y = (1 / 10000) * (y / Real.log y) by ring,
          show (1 / 1000 : ℝ) * y / Real.log y = (1 / 1000) * (y / Real.log y) by ring])
    (by linarith)
  rw [← z4] at v5
  have z1 : smoothCumulant (firstPrimes s) β - smoothCumulant (firstPrimes i) β +
      ((i : ℝ) - (s : ℝ)) * Real.log 2 =
      ∑ p ∈ T, (Real.log (1 - (p : ℝ) ^ (-β)) + Real.log 2) := by
    have his : (i : ℝ) - (s : ℝ) = (T.card : ℝ) := by
      rw [hT_card]
      have hc : (s : ℝ) + (k : ℝ) = (i : ℝ) := by exact_mod_cast (show s + k = i by omega)
      linarith
    rw [his, smoothCumulant, smoothCumulant, w0, sum_union v1,
      sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  refine ⟨k, q, hk2, by omega, hqp, hpsq, hmsq, hmcard, hP2m, hmP, ?_⟩
  linarith [show ((i : ℝ) - (s : ℝ)) * Real.log 2 =
      (i : ℝ) * Real.log 2 - (s : ℝ) * Real.log 2 by ring,
    show (1 / 1600 : ℝ) * y / (Real.log y) ^ 3 - (3 / 8000 : ℝ) * y / (Real.log y) ^ 3 =
      (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 by ring]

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
      ¬ IsA301893 (primorial i) := by
  rcases pC48 with ⟨I₁, _, hcore⟩
  rcases pC33 with ⟨I₂, _, hidx⟩
  refine ⟨1 / 50000, by norm_num, max I₁ I₂, by omega, fun i hi => ?_⟩
  have hi1 : I₁ ≤ i := le_trans (le_max_left _ _) hi
  have hi2 : I₂ ≤ i := le_trans (le_max_right _ _) hi
  set y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
  rcases pC10 i with ⟨hP1, _, hPpf, hPdiv⟩
  have hlogP_pos : 0 < Real.log (primorial i : ℝ) := by
    have h2P : 2 ≤ primorial i := by
      have h0 : 0 ∈ range i := mem_range.mpr (by omega)
      calc 2 ≤ Nat.nth Nat.Prime 0 := (pC0 0).two_le
        _ ≤ primorial i := Finset.single_le_prod' (fun k _ => (pC0 k).one_le) h0
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < primorial i))
  have hcalc := smoothCount_rankin_tilted_chebyshev_and_convexity (firstPrimes i)
    (pC5 (by omega)) (fun p hp => pC3 hp)
  rcases hcalc.2.2.1 (Real.log (primorial i : ℝ)) hlogP_pos with ⟨β, ⟨hβ, hβeq⟩, _⟩
  have z3 := hcalc.1 (primorial i) hP1 β hβ
  rw [← hPpf, ← regularCount_support_recurrence_and_compression.2.1 (primorial i) hP1] at z3
  have z0 : Real.log (regularDivisorRatio (primorial i)) ≤
      β * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) β -
        (i : ℝ) * Real.log 2 := by
    rw [regularDivisorRatio, Real.log_div
      (Nat.cast_pos.mpr (pC12 hP1)).ne'
      (Nat.cast_pos.mpr (pC11 hP1)).ne', hPdiv]
    push_cast
    rw [Real.log_pow]
    have hrl : Real.log (regularCount (primorial i) : ℝ) ≤
        β * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) β := by
      have h' := Real.log_le_log (Nat.cast_pos.mpr (pC12 hP1)) z3
      rw [Real.log_exp] at h'; simpa only [hPpf] using h'
    have hci : ((firstPrimes i).card : ℝ) = (i : ℝ) := by exact_mod_cast pC4 i
    linarith
  rcases hcore i hi1 β hβ hβeq with
    ⟨k, q, hk2, hki, hqp, hpsq, hmsq, hmcard, hP2m, hmP, hgain⟩
  set m := primorial (i - k) * q
  have hm1 : 1 ≤ m := Nat.mul_pos (pC8 (i - k)) hqp.pos
  have hly : 0 < Real.log y := Real.log_pos (by dsimp only [y]; exact_mod_cast (pC0 (i - 1)).one_lt)
  have z5 : 0 < y := Nat.cast_pos.mpr (pC0 (i - 1)).pos
  have h1 : (1 / 50000 : ℝ) * y / (Real.log y) ^ 3 ≤ (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 := by
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hly.le 3)
    linarith
  have h2 : (1 / 50000 : ℝ) * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 ≤
      (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 := by
    have z6 := (hidx i hi2).2.2.2.2.1
    have : (1 / 50000 : ℝ) * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 =
        (12 / 50000 : ℝ) * ((1 / 12 : ℝ) * ((i : ℝ) / (Real.log (i : ℝ)) ^ 2)) := by ring
    rw [this]
    have hm := mul_le_mul_of_nonneg_left z6 (by norm_num : (0 : ℝ) ≤ 12 / 50000)
    have hbd : (12 / 50000 : ℝ) * (y / (Real.log y) ^ 3) ≤
        (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hly.le 3)
      linarith
    exact le_trans hm hbd
  have z1 : ∀ E : ℝ, E ≤ (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 →
      Real.exp E * regularDivisorRatio (primorial i) ≤ regularDivisorRatio m := by
    intro E hE
    rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos E) (pC14 hP1)) (pC14 hm1),
      Real.log_mul (Real.exp_pos E).ne' (pC14 hP1).ne', Real.log_exp]
    linarith
  have z4 := z1 _ h2
  have z2 := z1 _ h1
  refine ⟨⟨k, q, hk2, hki, hqp, hpsq, hmsq, hmcard, hP2m, hmP, z4, z2⟩, ?_⟩
  intro hA
  have hlt := ((regularCount_support_recurrence_and_compression.1 (primorial i)).mp hA).2
    m hm1 hmP
  have z8 : 1 < Real.exp ((1 / 50000 : ℝ) * y / (Real.log y) ^ 3) :=
    Real.one_lt_exp_iff.mpr (div_pos (by linarith) (pow_pos hly 3))
  have z7 := pC14 hP1
  nlinarith

private theorem pC49 {i : ℕ}
    (hlogP_eq : Real.log (primorial i : ℝ) = chebyshevTheta (Nat.nth Nat.Prime (i - 1) : ℝ))
    (hy_big160 : (2 : ℝ) ^ (160 : ℕ) ≤ (Nat.nth Nat.Prime (i - 1) : ℝ))
    (hth_y : (92 / 100 : ℝ) * (Nat.nth Nat.Prime (i - 1) : ℝ) ≤
        chebyshevTheta (Nat.nth Nat.Prime (i - 1) : ℝ) ∧
      chebyshevTheta (Nat.nth Nat.Prime (i - 1) : ℝ) ≤
        (111 / 100 : ℝ) * (Nat.nth Nat.Prime (i - 1) : ℝ))
    {Δ α : ℝ} (hΔ_ub : Δ ≤ (1 / 10) * (Nat.nth Nat.Prime (i - 1) : ℝ))
    (hαpos : 0 < α)
    (hαeq : smoothMean (firstPrimes i) α = Real.log (primorial i : ℝ) - Δ) :
    (Nat.nth Nat.Prime (i - 1) : ℝ) ^ α ≤ 5 / 2 := by
  set y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
  have z5 : (2 : ℝ) ^ (30 : ℕ) ≤ y := le_trans (by norm_num) hy_big160
  have z8 : 0 < y := lt_of_lt_of_le (by norm_num) z5
  have hly : 20 < Real.log y := by
    have hl := Real.log_le_log (by norm_num) z5
    rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.1]
  have z2 : 0 < Real.log y := by linarith
  set T₁ : ℝ := Real.log (primorial i : ℝ) - Δ
  by_contra hgt
  have hgt' : 5 / 2 < y ^ α := not_le.mp hgt
  have hα_lb : Real.log (5 / 2 : ℝ) / Real.log y < α := by
    have := Real.log_lt_log (by norm_num) hgt'
    rw [Real.log_rpow z8] at this
    rwa [div_lt_iff₀ z2]
  set S_lo := (firstPrimes i).filter fun p : ℕ => (p : ℝ) ≤ y / 2
  set S_hi := (firstPrimes i).filter fun p : ℕ => y / 2 < (p : ℝ)
  have z6 : smoothMean (firstPrimes i) α =
      (∑ p ∈ S_lo, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1)) +
      (∑ p ∈ S_hi, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1)) := by
    simpa [smoothMean, S_lo, S_hi, not_le] using
      (Finset.sum_filter_add_sum_filter_not (firstPrimes i) (fun p : ℕ => (p : ℝ) ≤ y / 2)
        (fun p => Real.log (p : ℝ) / ((p : ℝ) ^ α - 1))).symm
  have z3 : ∑ p ∈ S_hi, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤
      (5 / 6 : ℝ) * chebyshevTheta y := by
    have w0 : ∀ p ∈ S_hi, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤
        (5 / 6 : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp1, hpy⟩
      have hpp := pC3 hp1
      have hpα : 11 / 5 ≤ (p : ℝ) ^ α := by
        have h1 : (y / 2) ^ α ≤ (p : ℝ) ^ α := Real.rpow_le_rpow (by linarith) hpy.le hαpos.le
        rw [Real.div_rpow z8.le zero_le_two] at h1
        rcases le_or_gt ((2 : ℝ) ^ α) (25 / 22) with h2α | _
        · have w1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
          have : 11 / 5 ≤ y ^ α / (2 : ℝ) ^ α := by rw [le_div_iff₀ w1]; nlinarith
          linarith
        · have w4 : y ^ (9 / 10 : ℝ) ≤ y / 2 := by
            have h10 : (2 : ℝ) ≤ y ^ (1 / 10 : ℝ) := by
              have h20 : (2 : ℝ) ^ (10 : ℕ) ≤ y := le_trans (by norm_num) z5
              have ht := Real.rpow_le_rpow (by norm_num) h20 (by norm_num : (0 : ℝ) ≤ 1 / 10)
              rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                show (10 : ℕ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at ht
            have hsp : y = y ^ (9 / 10 : ℝ) * y ^ (1 / 10 : ℝ) := by
              rw [← Real.rpow_add z8]; norm_num
            have hm := mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg z8.le (9 / 10 : ℝ))
            linarith
          have hr1 := Real.rpow_le_rpow (Real.rpow_nonneg z8.le _)
            (le_trans w4 hpy.le) hαpos.le
          rw [← Real.rpow_mul z8.le, mul_comm, Real.rpow_mul z8.le] at hr1
          have hr2 : (5 / 2 : ℝ) ^ (9 / 10 : ℝ) ≤ (y ^ α) ^ (9 / 10 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hgt'.le (by norm_num)
          have hr3 : (11 / 5 : ℝ) ≤ (5 / 2 : ℝ) ^ (9 / 10 : ℝ) := by
            have h11 : (11 / 5 : ℝ) ^ (10 : ℕ) ≤ (5 / 2 : ℝ) ^ (9 : ℕ) := by norm_num
            have ht := Real.rpow_le_rpow (by norm_num) h11 (by norm_num : (0 : ℝ) ≤ 1 / 10)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show (10 : ℕ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show (9 : ℕ) * (1 / 10 : ℝ) = 9 / 10 by norm_num] at ht
            exact ht
          linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le)]
    have h1 : ∑ p ∈ S_hi, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤
        (5 / 6 : ℝ) * ∑ p ∈ S_hi, Real.log (p : ℝ) := by
      rw [mul_sum]; exact sum_le_sum w0
    have h2 : ∑ p ∈ S_hi, Real.log (p : ℝ) ≤ chebyshevTheta y := by
      rw [← hlogP_eq, pC7, Nat.cast_prod,
        Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (pC3 hp).ne_zero)]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
        Real.log_nonneg (Nat.one_le_cast.mpr (pC3 hp).one_le)
    linarith
  have z4 : ∑ p ∈ S_lo, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤
      (1 / 20 : ℝ) * y := by
    set S1 := S_lo.filter fun p : ℕ => (p : ℝ) ≤ y ^ (9 / 10 : ℝ)
    set S2 := S_lo.filter fun p : ℕ => y ^ (9 / 10 : ℝ) < (p : ℝ)
    have w6 := (Finset.sum_filter_add_sum_filter_not S_lo
      (fun p : ℕ => (p : ℝ) ≤ y ^ (9 / 10 : ℝ))
      (fun p => Real.log (p : ℝ) / ((p : ℝ) ^ α - 1))).symm
    have h1 : ∑ p ∈ S1, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤ (1 / 40 : ℝ) * y := by
      have ht : ∀ p ∈ S1, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤ 2 * Real.log y := by
        intro p hp
        have hpp := pC3 (mem_filter.mp (mem_filter.mp hp).1).1
        have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
        have w5 : α * Real.log (p : ℝ) ≤ (p : ℝ) ^ α - 1 := by
          rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hpp.pos)]
          have := Real.add_one_le_exp (Real.log (p : ℝ) * α); linarith
        rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos hαpos hlp) w5)]
        have hα2 : (1 / 2 : ℝ) / Real.log y ≤ α := by
          have : (1 / 2 : ℝ) ≤ Real.log (5 / 2 : ℝ) := by
            have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 5 / 2)
            linarith [pC23.1]
          exact le_trans (div_le_div_of_nonneg_right this z2.le) hα_lb.le
        have h1' : (1 / 2 : ℝ) ≤ α * Real.log y := (div_le_iff₀ z2).mp hα2
        have := mul_le_mul_of_nonneg_right w5 (by linarith : 0 ≤ 2 * Real.log y)
        nlinarith
      have hs1 : ∑ p ∈ S1, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤
          (S1.card : ℝ) * (2 * Real.log y) := by
        simpa [sum_const, nsmul_eq_mul] using sum_le_sum ht
      have w3 : S1 ⊆ (range (⌊y ^ (9 / 10 : ℝ)⌋₊ + 1)).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_floor (mem_filter.mp hp).2)),
          pC3 (mem_filter.mp (mem_filter.mp hp).1).1⟩
      have z7 : (S1.card : ℝ) ≤ y ^ (9 / 10 : ℝ) + 1 := by
        have ha : (S1.card : ℝ) ≤
            (((range (⌊y ^ (9 / 10 : ℝ)⌋₊ + 1)).filter Nat.Prime).card : ℝ) :=
          by exact_mod_cast card_le_card w3
        have hb := pC32 (y ^ (9 / 10 : ℝ))
        rw [max_eq_left (Real.rpow_nonneg z8.le _)] at hb
        linarith
      have w7 : (y ^ (9 / 10 : ℝ) + 1) * (2 * Real.log y) ≤ (1 / 40 : ℝ) * y := by
        have hl := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 400)
          (Real.rpow_pos_of_pos z8 (1 / 20 : ℝ)))
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos z8 _).ne',
          Real.log_rpow z8] at hl
        have w8 : -7 < Real.log (1 / 400 : ℝ) := by
          rw [one_div, Real.log_inv, neg_lt_neg_iff]
          have hlt : Real.log (400 : ℝ) < Real.log ((2 : ℝ) ^ (10 : ℕ)) :=
            Real.log_lt_log (by norm_num) (by norm_num)
          rw [Real.log_pow] at hlt; push_cast at hlt
          linarith [pC23.2]
        have w9 : (256 : ℝ) ≤ y ^ (1 / 20 : ℝ) := by
          have ht := Real.rpow_le_rpow (by norm_num) hy_big160 (by norm_num : (0 : ℝ) ≤ 1 / 20)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show (160 : ℕ) * (1 / 20 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast,
            show (2 : ℝ) ^ (8 : ℕ) = 256 by norm_num] at ht
        have z9 : (1 : ℝ) ≤ y ^ (9 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        have hsp : y = y ^ (9 / 10 : ℝ) * (y ^ (1 / 20 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul z8.le, ← Real.rpow_add z8]; norm_num
        have w2 : 256 * y ^ (1 / 20 : ℝ) ≤ (y ^ (1 / 20 : ℝ)) ^ 2 := by
          simpa [sq] using mul_le_mul_of_nonneg_right w9 (Real.rpow_nonneg z8.le _)
        have h1' : 2 * Real.log y ≤ (1 / 80 : ℝ) * (y ^ (1 / 20 : ℝ)) ^ 2 := by linarith
        have hm := mul_le_mul (show y ^ (9 / 10 : ℝ) + 1 ≤ 2 * y ^ (9 / 10 : ℝ) by linarith)
          h1' (by linarith) (by linarith)
        linarith
      have z0 := mul_le_mul_of_nonneg_right z7 (mul_nonneg zero_le_two z2.le)
      linarith
    have hr3 : (11 / 5 : ℝ) ≤ (5 / 2 : ℝ) ^ (9 / 10 : ℝ) := by
      have ht := Real.rpow_le_rpow (by norm_num)
        (show (11 / 5 : ℝ) ^ (10 : ℕ) ≤ (5 / 2 : ℝ) ^ (9 : ℕ) by norm_num)
        (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at ht
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at ht
      norm_num at ht; exact ht
    have h2 : ∑ p ∈ S_lo.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y ^ (9 / 10 : ℝ)),
        Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤ (5 / 6 : ℝ) * ∑ p ∈ S_lo, Real.log (p : ℝ) := by
      rw [mul_sum]
      refine le_trans (sum_le_sum fun p hp => ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
          mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr
            (pC3 (mem_filter.mp hp).1).one_le)))
      rcases mem_filter.mp hp with ⟨hpL, hgt9⟩
      have hpp := pC3 (mem_filter.mp hpL).1
      have hr1 := Real.rpow_le_rpow (Real.rpow_nonneg z8.le _) (not_le.mp hgt9).le hαpos.le
      rw [← Real.rpow_mul z8.le, mul_comm, Real.rpow_mul z8.le] at hr1
      have hr2 := Real.rpow_le_rpow (by norm_num) hgt'.le (by norm_num : (0 : ℝ) ≤ 9 / 10)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le)]
    have z1 : (∑ p ∈ S_lo, Real.log (p : ℝ)) + (∑ p ∈ S_hi, Real.log (p : ℝ)) =
        chebyshevTheta y := by
      rw [← hlogP_eq, pC7, Nat.cast_prod,
        Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (pC3 hp).ne_zero)]
      simpa [S_lo, S_hi, not_le] using Finset.sum_filter_add_sum_filter_not (firstPrimes i)
        (fun p : ℕ => (p : ℝ) ≤ y / 2) (fun p => Real.log (p : ℝ))
    have hhi_bd' : ∑ p ∈ S_hi, Real.log (p : ℝ) / ((p : ℝ) ^ α - 1) ≤
        (5 / 6 : ℝ) * ∑ p ∈ S_hi, Real.log (p : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rcases mem_filter.mp hp with ⟨hp1, hpy⟩
      have hpp := pC3 hp1
      have w4 : y ^ (9 / 10 : ℝ) ≤ y / 2 := by
        have h10 : (2 : ℝ) ≤ y ^ (1 / 10 : ℝ) := by
          have := Real.rpow_le_rpow (by norm_num) z5 (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
          norm_num at this; linarith
        have hsp : y = y ^ (9 / 10 : ℝ) * y ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add z8]; norm_num
        have hm := mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg z8.le (9 / 10 : ℝ))
        linarith
      have hr1 := Real.rpow_le_rpow (Real.rpow_nonneg z8.le _)
        (le_trans w4 hpy.le) hαpos.le
      rw [← Real.rpow_mul z8.le, mul_comm, Real.rpow_mul z8.le] at hr1
      have hr2 := Real.rpow_le_rpow (by norm_num) hgt'.le (by norm_num : (0 : ℝ) ≤ 9 / 10)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le)]
    have _ := z3
    exfalso; linarith [hth_y.1, hth_y.2]
  linarith

private theorem pC50 :
    ∃ I₀ : ℕ, 4 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i →
      let y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
      ∀ β : ℝ, 0 < β → smoothMean (firstPrimes i) β = Real.log (primorial i : ℝ) →
        β * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) β -
            (i : ℝ) * Real.log 2 - 45 * Real.sqrt (y / Real.log y) ≤
          Real.log (regularDivisorRatio (primorial i)) := by
  rcases chebyshev_theta_two_sided_sandwich with ⟨_, _, hlogP, _, _⟩
  rcases pC30 with ⟨X_th, _, hX_th⟩
  rcases primorial_saddle_point_asymptotics with ⟨_, ⟨I_sp, _, hI_sp⟩⟩
  set Y_min : ℝ := max (2 * X_th) ((2 : ℝ) ^ (160 : ℕ))
  refine ⟨max I_sp (⌊Y_min⌋₊ + 6), by omega, fun i hi => ?_⟩
  intro y β hβ hβeq
  have z6 : Y_min ≤ y := by
    have h1 := pC2 (i - 1)
    have h2 : ⌊Y_min⌋₊ + 6 ≤ i := le_trans (le_max_right _ _) hi
    exact le_trans (Nat.lt_floor_add_one Y_min).le (by
      dsimp only [y]; exact_mod_cast (by omega : ⌊Y_min⌋₊ + 1 ≤ Nat.nth Nat.Prime (i - 1)))
  have z7 : 2 * X_th ≤ y := le_trans (le_max_left _ _) z6
  have z0 : (2 : ℝ) ^ (160 : ℕ) ≤ y := le_trans (le_max_right _ _) z6
  have z4 : (2 : ℝ) ^ (30 : ℕ) ≤ y := le_trans (by norm_num) z0
  have w0 : 0 < y := lt_of_lt_of_le (by norm_num) z4
  have hly : 20 < Real.log y := by
    have hl := Real.log_le_log (by norm_num) z4
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith [pC23.1]
  have z5 : 0 < Real.log y := by linarith
  rcases hI_sp i (le_trans (le_max_left _ _) hi) β hβ hβeq with ⟨hyβ_lo, hyβ_hi⟩
  have hyβ_ub : y ^ β ≤ 3 := by
    have : (5 / 2 : ℝ) / Real.log y ≤ 1 := (div_le_one z5).mpr (by linarith)
    linarith
  have z9 := hX_th y (by linarith)
  have z2 := hlogP i (by omega)
  set Δ : ℝ := 20 * Real.sqrt (y * Real.log y)
  have hΔpos : 0 < Δ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos w0 z5))
  have hΔ_ub : Δ ≤ (1 / 10) * y := by
    have hsq : Δ ^ 2 ≤ ((1 / 10) * y) ^ 2 := by
      dsimp [Δ]; rw [mul_pow, Real.sq_sqrt (mul_pos w0 z5).le]
      have hls : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := pC27 (by linarith)
      have h34 : (160000 : ℝ) ≤ y ^ (3 / 4 : ℝ) := by
        have h24 : (2 : ℝ) ^ (24 : ℕ) ≤ y := le_trans (by norm_num) z4
        have h1 := Real.rpow_le_rpow (by norm_num) h24 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (24 : ℕ) * (3 / 4 : ℝ) = (18 : ℕ) by norm_num, Real.rpow_natCast] at h1
        linarith [show (160000 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) by norm_num]
      have hsp : y = y ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add w0]; norm_num
      have hbd : 40000 * Real.log y ≤ y := by
        have hm := mul_le_mul h34 hls z5.le (Real.rpow_nonneg w0.le _)
        linarith
      nlinarith
    exact le_of_sq_le_sq hsq (by linarith)
  set T₁ : ℝ := Real.log (primorial i : ℝ) - Δ
  have hT₁_pos : 0 < T₁ := by linarith [z9.1]
  have hcalc := smoothCount_rankin_tilted_chebyshev_and_convexity (firstPrimes i)
    (pC5 (by omega)) (fun p hp => pC3 hp)
  rcases hcalc.2.2.1 T₁ hT₁_pos with ⟨α, ⟨hαpos, hαeq⟩, _⟩
  have hβ_le_α : β ≤ α := by
    by_contra hgt
    have hlt : α < β := not_le.mp hgt
    have w2 : smoothMean (firstPrimes i) β < smoothMean (firstPrimes i) α := by
      refine sum_lt_sum (fun p hp => ?_) ⟨Nat.nth Nat.Prime 0,
        mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩, ?_⟩
      · have hpp := pC3 hp
        have h1 : (p : ℝ) ^ α < (p : ℝ) ^ β :=
          Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hpp.one_lt) hlt
        exact div_le_div_of_nonneg_left
          (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le))
          (sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hαpos)) (by linarith)
      · have hpp := pC0 0
        have h1 : (Nat.nth Nat.Prime 0 : ℝ) ^ α < (Nat.nth Nat.Prime 0 : ℝ) ^ β :=
          Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hpp.one_lt) hlt
        exact div_lt_div_of_pos_left
          (Real.log_pos (by exact_mod_cast hpp.one_lt))
          (sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hαpos)) (by linarith)
    linarith
  have hyα_ub : y ^ α ≤ 5 / 2 := pC49 z2 z0 z9 hΔ_ub hαpos hαeq
  have hS_le_y : ∀ p ∈ firstPrimes i, (p : ℝ) ≤ y := by
    intro p hp
    rcases mem_image.mp hp with ⟨j, hj, rfl⟩
    dsimp only [y]
    exact_mod_cast pC1.monotone (by have := mem_range.mp hj; omega)
  have hyα_lb : 3 / 2 ≤ y ^ α := by
    have hd0 : 0 ≤ (11 / 10 : ℝ) / Real.log y := div_nonneg (by norm_num) z5.le
    exact le_trans (by linarith) (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ_le_α)
  have hVi_α : smoothVariance (firstPrimes i) α ≤ Δ ^ 2 / 4 := by
    have hv := pC34 (fun p hp => pC3 hp) (by linarith) hS_le_y
      hαpos hyα_lb (by linarith) (by linarith [z9.2])
    have hd : Δ ^ 2 / 4 = 100 * y * Real.log y := by
      dsimp [Δ]; rw [mul_pow, Real.sq_sqrt (mul_pos w0 z5).le]; ring
    linarith
  rcases pC10 i with ⟨hP1, _, hPpf, hPdiv⟩
  have z8 := hcalc.2.1 (primorial i) hP1 α Δ hαpos hΔpos
    (by rw [hαeq]; dsimp [T₁]; linarith) hVi_α
  rw [← hPpf, ← regularCount_support_recurrence_and_compression.2.1 (primorial i) hP1] at z8
  have z3 := Real.log_le_log (mul_pos (by norm_num) (Real.exp_pos _)) z8
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at z3
  simp only [one_div, Real.log_inv] at z3
  have w3 : β * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) β - α * Δ ≤
      α * T₁ + smoothCumulant (firstPrimes i) α := by
    have hge := (hcalc.2.2.2.2 β α hβ hβ_le_α).1
    rw [hβeq] at hge
    have hid : α * T₁ = α * Real.log (primorial i : ℝ) - α * Δ := by dsimp [T₁]; ring
    linarith
  have hα_ub : α ≤ 1 / Real.log y := by
    have := Real.log_le_log (Real.rpow_pos_of_pos w0 α) hyα_ub
    rw [Real.log_rpow w0] at this
    have w1 : Real.log (5 / 2 : ℝ) ≤ 1 := by
      have : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have h1e : (1 : ℝ) + 1 / 8 ≤ Real.exp (1 / 8 : ℝ) := by
          have := Real.add_one_le_exp (1 / 8 : ℝ); linarith
        have h8e := pow_le_pow_left₀ (by norm_num) h1e 8
        rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num] at h8e
        exact le_trans (by norm_num : (5 / 2 : ℝ) ≤ (1 + 1 / 8) ^ (8 : ℕ)) h8e
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    rw [le_div_iff₀ z5]; linarith
  have z1 : Real.log (regularDivisorRatio (primorial i)) =
      Real.log (regularCount (primorial i) : ℝ) - (i : ℝ) * Real.log 2 := by
    rw [regularDivisorRatio, Real.log_div (Nat.cast_pos.mpr (pC12 hP1)).ne'
      (Nat.cast_pos.mpr (pC11 hP1)).ne', hPdiv]
    push_cast; rw [Real.log_pow]
  have hΔ_div : Δ / Real.log y = 20 * Real.sqrt (y / Real.log y) := by
    dsimp [Δ]
    rw [mul_div_assoc, pC41 w0.le z5]
  have h2αΔ : 2 * (α * Δ) + Real.log 2 ≤ 45 * Real.sqrt (y / Real.log y) := by
    have h1 : 2 * (α * Δ) ≤ (2 / Real.log y) * Δ := by
      have := mul_le_mul_of_nonneg_right hα_ub hΔpos.le
      rw [show (2 / Real.log y) * Δ = 2 * (1 / Real.log y * Δ) by ring]; linarith
    have h2 : (2 / Real.log y) * Δ = 40 * Real.sqrt (y / Real.log y) := by
      rw [show (2 / Real.log y) * Δ = 2 * (Δ / Real.log y) by ring, hΔ_div]; ring
    have h3 : (1 : ℝ) ≤ Real.sqrt (y / Real.log y) := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ((one_le_div z5).mpr ?_)
      exact le_trans (Real.log_le_sub_one_of_pos w0) (by linarith)
    linarith [pC23.2]
  have hlog_r' : α * T₁ + smoothCumulant (firstPrimes i) α - α * Δ - Real.log 2 ≤
      Real.log (regularCount (primorial i) : ℝ) := by
    rw [hPpf, hαeq] at z3; linarith
  linarith

private theorem pC51 {i : ℕ} (hi1 : 1 ≤ i) {K : ℝ} (hK : 2 ≤ K)
    (hthK : ∀ x : ℝ, 2 ≤ x → chebyshevTheta x ≤ K * x)
    (hlogP : ∀ j : ℕ, 1 ≤ j →
      Real.log (primorial j : ℝ) = chebyshevTheta (Nat.nth Nat.Prime (j - 1) : ℝ))
    (hy_big : (2 : ℝ) ^ (50 : ℕ) ≤ (Nat.nth Nat.Prime (i - 1) : ℝ)) :
    let y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
    let γ : ℝ := Real.log 2 / Real.log y
    smoothMean (firstPrimes i) γ - Real.log (primorial i : ℝ) ≤
      100 * K * y / Real.log y := by
  intro y γ
  have z6 : 0 < y := lt_of_lt_of_le (by norm_num) hy_big
  have hly : 34 < Real.log y := by
    have hl := Real.log_le_log (by norm_num) hy_big
    rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.1]
  have z1 : 0 < Real.log y := by linarith
  have hγpos : 0 < γ := div_pos (Real.log_pos one_lt_two) z1
  have hyγ : y ^ γ = 2 := by
    rw [Real.rpow_def_of_pos z6]; dsimp only [γ]
    rw [mul_div_cancel₀ _ z1.ne', Real.exp_log zero_lt_two]
  have w0 : (range (⌊y⌋₊ + 1)).filter Nat.Prime = firstPrimes i := by
    rw [Nat.floor_natCast, pC6 hi1]
  have w4 : smoothMean (firstPrimes i) γ - Real.log (primorial i : ℝ) =
      ∑ p ∈ (range (⌊y⌋₊ + 1)).filter Nat.Prime,
        ((2 - (p : ℝ) ^ γ) / ((p : ℝ) ^ γ - 1)) * Real.log (p : ℝ) := by
    rw [hlogP i (by omega), chebyshevTheta, w0, smoothMean, ← sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 : 1 < (p : ℝ) ^ γ := Real.one_lt_rpow (by exact_mod_cast (pC3 hp).one_lt) hγpos
    have h0 : (p : ℝ) ^ γ - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [w4]
  set P := (range (⌊y⌋₊ + 1)).filter Nat.Prime
  set P_lo := P.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt y
  set P_hi := P.filter fun p : ℕ => Real.sqrt y < (p : ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ Real.sqrt y)]
  have hlo : ∑ p ∈ P_lo, ((2 - (p : ℝ) ^ γ) / ((p : ℝ) ^ γ - 1)) * Real.log (p : ℝ) ≤
      20 * K * y / Real.log y := by
    have ht : ∀ p ∈ P_lo,
        ((2 - (p : ℝ) ^ γ) / ((p : ℝ) ^ γ - 1)) * Real.log (p : ℝ) ≤ 4 * Real.log y := by
      intro p hp
      have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
      have z4 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
      have w5 : γ * Real.log (p : ℝ) ≤ (p : ℝ) ^ γ - 1 := by
        rw [Real.rpow_def_of_pos z4]
        have := Real.add_one_le_exp (Real.log (p : ℝ) * γ); linarith
      have z8 : 2 - (p : ℝ) ^ γ ≤ 2 := by linarith [Real.rpow_pos_of_pos z4 γ]
      have h1 : ((2 - (p : ℝ) ^ γ) / ((p : ℝ) ^ γ - 1)) * Real.log (p : ℝ) ≤ 2 / γ := by
        have z2 : 0 < (p : ℝ) ^ γ - 1 := lt_of_lt_of_le (mul_pos hγpos hlp) w5
        rw [div_mul_eq_mul_div, div_le_div_iff₀ z2 hγpos]
        have hm := mul_le_mul_of_nonneg_right z8 (mul_nonneg hlp.le hγpos.le)
        linarith
      have h2 : 2 / γ ≤ 4 * Real.log y := by
        dsimp [γ]; rw [div_div_eq_mul_div, div_le_iff₀ (Real.log_pos one_lt_two)]
        nlinarith [pC23.1, z1]
      linarith
    have hs1 : ∑ p ∈ P_lo, ((2 - (p : ℝ) ^ γ) / ((p : ℝ) ^ γ - 1)) * Real.log (p : ℝ) ≤
        (P_lo.card : ℝ) * (4 * Real.log y) := by
      simpa [sum_const, nsmul_eq_mul] using sum_le_sum ht
    have w3 : P_lo ⊆ (range (⌊Real.sqrt y⌋₊ + 1)).filter Nat.Prime := fun p hp =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (mem_filter.mp hp).2)),
        (mem_filter.mp (mem_filter.mp hp).1).2⟩
    have z3 : (P_lo.card : ℝ) ≤ Real.sqrt y + 1 := by
      have ha : (P_lo.card : ℝ) ≤
          (((range (⌊Real.sqrt y⌋₊ + 1)).filter Nat.Prime).card : ℝ) :=
        by exact_mod_cast card_le_card w3
      have hb := pC32 (Real.sqrt y)
      rw [max_eq_left (Real.sqrt_nonneg y)] at hb; linarith
    rw [le_div_iff₀ z1]
    have hls : (Real.log y) ^ 2 ≤ 16 * y ^ (1 / 4 : ℝ) := by
      have := pC27 (by linarith : (1 : ℝ) ≤ y)
      have h1 := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (Real.rpow_pos_of_pos z6 (1 / 8 : ℝ)))
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos z6 _).ne',
        Real.log_rpow z6, show Real.log (1 / 2 : ℝ) = -Real.log 2 by simp] at h1
      have h2 : Real.log y ≤ 4 * y ^ (1 / 8 : ℝ) := by linarith [pC23.2]
      calc (Real.log y) ^ 2 ≤ (4 * y ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ z1.le h2 2
        _ = 16 * (y ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = 16 * y ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul z6.le]; norm_num
    have h14 : (10 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
      have h16 : (2 : ℝ) ^ (16 : ℕ) ≤ y := le_trans (by norm_num) hy_big
      have ht := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (16 : ℕ) * (1 / 4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at ht
      linarith [show (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num]
    have z9 : (1 : ℝ) ≤ Real.sqrt y := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hsp : Real.sqrt y * (y ^ (1 / 4 : ℝ)) ^ 2 = y := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul z6.le,
        ← Real.rpow_add z6]; norm_num
    have hm := mul_le_mul_of_nonneg_right hs1 z1.le
    have hm2 : (P_lo.card : ℝ) * (4 * Real.log y) * Real.log y ≤
        8 * Real.sqrt y * (16 * y ^ (1 / 4 : ℝ)) := by
      have hc2 : (P_lo.card : ℝ) ≤ 2 * Real.sqrt y := by linarith
      have hrw : (P_lo.card : ℝ) * (4 * Real.log y) * Real.log y =
          (4 * (P_lo.card : ℝ)) * (Real.log y) ^ 2 := by ring
      rw [hrw]
      exact mul_le_mul (by linarith) hls (sq_nonneg _)
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg y))
    have hm3 : 8 * (16 * y ^ (1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) * (y ^ (1 / 4 : ℝ)) ^ 2 := by
      have h28 : (2 : ℝ) ^ (36 : ℕ) ≤ y := le_trans (by norm_num) hy_big
      have ht := Real.rpow_le_rpow (by norm_num) h28 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (36 : ℕ) * (1 / 4 : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast] at ht
      have w1 : (256 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
        le_trans (by norm_num : (256 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ)) ht
      have hm0 := mul_le_mul_of_nonneg_right w1 (Real.rpow_nonneg z6.le (1 / 4 : ℝ))
      rw [← sq] at hm0
      linarith
    have hm4 := mul_le_mul_of_nonneg_left hm3 (Real.sqrt_nonneg y)
    have hr4 : Real.sqrt y * ((1 / 2 : ℝ) * (y ^ (1 / 4 : ℝ)) ^ 2) = (1 / 2 : ℝ) * y := by
      calc Real.sqrt y * ((1 / 2 : ℝ) * (y ^ (1 / 4 : ℝ)) ^ 2)
          = (1 / 2 : ℝ) * (Real.sqrt y * (y ^ (1 / 4 : ℝ)) ^ 2) := by ring
        _ = (1 / 2 : ℝ) * y := by rw [hsp]
    have hr5 : Real.sqrt y * (8 * (16 * y ^ (1 / 4 : ℝ))) =
        8 * Real.sqrt y * (16 * y ^ (1 / 4 : ℝ)) := by ring
    have hk2 : (1 / 2 : ℝ) * y ≤ 20 * K * y := by
      have := mul_le_mul_of_nonneg_right hK z6.le; linarith
    linarith
  have hhi : ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt y),
      ((2 - (p : ℝ) ^ γ) / ((p : ℝ) ^ γ - 1)) * Real.log (p : ℝ) ≤
      80 * K * y / Real.log y := by
    have ht : ∀ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt y),
        ((2 - (p : ℝ) ^ γ) / ((p : ℝ) ^ γ - 1)) * Real.log (p : ℝ) ≤
          5 * γ * (Real.log (y / (p : ℝ)) * Real.log (p : ℝ)) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpP, hgt⟩
      have hpp := (mem_filter.mp hpP).2
      have z4 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hpy : (p : ℝ) ≤ y := le_trans
        (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hpP).1))
        (Nat.floor_le z6.le)
      have hpγ_lb : (7 / 5 : ℝ) ≤ (p : ℝ) ^ γ := by
        have h1 := Real.rpow_le_rpow (Real.sqrt_nonneg y) (not_le.mp hgt).le hγpos.le
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul z6.le, mul_comm, Real.rpow_mul z6.le,
          hyγ, ← Real.sqrt_eq_rpow] at h1
        have h2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have z0 : (p : ℝ) ^ γ = 2 * Real.exp (-γ * Real.log (y / (p : ℝ))) := by
        rw [show -γ * Real.log (y / (p : ℝ)) = Real.log ((p : ℝ) / y) * γ by
          rw [Real.log_div z4.ne' z6.ne', Real.log_div z6.ne' z4.ne']; ring,
          ← Real.rpow_def_of_pos (div_pos z4 z6),
          Real.div_rpow z4.le z6.le, hyγ]
        field_simp
      have z7 : 1 - γ * Real.log (y / (p : ℝ)) ≤ Real.exp (-γ * Real.log (y / (p : ℝ))) :=
        by simpa [neg_mul] using pC24 (γ * Real.log (y / (p : ℝ)))
      have z8 : 2 - (p : ℝ) ^ γ ≤ 2 * γ * Real.log (y / (p : ℝ)) := by linarith
      have z5 : (2 - (p : ℝ) ^ γ) / ((p : ℝ) ^ γ - 1) ≤
          5 * γ * Real.log (y / (p : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ γ * Real.log (y / (p : ℝ)) :=
          mul_nonneg hγpos.le (Real.log_nonneg ((one_le_div z4).mpr hpy))
        have hmp := mul_le_mul_of_nonneg_left
          (show (2 / 5 : ℝ) ≤ (p : ℝ) ^ γ - 1 by linarith) hnn
        linarith
      have := mul_le_mul_of_nonneg_right z5
        (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le))
      linarith
    have hs1 := sum_le_sum ht
    rw [← mul_sum] at hs1
    have w3 : ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt y),
          Real.log (y / (p : ℝ)) * Real.log (p : ℝ) ≤
        ∑ p ∈ P, Real.log (y / (p : ℝ)) * Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ P) fun p hp _ => by
        rcases mem_filter.mp hp with ⟨hr, hpp⟩
        have z4 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
        have hpy : (p : ℝ) ≤ y := le_trans
          (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr)) (Nat.floor_le z6.le)
        exact mul_nonneg (Real.log_nonneg ((one_le_div z4).mpr hpy))
          (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le))
    have hab := pC36 hK hthK (by linarith : (4 : ℝ) ≤ y)
    have hγ1 : γ ≤ 1 / Real.log y := by
      dsimp [γ]; exact div_le_div_of_nonneg_right (by linarith [pC23.2]) z1.le
    have h1 : 5 * γ * (2 * K * y) ≤ 80 * K * y / Real.log y := by
      have hm := mul_le_mul_of_nonneg_right hγ1 (mul_nonneg (by linarith : 0 ≤ 2 * K) z6.le)
      have hr : (1 / Real.log y) * (2 * K * y) = 2 * K * y / Real.log y := by ring
      have w2 : 0 ≤ K * y / Real.log y := div_nonneg (mul_nonneg (by linarith) z6.le)
        z1.le
      have h10 : 5 * ((1 / Real.log y) * (2 * K * y)) = 10 * (K * y / Real.log y) := by ring
      have h80 : 80 * K * y / Real.log y = 80 * (K * y / Real.log y) := by ring
      linarith
    exact le_trans hs1 (le_trans (mul_le_mul_of_nonneg_left (le_trans w3 hab)
      (by linarith)) h1)
  have w6 : 20 * K * y / Real.log y + 80 * K * y / Real.log y = 100 * K * y / Real.log y := by ring
  linarith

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
    {i : ℕ | IsA301893 (primorial i)}.Finite := by
  rcases primorial_ratio_stretched_exponential_deficit with ⟨c₀, hc₀, I₁, hI₁, hdef⟩
  rcases pC50 with ⟨I₂, _, hlow⟩
  rcases pC33 with ⟨I₃, _, hidx⟩
  rcases pC31 with ⟨K, hK, hthK⟩
  rcases primorial_saddle_point_asymptotics with ⟨hsp2, ⟨I₄, _, hsp⟩⟩
  rcases chebyshev_theta_two_sided_sandwich with ⟨_, _, hlogP, _, _⟩
  set C_big : ℝ := max c₀ (500 * K)
  set I₀ : ℕ := max (max (max I₁ I₂) (max I₃ I₄)) (⌊(2 : ℝ) ^ (56 : ℕ)⌋₊ + 6)
  have w9 : ∀ i : ℕ, I₀ ≤ i →
      c₀ * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 ≤
        Real.log (maxRegularDivisorRatio (primorial i - 1) /
          regularDivisorRatio (primorial i)) ∧
      Real.log (maxRegularDivisorRatio (primorial i) /
          regularDivisorRatio (primorial i)) ≤
        C_big * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 := by
    intro i hi
    have hi1 : I₁ ≤ i := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _))) hi
    have hi2 : I₂ ≤ i := le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _))) hi
    have hi3 : I₃ ≤ i := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))) hi
    have hi4 : I₄ ≤ i := le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))) hi
    rcases (hdef i hi1).1 with ⟨k, q, _, _, hqp, _, _, _, _, hmP, hwin, _⟩
    set m := primorial (i - k) * q
    have hm1 : 1 ≤ m := Nat.mul_pos (pC8 (i - k)) hqp.pos
    have q1 : m ≤ primorial i - 1 := by omega
    have hP1 : 1 ≤ primorial i := pC8 i
    have hlb : c₀ * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 ≤
        Real.log (maxRegularDivisorRatio (primorial i - 1) /
          regularDivisorRatio (primorial i)) := by
      have hle : Real.exp (c₀ * (i : ℝ) / (Real.log (i : ℝ)) ^ 2) ≤
          maxRegularDivisorRatio (primorial i - 1) / regularDivisorRatio (primorial i) := by
        rw [le_div_iff₀ (pC14 hP1)]
        exact le_trans hwin (pC16 hm1 q1)
      have v4 := Real.log_le_log (Real.exp_pos _) hle
      rwa [Real.log_exp] at v4
    refine ⟨hlb, ?_⟩
    set y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
    have z2 : (2 : ℝ) ^ (56 : ℕ) ≤ y := by
      have h1 := pC2 (i - 1)
      have h2 : ⌊(2 : ℝ) ^ (56 : ℕ)⌋₊ + 6 ≤ i := le_trans (le_max_right _ _) hi
      exact le_trans (Nat.lt_floor_add_one _).le (by
        dsimp only [y]; exact_mod_cast (by omega :
          ⌊(2 : ℝ) ^ (56 : ℕ)⌋₊ + 1 ≤ Nat.nth Nat.Prime (i - 1)))
    have w1 : (2 : ℝ) ^ (50 : ℕ) ≤ y := le_trans (by norm_num) z2
    have w5 : 0 < y := lt_of_lt_of_le (by norm_num) w1
    have hly : 34 < Real.log y := by
      have hl := Real.log_le_log (by norm_num) w1
      rw [Real.log_pow] at hl; norm_num at hl; linarith [pC23.1]
    have w0 : 0 < Real.log y := by linarith
    set γ : ℝ := Real.log 2 / Real.log y
    have hγpos : 0 < γ := div_pos (Real.log_pos one_lt_two) w0
    have v3 : (range (⌊y⌋₊ + 1)).filter Nat.Prime = firstPrimes i := by
      rw [Nat.floor_natCast, ← pC6 (by omega)]
    have z7 : ∀ n : ℕ, 1 ≤ n → n ≤ primorial i →
        Real.log (regularDivisorRatio n) ≤
          γ * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) γ -
            (i : ℝ) * Real.log 2 := by
      intro n hn1 hnP
      have hr := pC38 (by linarith : (2 : ℝ) ≤ y) hn1
      have z5 : 0 ≤ Real.log ((divisorCount n : ℝ) / (2 : ℝ) ^ n.primeFactors.card) :=
        Real.log_nonneg ((one_le_div (pow_pos zero_lt_two _)).mpr
          (by exact_mod_cast pC20 hn1))
      have w6 : Real.log (n : ℝ) ≤ Real.log (primorial i : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hn1) (by exact_mod_cast hnP)
      have z8 : ∑ p ∈ (range (⌊y⌋₊ + 1)).filter Nat.Prime,
          (-Real.log (1 - (p : ℝ) ^ (-γ)) - Real.log 2) =
          smoothCumulant (firstPrimes i) γ - (i : ℝ) * Real.log 2 := by
        rw [v3, smoothCumulant, sum_sub_distrib, sum_const,
          pC4, nsmul_eq_mul]
        simp
      have v7 : γ * Real.log (n : ℝ) ≤ γ * Real.log (primorial i : ℝ) :=
        mul_le_mul_of_nonneg_left w6 hγpos.le
      linarith
    have z6 : Real.log (maxRegularDivisorRatio (primorial i)) ≤
        γ * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) γ -
          (i : ℝ) * Real.log 2 := by
      have h1 : maxRegularDivisorRatio (primorial i) ≤
          Real.exp (γ * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) γ -
            (i : ℝ) * Real.log 2) :=
        pC17 hP1 fun n hn1 hnP =>
          (Real.log_le_iff_le_exp (pC14 hn1)).mp (z7 n hn1 hnP)
      exact (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (pC18 hP1))).mpr h1
    have hcalc := smoothCount_rankin_tilted_chebyshev_and_convexity (firstPrimes i)
      (pC5 (by omega)) (fun p hp => pC3 hp)
    have hlogP_pos : 0 < Real.log (primorial i : ℝ) := by
      rw [hlogP i (by omega)]
      refine sum_pos (fun p hp => Real.log_pos (by
        exact_mod_cast (mem_filter.mp hp).2.one_lt)) ?_
      rw [v3]; exact pC5 (by omega)
    rcases hcalc.2.2.1 (Real.log (primorial i : ℝ)) hlogP_pos with ⟨β, ⟨hβ, hβeq⟩, _⟩
    have z3 := hlow i hi2 β hβ hβeq
    have hyγ : y ^ γ = 2 := by
      rw [Real.rpow_def_of_pos w5, mul_div_cancel₀ _ w0.ne', Real.exp_log zero_lt_two]
    have hyβ_gt2 : 2 < y ^ β := hsp2 i (by omega) β hβ hβeq
    have hγ_le_β : γ ≤ β := by
      by_contra hgt
      have : y ^ β < y ^ γ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (not_le.mp hgt)
      linarith
    have hyβ_ub : y ^ β ≤ 2 + (5 / 2 : ℝ) / Real.log y := (hsp i hi4 β hβ hβeq).2
    have hβ_sub_γ : β - γ ≤ (5 / 4 : ℝ) / (Real.log y) ^ 2 := by
      have h1 : (β - γ) * Real.log y = Real.log (y ^ β / 2) := by
        have hγy : γ * Real.log y = Real.log 2 := div_mul_cancel₀ _ w0.ne'
        rw [Real.log_div (Real.rpow_pos_of_pos w5 β).ne' two_ne_zero,
          Real.log_rpow w5, ← hγy]
        ring
      have h2 : Real.log (y ^ β / 2) ≤ (5 / 4 : ℝ) / Real.log y := by
        have := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos w5 β) zero_lt_two)
        have h3 : y ^ β / 2 - 1 ≤ (5 / 4 : ℝ) / Real.log y := by
          have : (2 + (5 / 2 : ℝ) / Real.log y) / 2 - 1 = (5 / 4 : ℝ) / Real.log y := by ring
          linarith
        linarith
      rw [le_div_iff₀ (sq_pos_of_pos w0), sq, ← mul_assoc, h1]
      exact (le_div_iff₀ w0).mp h2
    have z0 : smoothCumulant (firstPrimes i) γ - smoothCumulant (firstPrimes i) β ≤
        (β - γ) * smoothMean (firstPrimes i) γ := by
      unfold smoothCumulant smoothMean
      rw [mul_sum, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← sum_sub_distrib]
      refine sum_le_sum fun p hp => ?_
      have hpp := pC3 hp
      have v0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have h1γ : (p : ℝ) ^ (-γ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
      have h1β : (p : ℝ) ^ (-β) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
      have hrw : Real.log (1 - (p : ℝ) ^ (-β)) - Real.log (1 - (p : ℝ) ^ (-γ)) =
          Real.log ((1 - (p : ℝ) ^ (-β)) / (1 - (p : ℝ) ^ (-γ))) :=
        (Real.log_div (by linarith) (by linarith)).symm
      rw [hrw]
      have hl := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr h1β) (sub_pos.mpr h1γ))
      have v6 : (1 - (p : ℝ) ^ (-β)) / (1 - (p : ℝ) ^ (-γ)) - 1 =
          (p : ℝ) ^ (-γ) * (1 - (p : ℝ) ^ (-(β - γ))) / (1 - (p : ℝ) ^ (-γ)) := by
        have hpβeq : (p : ℝ) ^ (-β) = (p : ℝ) ^ (-γ) * (p : ℝ) ^ (-(β - γ)) := by
          rw [← Real.rpow_add v0]; congr 1; ring
        have h1γ0 : 1 - (p : ℝ) ^ (-γ) ≠ 0 := (sub_pos.mpr h1γ).ne'
        rw [div_sub_one h1γ0, hpβeq]; congr 1; ring
      have v2 : 1 - (p : ℝ) ^ (-(β - γ)) ≤ (β - γ) * Real.log (p : ℝ) := by
        rw [Real.rpow_def_of_pos v0]
        have := pC24 ((β - γ) * Real.log (p : ℝ))
        have hr : Real.log (p : ℝ) * -(β - γ) = -((β - γ) * Real.log (p : ℝ)) := by ring
        rw [hr]; linarith
      have v8 : (p : ℝ) ^ (-γ) / (1 - (p : ℝ) ^ (-γ)) = 1 / ((p : ℝ) ^ γ - 1) := by
        rw [Real.rpow_neg v0.le]
        have hpγ0 : (p : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos v0 γ).ne'
        field_simp
      have hbd : (p : ℝ) ^ (-γ) * (1 - (p : ℝ) ^ (-(β - γ))) / (1 - (p : ℝ) ^ (-γ)) ≤
          (β - γ) * (Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1)) := by
        calc (p : ℝ) ^ (-γ) * (1 - (p : ℝ) ^ (-(β - γ))) / (1 - (p : ℝ) ^ (-γ))
            = ((p : ℝ) ^ (-γ) / (1 - (p : ℝ) ^ (-γ))) * (1 - (p : ℝ) ^ (-(β - γ))) := by ring
          _ = (1 / ((p : ℝ) ^ γ - 1)) * (1 - (p : ℝ) ^ (-(β - γ))) := by rw [v8]
          _ ≤ (1 / ((p : ℝ) ^ γ - 1)) * ((β - γ) * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left v2 (one_div_nonneg.mpr (sub_nonneg.mpr
                (Real.one_le_rpow (by exact_mod_cast hpp.one_le) hγpos.le)))
          _ = (β - γ) * (Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1)) := by ring
      linarith
    have hMγ_diff : smoothMean (firstPrimes i) γ - Real.log (primorial i : ℝ) ≤
        100 * K * y / Real.log y :=
      pC51 (by omega) hK hthK hlogP w1
    have w2 : (γ * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) γ) -
        (β * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) β) ≤
        125 * K * y / (Real.log y) ^ 3 := by
      have h1 : (γ * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) γ) -
          (β * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) β) ≤
          (β - γ) * (smoothMean (firstPrimes i) γ - Real.log (primorial i : ℝ)) := by linarith
      have h2 := mul_le_mul hβ_sub_γ hMγ_diff
        (by
          by_cases heq : γ = β
          · have : smoothMean (firstPrimes i) γ = Real.log (primorial i : ℝ) := by rw [heq, hβeq]
            linarith
          · have hlt : γ < β := lt_of_le_of_ne hγ_le_β heq
            rw [← hβeq]
            refine sub_nonneg.mpr (sum_le_sum fun p hp => ?_)
            have hpp := pC3 hp
            exact div_le_div_of_nonneg_left
              (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le))
              (sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hγpos))
              (by
                have hr := Real.rpow_lt_rpow_of_exponent_lt
                  (by exact_mod_cast hpp.one_lt : (1 : ℝ) < p) hlt
                linarith))
        (div_nonneg (by norm_num) (sq_nonneg _))
      have heq : ((5 / 4 : ℝ) / (Real.log y) ^ 2) * (100 * K * y / Real.log y) =
          125 * K * y / (Real.log y) ^ 3 := by field_simp; ring
      rw [heq] at h2
      exact le_trans h1 h2
    have z1 : 45 * Real.sqrt (y / Real.log y) ≤ 125 * K * y / (Real.log y) ^ 3 := by
      have h1 : 45 * Real.sqrt (y / Real.log y) ≤ 250 * y / (Real.log y) ^ 3 := by
        rw [le_div_iff₀ (pow_pos w0 3)]
        have hsq : (45 * Real.sqrt (y / Real.log y) * (Real.log y) ^ 3) ^ 2 ≤ (250 * y) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg w5.le w0.le)]
          have hr : 45 ^ 2 * (y / Real.log y) * ((Real.log y) ^ 3) ^ 2 =
              2025 * y * (Real.log y) ^ 5 := by field_simp; ring
          rw [hr]
          have h10 : Real.log y ≤ y ^ (1 / 8 : ℝ) := by
            have hl := Real.log_le_sub_one_of_pos
              (mul_pos (by norm_num : (0 : ℝ) < 1 / 10) (Real.rpow_pos_of_pos w5 (1 / 8 : ℝ)))
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos w5 _).ne',
              Real.log_rpow w5] at hl
            have q3 : -3 < Real.log (1 / 10 : ℝ) := by
              rw [one_div, Real.log_inv, neg_lt_neg_iff]
              have h4 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (3 / 10 : ℝ)) 10
              rw [← Real.exp_nat_mul] at h4; norm_num at h4
              exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
            have h80 : (80 : ℝ) ≤ y ^ (1 / 8 : ℝ) := by
              have ha := Real.rpow_le_rpow (by norm_num) z2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                show (56 : ℕ) * (1 / 8 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast] at ha
              linarith [show (80 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) by norm_num]
            linarith
          have hl5 : (Real.log y) ^ 5 ≤ y ^ (5 / 8 : ℝ) := by
            calc (Real.log y) ^ 5 ≤ (y ^ (1 / 8 : ℝ)) ^ 5 := pow_le_pow_left₀ w0.le h10 5
              _ = y ^ (5 / 8 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul w5.le]; norm_num
          have h38 : (1 : ℝ) ≤ y ^ (3 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          have hsp : y = y ^ (3 / 8 : ℝ) * y ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add w5]; norm_num
          have hbd : (Real.log y) ^ 5 ≤ y := by
            have hm := mul_le_mul_of_nonneg_right h38 (Real.rpow_nonneg w5.le (5 / 8 : ℝ))
            linarith
          have hm2 := mul_le_mul_of_nonneg_left hbd (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2025)
            w5.le)
          have hr1 : 2025 * y * y = 2025 * y ^ 2 := by ring
          have hr2 : 250 ^ 2 * y ^ 2 = (62500 : ℝ) * y ^ 2 := by norm_num
          have v9 : 0 ≤ y ^ 2 := sq_nonneg y
          linarith
        exact le_of_sq_le_sq hsq (by linarith)
      have h2 : 250 * y / (Real.log y) ^ 3 ≤ 125 * K * y / (Real.log y) ^ 3 := by
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg w0.le 3)
        nlinarith
      exact le_trans h1 h2
    have v5 : Real.log (maxRegularDivisorRatio (primorial i) /
        regularDivisorRatio (primorial i)) ≤ 250 * K * (y / (Real.log y) ^ 3) := by
      rw [Real.log_div (lt_of_lt_of_le zero_lt_one (pC18 hP1)).ne'
        (pC14 hP1).ne']
      have hr1 : 125 * K * y / (Real.log y) ^ 3 + 125 * K * y / (Real.log y) ^ 3 =
          250 * K * (y / (Real.log y) ^ 3) := by ring
      linarith
    have q2 := (hidx i hi3).2.2.2.2.2
    have q4 : 250 * K * (y / (Real.log y) ^ 3) ≤
        (500 * K) * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left q2 (by linarith : 0 ≤ 500 * K)
      linarith [show (500 * K) * ((1 / 2 : ℝ) * (y / (Real.log y) ^ 3)) =
        250 * K * (y / (Real.log y) ^ 3) by ring,
        show (500 * K) * ((i : ℝ) / (Real.log (i : ℝ)) ^ 2) =
        (500 * K) * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 by ring]
    have v1 : (500 * K) * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 ≤
        C_big * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg i)
    exact le_trans v5 (le_trans q4 v1)
  refine ⟨⟨c₀, C_big, hc₀, le_max_left _ _, I₀, by omega, w9⟩, ?_, ?_⟩
  · rw [Filter.tendsto_atTop]
    intro B
    set N : ℕ := max I₀ (max 16 (Nat.ceil (max 1 ((Real.log (max B 1) + 1) * 16 / c₀)) ^ 2))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun i hi => ?_⟩
    have hi0 : I₀ ≤ i := le_trans (le_max_left _ _) hi
    have q0 : 16 ≤ i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi
    have hlb := (w9 i hi0).1
    have w8 : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hls : (Real.log (i : ℝ)) ^ 2 ≤ 16 * Real.sqrt (i : ℝ) :=
      pC28 (by exact_mod_cast (by omega : 1 ≤ i))
    have w4 : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < i))
    have w7 : c₀ * Real.sqrt (i : ℝ) / 16 ≤ c₀ * (i : ℝ) / (Real.log (i : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos w4)]
      have hsq : Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ) = (i : ℝ) := Real.mul_self_sqrt w8.le
      have hm := mul_le_mul_of_nonneg_left hls (mul_nonneg hc₀.le (Real.sqrt_nonneg (i : ℝ)))
      nlinarith
    have w3 : (Real.log (max B 1) + 1) * 16 / c₀ ≤ Real.sqrt (i : ℝ) := by
      set M := Nat.ceil (max 1 ((Real.log (max B 1) + 1) * 16 / c₀))
      have hM : M ^ 2 ≤ i := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi
      have h1 : (M : ℝ) ≤ Real.sqrt (i : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg M)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hM)
      exact le_trans (le_trans (le_max_right _ _) (Nat.le_ceil _)) h1
    have z9 : Real.log (max B 1) ≤ c₀ * Real.sqrt (i : ℝ) / 16 := by
      have := (div_le_iff₀ hc₀).mp (le_trans (le_refl _) w3)
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have hP1 : 1 ≤ primorial i := pC8 i
    have hP1' : 1 ≤ primorial i - 1 := by
      have : 2 ≤ primorial i :=
        le_trans (pC0 0).two_le
          (Finset.single_le_prod' (fun k _ => (pC0 k).one_le)
            (mem_range.mpr (by omega)))
      omega
    have z4 : 0 < maxRegularDivisorRatio (primorial i - 1) /
        regularDivisorRatio (primorial i) :=
      div_pos (lt_of_lt_of_le zero_lt_one (pC18 hP1')) (pC14 hP1)
    have v2 := (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
      z4).mp (le_trans z9 (le_trans w7 hlb))
    exact le_trans (le_max_left B 1) v2
  · refine (Set.finite_lt_nat I₁).subset fun i hi => ?_
    by_contra hge
    exact (hdef i (not_lt.mp hge)).2 hi

private theorem pC52 : Real.exp 1 < 276 / 100 := by
  have ha : (8815 / 10000 : ℝ) ≤ (1 - (1 / 64 : ℝ)) ^ (8 : ℕ) := by norm_num
  have hb : (1 - (1 / 64 : ℝ)) ^ (8 : ℕ) ≤ Real.exp (-1 / 8 : ℝ) := by
    have h1e : (1 : ℝ) - 1 / 64 ≤ Real.exp (-1 / 64 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 64 : ℝ); linarith
    have ht := pow_le_pow_left₀ (by norm_num) h1e 8
    rwa [← Real.exp_nat_mul, show (8 : ℕ) * (-1 / 64 : ℝ) = -1 / 8 by norm_num] at ht
  have hc : (8815 / 10000 : ℝ) ^ (8 : ℕ) ≤ (Real.exp (-1 / 8 : ℝ)) ^ (8 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (le_trans ha hb) 8
  rw [← Real.exp_nat_mul, show (8 : ℕ) * (-1 / 8 : ℝ) = -1 by norm_num] at hc
  have hd : (100 / 276 : ℝ) < (8815 / 10000 : ℝ) ^ (8 : ℕ) := by norm_num
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

private theorem pC53 {X : ℕ} (hX : 16 ≤ X) : 0 < Real.log (Real.log (X : ℝ)) := by
  have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
    have hc : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith [show ((2 : ℝ) ^ (4 : ℕ)) = 16 by norm_num]
  have hl : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) h16
  rw [Real.log_pow] at hl
  push_cast at hl
  have hgt : Real.exp 1 < Real.log (X : ℝ) := lt_of_lt_of_le pC52 (by linarith [pC23.1])
  exact Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hgt)

private theorem pC54 :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ I₀ : ℕ, 3 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i →
      let y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
      |Real.log (regularDivisorRatio (primorial i)) /
          (Real.log (primorial i : ℝ) / Real.log y) - Real.log 2| ≤
        C₁ / Real.log y := by
  rcases chebyshev_theta_two_sided_sandwich with ⟨_, _, hlogP, _, _⟩
  rcases pC30 with ⟨X_th, _, hX_th⟩
  rcases pC31 with ⟨K, hK, hthK⟩
  rcases pC33 with ⟨I_idx, _, hidx⟩
  rcases pC50 with ⟨I_low, _, hlow⟩
  rcases primorial_saddle_point_asymptotics with ⟨hsp2, ⟨I_sp, _, hsp⟩⟩
  set Y_min : ℝ := max X_th ((2 : ℝ) ^ (50 : ℕ))
  set I₀ : ℕ := max (max I_idx I_low) (max I_sp (⌊Y_min⌋₊ + 6))
  refine ⟨128 * K + 1500, by linarith, I₀, by omega, fun i hi => ?_⟩
  intro y
  have z3 : I_idx ≤ i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi
  have z6 : I_low ≤ i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
  have w1 : I_sp ≤ i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi
  have z7 : Y_min ≤ y := by
    have h1 := pC2 (i - 1)
    have h2 : ⌊Y_min⌋₊ + 6 ≤ i := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi
    exact le_trans (Nat.lt_floor_add_one Y_min).le
      (by dsimp only [y]; exact_mod_cast (by omega : ⌊Y_min⌋₊ + 1 ≤ Nat.nth Nat.Prime (i - 1)))
  have w0 : X_th ≤ y := le_trans (le_max_left _ _) z7
  have z5 : (2 : ℝ) ^ (50 : ℕ) ≤ y := le_trans (le_max_right _ _) z7
  have z8 : 0 < y := lt_of_lt_of_le (by norm_num) z5
  have hly : 34 < Real.log y := by
    have hl := Real.log_le_log (by norm_num) z5
    rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.1]
  have z4 : 0 < Real.log y := by linarith
  have z1 : (1 / 2 : ℝ) * y ≤ Real.log (primorial i : ℝ) := by
    rw [hlogP i (by omega)]; linarith [(hX_th y w0).1]
  have hlogP_pos : 0 < Real.log (primorial i : ℝ) := by linarith
  have w4 : 0 < Real.log (primorial i : ℝ) / Real.log y := div_pos hlogP_pos z4
  rcases pC10 i with ⟨hP1, _, hPpf, hPdiv⟩
  have hub : Real.log (regularDivisorRatio (primorial i)) /
      (Real.log (primorial i : ℝ) / Real.log y) - Real.log 2 ≤
      (128 * K + 1500) / Real.log y := by
    have hr := pC38 (by linarith : (2 : ℝ) ≤ y) hP1
    have hdv : Real.log ((divisorCount (primorial i) : ℝ) /
        (2 : ℝ) ^ (primorial i).primeFactors.card) = 0 := by
      rw [hPdiv, hPpf, pC4]; push_cast
      rw [div_self (pow_ne_zero i two_ne_zero), Real.log_one]
    have hex := pC37 hK hthK (by linarith : (100 : ℝ) ≤ y)
    have h1 : Real.log (regularDivisorRatio (primorial i)) ≤
        (Real.log 2 / Real.log y) * Real.log (primorial i : ℝ) +
          64 * K * y / (Real.log y) ^ 2 := by linarith
    have h2 : 64 * K * y ≤ (128 * K + 1500) * Real.log (primorial i : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left z1 (by linarith : 0 ≤ 128 * K)
      linarith
    rw [sub_le_iff_le_add, div_le_iff₀ w4]
    have hrw : ((128 * K + 1500) / Real.log y + Real.log 2) *
        (Real.log (primorial i : ℝ) / Real.log y) =
        (Real.log 2 / Real.log y) * Real.log (primorial i : ℝ) +
          ((128 * K + 1500) * Real.log (primorial i : ℝ)) / (Real.log y) ^ 2 := by
      field_simp; ring
    rw [hrw]
    have h3 : 64 * K * y / (Real.log y) ^ 2 ≤
        ((128 * K + 1500) * Real.log (primorial i : ℝ)) / (Real.log y) ^ 2 :=
      div_le_div_of_nonneg_right h2 (sq_nonneg _)
    linarith
  have hlb : -((128 * K + 1500) / Real.log y) ≤
      Real.log (regularDivisorRatio (primorial i)) /
        (Real.log (primorial i : ℝ) / Real.log y) - Real.log 2 := by
    have hcalc := smoothCount_rankin_tilted_chebyshev_and_convexity (firstPrimes i)
      (pC5 (by omega)) (fun p hp => pC3 hp)
    rcases hcalc.2.2.1 (Real.log (primorial i : ℝ)) hlogP_pos with ⟨β, ⟨hβ, hβeq⟩, _⟩
    have hrl := hlow i z6 β hβ hβeq
    have hyβ2 : 2 < y ^ β := hsp2 i (by omega) β hβ hβeq
    have hyβ_ub : y ^ β ≤ 2 + (5 / 2 : ℝ) / Real.log y := (hsp i w1 β hβ hβeq).2
    have hβ_ge : Real.log 2 / Real.log y ≤ β := by
      rw [div_le_iff₀ z4]
      have hl := Real.log_le_log zero_lt_two hyβ2.le
      rwa [Real.log_rpow z8] at hl
    have z2 : -(4 : ℝ) * y / (Real.log y) ^ 2 ≤
        smoothCumulant (firstPrimes i) β - (i : ℝ) * Real.log 2 := by
      have hrw : smoothCumulant (firstPrimes i) β - (i : ℝ) * Real.log 2 =
          ∑ p ∈ firstPrimes i, (-Real.log (1 - (p : ℝ) ^ (-β)) - Real.log 2) := by
        rw [smoothCumulant, ← Finset.sum_neg_distrib, sum_sub_distrib, sum_const,
          pC4, nsmul_eq_mul]
      rw [hrw]
      have w2 : ∀ p ∈ firstPrimes i,
          -((5 / 4 : ℝ) / Real.log y) ≤ -Real.log (1 - (p : ℝ) ^ (-β)) - Real.log 2 := by
        intro p hp
        have hpp := pC3 hp
        have w7 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
        have hpy : (p : ℝ) ≤ y := by
          rcases mem_image.mp hp with ⟨j, hj, rfl⟩
          dsimp only [y]
          exact_mod_cast pC1.monotone (by have := mem_range.mp hj; omega)
        have hpβ_gt : 1 < (p : ℝ) ^ β := Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hβ
        have hpβ_le : (p : ℝ) ^ β ≤ 2 + (5 / 2 : ℝ) / Real.log y :=
          le_trans (Real.rpow_le_rpow w7.le hpy hβ.le) hyβ_ub
        have h1m : 1 - (p : ℝ) ^ (-β) = ((p : ℝ) ^ β - 1) / (p : ℝ) ^ β := by
          rw [Real.rpow_neg w7.le, inv_eq_one_div, one_sub_div (by linarith)]
        have w6 : 0 < 1 - (p : ℝ) ^ (-β) := by rw [h1m]; exact div_pos (by linarith) (by linarith)
        have w5 : 2 * (1 - (p : ℝ) ^ (-β)) ≤ 1 + (5 / 4 : ℝ) / Real.log y := by
          rw [h1m, mul_div_assoc', div_le_iff₀ (by linarith)]
          have h1 : (p : ℝ) ^ β - 2 ≤ (5 / 2 : ℝ) / Real.log y := by linarith
          have h2 : 0 ≤ ((5 / 4 : ℝ) / Real.log y) * (p : ℝ) ^ β :=
            mul_nonneg (div_nonneg (by norm_num) z4.le) (by linarith)
          have h3 : (2 : ℝ) * ((5 / 4 : ℝ) / Real.log y) = (5 / 2 : ℝ) / Real.log y := by ring
          have h4 := mul_le_mul_of_nonneg_left (show (0 : ℝ) ≤ (p : ℝ) ^ β by linarith)
            (div_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) z4.le)
          rcases le_or_gt ((p : ℝ) ^ β) 2 with hle2 | hgt2
          · linarith
          · have h5 := mul_le_mul_of_nonneg_left hgt2.le
              (div_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) z4.le)
            linarith
        have v0 : Real.log (2 * (1 - (p : ℝ) ^ (-β))) ≤ (5 / 4 : ℝ) / Real.log y :=
          le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
        rw [Real.log_mul two_ne_zero w6.ne'] at v0
        linarith
      have v2 : (i : ℝ) * (-((5 / 4 : ℝ) / Real.log y)) ≤
          ∑ p ∈ firstPrimes i, (-Real.log (1 - (p : ℝ) ^ (-β)) - Real.log 2) := by
        simpa [sum_const, nsmul_eq_mul, pC4] using sum_le_sum w2
      have w3 : (i : ℝ) ≤ 3 * y / Real.log y := (hidx i z3).2.1
      have hm : (i : ℝ) * ((5 / 4 : ℝ) / Real.log y) ≤ 4 * y / (Real.log y) ^ 2 := by
        calc (i : ℝ) * ((5 / 4 : ℝ) / Real.log y)
            ≤ (3 * y / Real.log y) * ((5 / 4 : ℝ) / Real.log y) :=
              mul_le_mul_of_nonneg_right w3 (div_nonneg (by norm_num) z4.le)
          _ = (15 / 4 : ℝ) * (y / (Real.log y) ^ 2) := by ring
          _ ≤ 4 * y / (Real.log y) ^ 2 := by
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have w9 : (i : ℝ) * (-((5 / 4 : ℝ) / Real.log y)) =
          -((i : ℝ) * ((5 / 4 : ℝ) / Real.log y)) := by ring
      have z9 : -(4 : ℝ) * y / (Real.log y) ^ 2 = -(4 * y / (Real.log y) ^ 2) := by ring
      linarith
    have z0 : 45 * Real.sqrt (y / Real.log y) ≤ 720 * y / (Real.log y) ^ 2 := by
      have hls : (Real.log y) ^ 2 ≤ 16 * Real.sqrt y := pC28 (by linarith)
      have h1 : 45 * Real.sqrt (y / Real.log y) ≤ 45 * Real.sqrt y := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
        exact div_le_self z8.le (by linarith)
      rw [le_div_iff₀ (sq_pos_of_pos z4)]
      have h2 := mul_le_mul_of_nonneg_left hls (mul_nonneg (by norm_num : (0 : ℝ) ≤ 45)
        (Real.sqrt_nonneg y))
      have h3 : 45 * Real.sqrt y * (16 * Real.sqrt y) = 720 * y := by
        calc 45 * Real.sqrt y * (16 * Real.sqrt y)
            = 720 * (Real.sqrt y * Real.sqrt y) := by ring
          _ = 720 * y := by rw [Real.mul_self_sqrt z8.le]
      have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log y))
      linarith
    have v1 : (Real.log 2 / Real.log y) * Real.log (primorial i : ℝ) -
        724 * y / (Real.log y) ^ 2 ≤ Real.log (regularDivisorRatio (primorial i)) := by
      have hm := mul_le_mul_of_nonneg_right hβ_ge hlogP_pos.le
      have v3 : -(4 : ℝ) * y / (Real.log y) ^ 2 - 720 * y / (Real.log y) ^ 2 =
          -(724 * y / (Real.log y) ^ 2) := by ring
      linarith
    have h6 : 724 * y ≤ (128 * K + 1500) * Real.log (primorial i : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left z1 (by norm_num : (0 : ℝ) ≤ 1500)
      have w8 : 0 ≤ 128 * K * Real.log (primorial i : ℝ) := mul_nonneg (by linarith) hlogP_pos.le
      have hr : (128 * K + 1500) * Real.log (primorial i : ℝ) =
          128 * K * Real.log (primorial i : ℝ) + 1500 * Real.log (primorial i : ℝ) := by ring
      linarith
    have h7 : 724 * y / (Real.log y) ^ 2 ≤
        ((128 * K + 1500) * Real.log (primorial i : ℝ)) / (Real.log y) ^ 2 :=
      div_le_div_of_nonneg_right h6 (sq_nonneg _)
    rw [le_sub_iff_add_le, le_div_iff₀ w4]
    have hrw : (-((128 * K + 1500) / Real.log y) + Real.log 2) *
        (Real.log (primorial i : ℝ) / Real.log y) =
        (Real.log 2 / Real.log y) * Real.log (primorial i : ℝ) -
          ((128 * K + 1500) * Real.log (primorial i : ℝ)) / (Real.log y) ^ 2 := by
      field_simp; ring
    rw [hrw]
    linarith
  exact abs_le.mpr ⟨hlb, hub⟩

private theorem pC55 {i : ℕ} (hi : 1 ≤ i) :
    Nat.nth Nat.Prime i ≤ 2 * Nat.nth Nat.Prime (i - 1) := by
  rcases Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime (i - 1))
    (pC0 (i - 1)).ne_zero with ⟨q, hqp, hgt, hle2⟩
  have z0 : i ≤ Nat.count Nat.Prime q := by
    have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime (i - 1)) = i - 1 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (i - 1)
    have hle' : Nat.count Nat.Prime (Nat.nth Nat.Prime (i - 1) + 1) ≤ Nat.count Nat.Prime q :=
      Nat.count_monotone Nat.Prime (by omega)
    rw [Nat.count_succ, if_pos (pC0 (i - 1)), hc] at hle'
    omega
  exact le_trans (by simpa only [Nat.nth_count hqp] using pC1.monotone z0) hle2

private theorem pC56 {L y C₁ : ℝ} (hL_big : (2 : ℝ) ^ (50 : ℕ) ≤ L)
    (hC₁ : 0 < C₁) (hly_ub : Real.log y ≤ Real.log L + Real.log 2)
    (hly_lb : (1 / 2 : ℝ) * Real.log L ≤ Real.log y)
    {logP : ℝ} (hlogP_ge : L - 2 * Real.log L ≤ logP) (hlogP_le : logP ≤ L) :
    Real.log 2 * (L / Real.log L) - (4 + 4 * C₁) * L / (Real.log L) ^ 2 ≤
      (Real.log 2 - C₁ / Real.log y) * (logP / Real.log y) := by
  have z3 : 0 < L := lt_of_lt_of_le (by norm_num) hL_big
  have hlL : 34 < Real.log L := by
    have hl := Real.log_le_log (by norm_num) hL_big
    rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.1]
  have z1 : 0 < Real.log L := by linarith
  have z2 : 0 < Real.log y := by linarith
  have ha : L / Real.log L - L / (Real.log L) ^ 2 ≤ L / (Real.log L + Real.log 2) := by
    have hd : L / Real.log L - L / (Real.log L) ^ 2 =
        L * (Real.log L - 1) / (Real.log L) ^ 2 := by field_simp
    rw [hd, div_le_div_iff₀ (sq_pos_of_pos z1) (by linarith [pC23.1])]
    have h1' : (Real.log L - 1) * (Real.log L + Real.log 2) ≤ (Real.log L) ^ 2 := by
      nlinarith [pC23.2]
    linarith [mul_le_mul_of_nonneg_left h1' z3.le]
  have hc : (4 : ℝ) ≤ 2 * L / (Real.log L) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos z1)]
    have hs := pC28 (by linarith : (1 : ℝ) ≤ L)
    have h32 : (32 : ℝ) ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) z3.le).mpr
      (by linarith [show (32 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (50 : ℕ) by norm_num])
    have hm := mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg L)
    rw [Real.mul_self_sqrt z3.le] at hm; linarith
  have z0 : 0 < logP := by
    have := (le_div_iff₀ (sq_pos_of_pos z1)).mp hc
    nlinarith
  have hb : L / (Real.log L + Real.log 2) - 4 ≤ logP / Real.log y := by
    have h1' := div_le_div_of_nonneg_right hlogP_ge z2.le
    have h2' : 2 * Real.log L / Real.log y ≤ 4 := (div_le_iff₀ z2).mpr (by linarith)
    have h3' := div_le_div_of_nonneg_left z3.le z2 hly_ub
    rw [sub_div] at h1'; linarith
  have h1 : Real.log 2 * (L / Real.log L) - 4 * L / (Real.log L) ^ 2 ≤
      Real.log 2 * (logP / Real.log y) := by
    have hq : L / Real.log L - 3 * L / (Real.log L) ^ 2 ≤ logP / Real.log y := by
      have : L / (Real.log L) ^ 2 + 2 * L / (Real.log L) ^ 2 = 3 * L / (Real.log L) ^ 2 := by ring
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hq (Real.log_pos one_lt_two).le
    have hm2 := mul_le_mul_of_nonneg_right pC23.2.le
      (div_nonneg z3.le (sq_nonneg (Real.log L)))
    rw [mul_sub] at hm1
    have z5 : 0 ≤ L / (Real.log L) ^ 2 := div_nonneg z3.le (sq_nonneg _)
    have hr : Real.log 2 * (3 * L / (Real.log L) ^ 2) =
        3 * (Real.log 2 * (L / (Real.log L) ^ 2)) := by ring
    have hr2 : 4 * L / (Real.log L) ^ 2 = 4 * (L / (Real.log L) ^ 2) := by ring
    linarith
  have h2 : (C₁ / Real.log y) * (logP / Real.log y) ≤ 4 * C₁ * L / (Real.log L) ^ 2 := by
    have ha' : C₁ / Real.log y ≤ 2 * C₁ / Real.log L := by rw [div_le_div_iff₀ z2 z1]; nlinarith
    have hb' : logP / Real.log y ≤ 2 * L / Real.log L := by rw [div_le_div_iff₀ z2 z1]; nlinarith
    calc (C₁ / Real.log y) * (logP / Real.log y)
        ≤ (2 * C₁ / Real.log L) * (2 * L / Real.log L) :=
          mul_le_mul ha' hb' (div_nonneg z0.le z2.le)
            (div_nonneg (by linarith) z1.le)
      _ = 4 * C₁ * L / (Real.log L) ^ 2 := by ring
  have z6 : (4 + 4 * C₁) * L / (Real.log L) ^ 2 =
      4 * L / (Real.log L) ^ 2 + 4 * C₁ * L / (Real.log L) ^ 2 := by ring
  have z4 : (Real.log 2 - C₁ / Real.log y) * (logP / Real.log y) =
      Real.log 2 * (logP / Real.log y) - (C₁ / Real.log y) * (logP / Real.log y) := by ring
  linarith

private theorem pC57 :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      |Real.log (maxRegularDivisorRatio X) /
          (Real.log (X : ℝ) / Real.log (Real.log (X : ℝ))) - Real.log 2| ≤
        C₂ / Real.log (Real.log (X : ℝ)) := by
  rcases chebyshev_theta_two_sided_sandwich with ⟨_, _, hlogP, _, _⟩
  rcases pC30 with ⟨X_th, _, hX_th⟩
  rcases pC31 with ⟨K, hK, hthK⟩
  rcases pC54 with ⟨C₁, hC₁, I₀, hI₀, henv⟩
  set L_min : ℝ := max (max (4 * K * X_th) ((4 * K) ^ 2)) ((2 : ℝ) ^ (50 : ℕ))
  set X₀ : ℕ := max (max 16 (primorial I₀ + 2)) (⌊Real.exp L_min⌋₊ + 2)
  refine ⟨64 * K + 4 * C₁ + 16, by linarith, X₀,
    le_trans (le_max_left _ _) (le_max_left _ _), fun X hX => ?_⟩
  have q0 : 16 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have v2 : primorial I₀ < X := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX; omega
  set L : ℝ := Real.log (X : ℝ)
  have w9 : L_min ≤ L := by
    have h1 : ⌊Real.exp L_min⌋₊ + 2 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_min ≤ (X : ℝ) := le_trans (Nat.lt_floor_add_one _).le
      (by exact_mod_cast (by omega : ⌊Real.exp L_min⌋₊ + 1 ≤ X))
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < X))).mpr h2
  have w5 : (2 : ℝ) ^ (50 : ℕ) ≤ L := le_trans (le_max_right _ _) w9
  have v5 : 0 < L := lt_of_lt_of_le (by norm_num) w5
  have hlL : 34 < Real.log L := by
    have hl := Real.log_le_log (by norm_num) w5
    rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.1]
  have z7 : 0 < Real.log L := by linarith
  have v4 : 0 < L / Real.log L := div_pos v5 z7
  have hub : Real.log (maxRegularDivisorRatio X) / (L / Real.log L) - Real.log 2 ≤
      (64 * K + 4 * C₁ + 16) / Real.log L := by
    have hle : Real.log (maxRegularDivisorRatio X) ≤
        (Real.log 2 / Real.log L) * L + 64 * K * L / (Real.log L) ^ 2 := by
      have v9 : ∀ m : ℕ, 1 ≤ m → m ≤ X → regularDivisorRatio m ≤
          Real.exp ((Real.log 2 / Real.log L) * L + 64 * K * L / (Real.log L) ^ 2) := by
        intro m hm1 hmX
        rw [← Real.log_le_log_iff (pC14 hm1) (Real.exp_pos _), Real.log_exp]
        have hr := pC38 (by linarith : (2 : ℝ) ≤ L) hm1
        have hex := pC37 hK hthK (by linarith : (100 : ℝ) ≤ L)
        have hdv : 0 ≤ Real.log ((divisorCount m : ℝ) / (2 : ℝ) ^ m.primeFactors.card) :=
          Real.log_nonneg ((one_le_div (pow_pos zero_lt_two _)).mpr
            (by exact_mod_cast pC20 hm1))
        have hlm : Real.log (m : ℝ) ≤ L :=
          Real.log_le_log (Nat.cast_pos.mpr hm1) (by exact_mod_cast hmX)
        have hm' := mul_le_mul_of_nonneg_left hlm
          (div_nonneg (Real.log_pos one_lt_two).le z7.le)
        linarith
      have hm := pC17 (by omega : 1 ≤ X) v9
      exact (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one
        (pC18 (by omega)))).mpr hm
    rw [sub_le_iff_le_add, div_le_iff₀ v4]
    have hrw : ((64 * K + 4 * C₁ + 16) / Real.log L + Real.log 2) * (L / Real.log L) =
        (Real.log 2 / Real.log L) * L + (64 * K + 4 * C₁ + 16) * L / (Real.log L) ^ 2 := by
      field_simp; ring
    rw [hrw]
    have hc : 64 * K * L / (Real.log L) ^ 2 ≤
        (64 * K + 4 * C₁ + 16) * L / (Real.log L) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hlb : -((64 * K + 4 * C₁ + 16) / Real.log L) ≤
      Real.log (maxRegularDivisorRatio X) / (L / Real.log L) - Real.log 2 := by
    set A := (Icc I₀ X).filter fun j : ℕ => primorial j ≤ X
    have z4 : I₀ ≤ primorial I₀ := by
      have h2p : 2 ^ I₀ ≤ primorial I₀ := by
        simpa only [primorial, prod_const, card_range] using
          (prod_le_prod' (s := range I₀) fun k _ => (pC0 k).two_le)
      exact le_trans (le_of_lt Nat.lt_two_pow_self) h2p
    have hI0_mem : I₀ ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, le_of_lt v2⟩
    set i : ℕ := A.max' ⟨I₀, hI0_mem⟩
    have w0 : i ∈ A := Finset.max'_mem A ⟨I₀, hI0_mem⟩
    have v3 : I₀ ≤ i := (mem_Icc.mp (mem_filter.mp w0).1).1
    have w3 : primorial i ≤ X := (mem_filter.mp w0).2
    have v7 : X < primorial (i + 1) := by
      by_contra hge'
      have hge : primorial (i + 1) ≤ X := not_lt.mp hge'
      have z9 : i + 1 ≤ X := by
        have v0 : 2 ^ (i + 1) ≤ primorial (i + 1) := by
          simpa only [primorial, prod_const, card_range] using
            (prod_le_prod' (s := range (i + 1)) fun k _ => (pC0 k).two_le)
        have hlt : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
        omega
      have q2 : i + 1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, z9⟩, hge⟩
      exact absurd (Finset.le_max' A (i + 1) q2) (by omega)
    set y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
    have z5 := pC55 (by omega : 1 ≤ i)
    have q1 : primorial (i + 1) = primorial i * Nat.nth Nat.Prime i := by
      rw [primorial, Finset.prod_range_succ]; rfl
    have z2 : L ≤ Real.log (primorial (i + 1) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < X))
        (by exact_mod_cast le_of_lt v7)
    have w6 : L / (2 * K) ≤ y := by
      have q3 : Real.log (primorial (i + 1) : ℝ) = chebyshevTheta (Nat.nth Nat.Prime i : ℝ) :=
        hlogP (i + 1) (by omega)
      have v8 := hthK (Nat.nth Nat.Prime i : ℝ)
        (by exact_mod_cast (pC0 i).two_le)
      have hny : (Nat.nth Nat.Prime i : ℝ) ≤ 2 * y := by dsimp only [y]; exact_mod_cast z5
      rw [div_le_iff₀ (by linarith)]
      have hm := mul_le_mul_of_nonneg_left hny (by linarith : 0 ≤ K)
      linarith
    have w8 : X_th ≤ y := by
      have h1 : 4 * K * X_th ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w9
      rw [div_le_iff₀ (by linarith)] at w6
      have h2 : 0 ≤ 2 * K * X_th := mul_nonneg (by linarith) (by linarith)
      have h3 : 2 * K * X_th ≤ 2 * K * y := by linarith
      exact le_of_mul_le_mul_left h3 (by linarith)
    have w7 : 0 < y := lt_of_lt_of_le (by linarith) w8
    have z6 : (1 / 2 : ℝ) * y ≤ Real.log (primorial i : ℝ) := by
      rw [hlogP i (by omega)]; linarith [(hX_th y w8).1]
    have z0 : Real.log (primorial i : ℝ) ≤ L :=
      Real.log_le_log (Nat.cast_pos.mpr (pC8 i)) (by exact_mod_cast w3)
    have v6 : y ≤ 2 * L := by linarith
    have w4 : Real.log y ≤ Real.log L + Real.log 2 := by
      calc Real.log y ≤ Real.log (2 * L) := Real.log_le_log w7 v6
        _ = Real.log 2 + Real.log L := Real.log_mul two_ne_zero v5.ne'
        _ = Real.log L + Real.log 2 := add_comm _ _
    have w1 : (1 / 2 : ℝ) * Real.log L ≤ Real.log y := by
      rcases le_or_gt (Real.sqrt L) y with hsq | hsq
      · have hl := Real.log_le_log (Real.sqrt_pos.mpr v5) hsq
        rw [Real.log_sqrt v5.le] at hl; linarith
      · exfalso
        have h2 : (4 * K) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w9
        have h5 : 4 * K ≤ Real.sqrt L := (Real.le_sqrt (by linarith) v5.le).mpr h2
        have hm := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg L)
        rw [Real.mul_self_sqrt v5.le] at hm
        have hlb' : L ≤ y * (2 * K) := (div_le_iff₀ (by linarith : 0 < 2 * K)).mp w6
        have hlt' : y * (2 * K) < Real.sqrt L * (2 * K) := mul_lt_mul_of_pos_right hsq (by linarith)
        have hnn : 0 < K * Real.sqrt L := mul_pos (by linarith) (Real.sqrt_pos.mpr v5)
        linarith
    have z8 : 0 < Real.log y := by linarith
    have z3 : L - 2 * Real.log L ≤ Real.log (primorial i : ℝ) := by
      rw [q1, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (pC8 i).ne')
        (Nat.cast_ne_zero.mpr (pC0 i).ne_zero)] at z2
      have hln : Real.log (Nat.nth Nat.Prime i : ℝ) ≤ 2 * Real.log L := by
        have h1 : (Nat.nth Nat.Prime i : ℝ) ≤ 4 * L := by
          have : (Nat.nth Nat.Prime i : ℝ) ≤ 2 * y := by dsimp only [y]; exact_mod_cast z5
          linarith
        calc Real.log (Nat.nth Nat.Prime i : ℝ)
            ≤ Real.log (4 * L) := Real.log_le_log (Nat.cast_pos.mpr (pC0 i).pos) h1
          _ = Real.log 4 + Real.log L := Real.log_mul (by norm_num) v5.ne'
          _ ≤ 2 * Real.log L := by
              have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
              linarith [pC23.2]
      linarith
    have v1 : Real.log (regularDivisorRatio (primorial i)) ≤
        Real.log (maxRegularDivisorRatio X) :=
      Real.log_le_log (pC14 (pC8 i))
        (pC16 (pC8 i) w3)
    have he := (abs_le.mp (henv i v3)).1
    have z1 : 0 < Real.log (primorial i : ℝ) := by linarith
    have hqp : 0 < Real.log (primorial i : ℝ) / Real.log y := div_pos z1 z8
    have hrl : (Real.log 2 - C₁ / Real.log y) * (Real.log (primorial i : ℝ) / Real.log y) ≤
        Real.log (regularDivisorRatio (primorial i)) := by
      have := (le_div_iff₀ hqp).mp (le_sub_iff_add_le.mp he)
      linarith
    have hq := pC56 w5 hC₁ w4 w1 z3 z0
    rw [le_sub_iff_add_le, le_div_iff₀ v4]
    have hrw : (-((64 * K + 4 * C₁ + 16) / Real.log L) + Real.log 2) * (L / Real.log L) =
        Real.log 2 * (L / Real.log L) - (64 * K + 4 * C₁ + 16) * L / (Real.log L) ^ 2 := by
      rw [add_mul, mul_comm (Real.log 2)]; ring
    rw [hrw]
    have w2 : (4 + 4 * C₁) * L / (Real.log L) ^ 2 ≤
        (64 * K + 4 * C₁ + 16) * L / (Real.log L) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) v5.le)
        (sq_nonneg _)
    linarith
  exact abs_le.mpr ⟨hlb, hub⟩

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
        C / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) := by
  have hpart1 : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      |Real.log (maxRegularDivisorRatio X) /
          (Real.log (X : ℝ) / Real.log (Real.log (X : ℝ))) - Real.log 2| ≤
        C / Real.log (Real.log (X : ℝ)) := by
    rcases pC57 with ⟨C₂, hC₂, X₀, hX₀, hge⟩
    set g : ℕ → ℝ := fun X =>
      |Real.log (maxRegularDivisorRatio X) /
          (Real.log (X : ℝ) / Real.log (Real.log (X : ℝ))) - Real.log 2| *
        Real.log (Real.log (X : ℝ))
    have hne : (Icc 16 X₀).Nonempty := ⟨16, mem_Icc.mpr ⟨le_rfl, hX₀⟩⟩
    set C : ℝ := max C₂ ((Icc 16 X₀).sup' hne g + 1)
    refine ⟨C, lt_of_lt_of_le hC₂ (le_max_left _ _), fun X hX => ?_⟩
    have hll : 0 < Real.log (Real.log (X : ℝ)) := pC53 hX
    rcases le_or_gt X X₀ with hle | hgt
    · rw [le_div_iff₀ hll]
      have w6 : g X ≤ (Icc 16 X₀).sup' hne g := Finset.le_sup' g (mem_Icc.mpr ⟨hX, hle⟩)
      have w3 : (Icc 16 X₀).sup' hne g + 1 ≤ C := le_max_right _ _
      change g X ≤ C; linarith
    · exact le_trans (hge X (le_of_lt hgt))
        (div_le_div_of_nonneg_right (le_max_left _ _) hll.le)
  have z6 : Tendsto (fun X : ℕ =>
      Real.log (maxRegularDivisorRatio X) /
        (Real.log (X : ℝ) / Real.log (Real.log (X : ℝ))))
      atTop (𝓝 (Real.log 2)) := by
    rcases hpart1 with ⟨C, hC, hbd⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℝ := Real.exp (Real.exp (C / ε + 1))
    refine ⟨max 16 (⌊M⌋₊ + 2), fun X hX => ?_⟩
    have w5 : 16 ≤ X := le_trans (le_max_left _ _) hX
    have hXM : M < (X : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one M)
      (by exact_mod_cast (show ⌊M⌋₊ + 1 ≤ X by have := le_trans (le_max_right _ _) hX; omega))
    have hl1 : Real.exp (C / ε + 1) < Real.log (X : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hXM; rwa [Real.log_exp] at this
    have hl2 : C / ε + 1 < Real.log (Real.log (X : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos _) hl1; rwa [Real.log_exp] at this
    have hll := pC53 w5
    have hlt : C / Real.log (Real.log (X : ℝ)) < ε := by
      rw [div_lt_iff₀ hll]
      have h1 : C / ε < Real.log (Real.log (X : ℝ)) := by linarith
      have := (div_lt_iff₀ hε).mp h1
      rwa [mul_comm] at this
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hbd X w5) hlt
  have z8 : ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 3 ≤ i →
      |(Real.log (primorialRegularCount i : ℝ) - (i : ℝ) * Real.log 2) /
          (Real.log (primorial i : ℝ) / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) -
        Real.log 2| ≤
        C / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ) := by
    rcases pC54 with ⟨C₁, hC₁, I₀, hI₀, henv⟩
    have w7 : ∀ i : ℕ,
        Real.log (primorialRegularCount i : ℝ) - (i : ℝ) * Real.log 2 =
          Real.log (regularDivisorRatio (primorial i)) := fun i => by
      rcases pC10 i with ⟨hP1, _, _, hPdiv⟩
      rw [regularDivisorRatio, primorialRegularCount, Real.log_div
        (Nat.cast_pos.mpr (pC12 hP1)).ne'
        (Nat.cast_pos.mpr (pC11 hP1)).ne', hPdiv]
      push_cast; rw [Real.log_pow]
    set g : ℕ → ℝ := fun i =>
      |Real.log (regularDivisorRatio (primorial i)) /
          (Real.log (primorial i : ℝ) / Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) -
        Real.log 2| * Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)
    have hne : (Icc 3 I₀).Nonempty := ⟨3, mem_Icc.mpr ⟨le_rfl, hI₀⟩⟩
    set C : ℝ := max C₁ ((Icc 3 I₀).sup' hne g + 1)
    refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun i hi => ?_⟩
    rw [w7 i]
    have hly : 0 < Real.log (Nat.nth Nat.Prime (i - 1) : ℝ) :=
      Real.log_pos (by exact_mod_cast (pC0 (i - 1)).one_lt)
    rcases le_or_gt i I₀ with hle | hgt
    · rw [le_div_iff₀ hly]
      have w6 : g i ≤ (Icc 3 I₀).sup' hne g := Finset.le_sup' g (mem_Icc.mpr ⟨hi, hle⟩)
      have w3 : (Icc 3 I₀).sup' hne g + 1 ≤ C := le_max_right _ _
      change g i ≤ C; linarith
    · exact le_trans (henv i (le_of_lt hgt))
        (div_le_div_of_nonneg_right (le_max_left _ _) hly.le)
  have w0 : Tendsto (fun i : ℕ =>
      Real.log (regularDivisorRatio (primorial i)) /
        (Real.log (primorial i : ℝ) / Real.log (Real.log (primorial i : ℝ))))
      atTop (𝓝 (Real.log 2)) := by
    rcases chebyshev_theta_two_sided_sandwich with ⟨_, _, hlogP, _, _⟩
    rcases pC30 with ⟨X_th, _, hX_th⟩
    rcases pC54 with ⟨C₁, hC₁, I₀, _, henv⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B : ℝ := max X_th (Real.exp (max 10 ((2 * C₁ + 8) / ε)))
    refine ⟨max I₀ (⌊B⌋₊ + 6), fun i hi => ?_⟩
    have hi0 : I₀ ≤ i := le_trans (le_max_left _ _) hi
    set y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
    have hyB : B ≤ y := by
      have h1 := pC2 (i - 1)
      have h2 : ⌊B⌋₊ + 6 ≤ i := le_trans (le_max_right _ _) hi
      exact le_trans (Nat.lt_floor_add_one B).le
        (by dsimp only [y]; exact_mod_cast (by omega : ⌊B⌋₊ + 1 ≤ Nat.nth Nat.Prime (i - 1)))
    have hy_th : X_th ≤ y := le_trans (le_max_left _ _) hyB
    have z9 : Real.exp (max 10 ((2 * C₁ + 8) / ε)) ≤ y := le_trans (le_max_right _ _) hyB
    have w1 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) z9
    have z4 : max 10 ((2 * C₁ + 8) / ε) ≤ Real.log y := (Real.le_log_iff_exp_le w1).mpr z9
    have w2 : 10 ≤ Real.log y := le_trans (le_max_left _ _) z4
    have hlyε : (2 * C₁ + 8) / ε ≤ Real.log y := le_trans (le_max_right _ _) z4
    have z5 : 0 < Real.log y := by linarith
    rcases hX_th y hy_th with ⟨hthl, hthu⟩
    have hlp : Real.log (primorial i : ℝ) = chebyshevTheta y := hlogP i (by omega)
    have z2 : 0 < Real.log (primorial i : ℝ) := by linarith
    have z0 : |Real.log (Real.log (primorial i : ℝ)) - Real.log y| ≤ 1 := by
      rw [abs_le]; constructor
      · have hl := Real.log_le_log (by linarith)
          (show (1 / 2 : ℝ) * y ≤ Real.log (primorial i : ℝ)
          by linarith)
        rw [Real.log_mul (by norm_num) w1.ne', show Real.log (1 / 2 : ℝ) = -Real.log 2 by simp]
          at hl
        linarith [pC23.2]
      · have hl := Real.log_le_log z2 (show Real.log (primorial i : ℝ) ≤ 2 * y by linarith)
        rw [Real.log_mul two_ne_zero w1.ne'] at hl
        linarith [pC23.2]
    set Q : ℝ := Real.log (regularDivisorRatio (primorial i)) /
      (Real.log (primorial i : ℝ) / Real.log y)
    have hQ : |Q - Real.log 2| ≤ C₁ / Real.log y := henv i hi0
    have z3 : Real.log (regularDivisorRatio (primorial i)) /
        (Real.log (primorial i : ℝ) / Real.log (Real.log (primorial i : ℝ))) =
        Q * (Real.log (Real.log (primorial i : ℝ)) / Real.log y) := by
      dsimp only [Q]; field_simp
    have w4 : |Real.log (Real.log (primorial i : ℝ)) / Real.log y - 1| ≤ 1 / Real.log y := by
      have hrw : Real.log (Real.log (primorial i : ℝ)) / Real.log y - 1 =
          (Real.log (Real.log (primorial i : ℝ)) - Real.log y) / Real.log y :=
        div_sub_one z5.ne'
      rw [hrw, abs_div, abs_of_pos z5]
      exact div_le_div_of_nonneg_right z0 z5.le
    rw [Real.dist_eq, z3]
    have z7 : Q * (Real.log (Real.log (primorial i : ℝ)) / Real.log y) - Real.log 2 =
        (Q - Real.log 2) * (Real.log (Real.log (primorial i : ℝ)) / Real.log y) +
          Real.log 2 * (Real.log (Real.log (primorial i : ℝ)) / Real.log y - 1) := by ring
    rw [z7]
    have z1 : |Real.log (Real.log (primorial i : ℝ)) / Real.log y| ≤ 2 := by
      have := (abs_le.mp w4).2; have := (abs_le.mp w4).1
      rw [abs_le]; constructor <;>
        linarith [show 1 / Real.log y ≤ 1 from (div_le_one z5).mpr (by linarith)]
    have w8 : |(Q - Real.log 2) * (Real.log (Real.log (primorial i : ℝ)) / Real.log y) +
        Real.log 2 * (Real.log (Real.log (primorial i : ℝ)) / Real.log y - 1)| ≤
        (2 * C₁ + 2) / Real.log y := by
      have h1 := abs_add_le
        ((Q - Real.log 2) * (Real.log (Real.log (primorial i : ℝ)) / Real.log y))
        (Real.log 2 * (Real.log (Real.log (primorial i : ℝ)) / Real.log y - 1))
      rw [abs_mul, abs_mul, abs_of_pos (Real.log_pos one_lt_two)] at h1
      have h2 : |Q - Real.log 2| * |Real.log (Real.log (primorial i : ℝ)) / Real.log y| ≤
          (C₁ / Real.log y) * 2 :=
        mul_le_mul hQ z1 (abs_nonneg _) (div_nonneg hC₁.le z5.le)
      have h3 : Real.log 2 * |Real.log (Real.log (primorial i : ℝ)) / Real.log y - 1| ≤
          2 * (1 / Real.log y) :=
        mul_le_mul (by linarith [pC23.2]) w4 (abs_nonneg _) (by norm_num)
      have hrw : (C₁ / Real.log y) * 2 + 2 * (1 / Real.log y) = (2 * C₁ + 2) / Real.log y := by ring
      linarith
    have w9 : (2 * C₁ + 2) / Real.log y < ε := by
      rw [div_lt_iff₀ z5]
      have := (div_le_iff₀ hε).mp hlyε
      linarith
    exact lt_of_le_of_lt w8 w9
  exact ⟨hpart1, z6, w0, z8⟩

private theorem pC58 {K : ℝ} (hK : 2 ≤ K)
    (hthK : ∀ x : ℝ, 2 ≤ x → chebyshevTheta x ≤ K * x)
    {S : Finset ℕ} (hSpr : ∀ p ∈ S, p.Prime) {z : ℝ} (hz2 : 2 ≤ z)
    (hSz : ∀ p ∈ S, (p : ℝ) ≤ z) :
    smoothMean S (Real.log 2 / Real.log z) ≤ 5 * K * z + 4000 := by
  have z2 : 0 < z := by linarith
  have z0 : 0 < Real.log z := Real.log_pos (by linarith)
  set γ : ℝ := Real.log 2 / Real.log z
  have hγ : 0 < γ := div_pos (Real.log_pos one_lt_two) z0
  have ht_all : ∀ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1) ≤ 2 * Real.log z := fun p hp => by
    have hpp := hSpr p hp
    have z1 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
    have z7 : γ * Real.log (p : ℝ) ≤ (p : ℝ) ^ γ - 1 := by
      rw [Real.rpow_def_of_pos z1]; linarith [Real.add_one_le_exp (Real.log (p : ℝ) * γ)]
    calc Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1)
        ≤ Real.log (p : ℝ) / (γ * Real.log (p : ℝ)) :=
          div_le_div_of_nonneg_left hlp.le (mul_pos hγ hlp) z7
      _ = 1 / γ := by field_simp
      _ = Real.log z / Real.log 2 := by dsimp only [γ]; field_simp
      _ ≤ 2 * Real.log z := by
          rw [div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith [pC23.1]
  rcases lt_or_ge z 256 with hlt | hge
  · have hs : smoothMean S γ ≤ (S.card : ℝ) * (2 * Real.log z) := by
      simpa [smoothMean, sum_const, nsmul_eq_mul] using sum_le_sum ht_all
    have z3 : Real.log z ≤ 6 := by
      have hl := Real.log_le_log z2 (show z ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num; linarith)
      rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.2]
    have z5 : S ⊆ range (⌊z⌋₊ + 1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hSz p hp)))
    have hc : (S.card : ℝ) ≤ 257 := by
      have h1 : S.card ≤ ⌊z⌋₊ + 1 := by simpa using card_le_card z5
      have h2 : (S.card : ℝ) ≤ (⌊z⌋₊ : ℝ) + 1 := by exact_mod_cast h1
      linarith [Nat.floor_le z2.le]
    have hm := mul_le_mul hc (show 2 * Real.log z ≤ 12 by linarith)
      (mul_nonneg zero_le_two z0.le) (by norm_num)
    linarith [mul_nonneg (show (0 : ℝ) ≤ K by linarith) z2.le]
  · set Slo := S.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt z
    set Shi := S.filter fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt z
    have hsp : smoothMean S γ =
        (∑ p ∈ Slo, Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1)) +
        (∑ p ∈ Shi, Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1)) := by
      simpa [smoothMean, Slo, Shi] using (Finset.sum_filter_add_sum_filter_not S
        (fun p : ℕ => (p : ℝ) ≤ Real.sqrt z)
        (fun p => Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1))).symm
    have hlo : ∑ p ∈ Slo, Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1) ≤ 2 * K * z := by
      have hs : ∑ p ∈ Slo, Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1) ≤
          (Slo.card : ℝ) * (2 * Real.log z) := by
        simpa [sum_const, nsmul_eq_mul] using
          sum_le_sum fun p hp => ht_all p (mem_filter.mp hp).1
      have z5 : Slo ⊆ (range (⌊Real.sqrt z⌋₊ + 1)).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_floor (mem_filter.mp hp).2)), hSpr p (mem_filter.mp hp).1⟩
      have hc : (Slo.card : ℝ) ≤ 2 * Real.sqrt z := by
        have ha : (Slo.card : ℝ) ≤
            (((range (⌊Real.sqrt z⌋₊ + 1)).filter Nat.Prime).card : ℝ) :=
          by exact_mod_cast card_le_card z5
        have hb := pC32 (Real.sqrt z)
        rw [max_eq_left (Real.sqrt_nonneg z)] at hb
        have h1 : (1 : ℝ) ≤ Real.sqrt z := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hls : Real.log z ≤ 4 * z ^ (1 / 4 : ℝ) := pC27 (by linarith)
      have z6 : (4 : ℝ) ≤ z ^ (1 / 4 : ℝ) := by
        have ht' := Real.rpow_le_rpow (by norm_num) hge (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num,
          Real.rpow_one] at ht'
      have z4 : Real.sqrt z * (z ^ (1 / 4 : ℝ)) ^ 2 = z := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul z2.le,
          ← Real.rpow_add z2]; norm_num
      have hm1 := mul_le_mul hc (mul_le_mul_of_nonneg_left hls zero_le_two)
        (mul_nonneg zero_le_two z0.le) (mul_nonneg zero_le_two (Real.sqrt_nonneg z))
      have hm2 : 4 * z ^ (1 / 4 : ℝ) ≤ (z ^ (1 / 4 : ℝ)) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_right z6 (Real.rpow_nonneg z2.le _)
      have hm3 := mul_le_mul_of_nonneg_left hm2 (Real.sqrt_nonneg z)
      have h2K : 2 * z ≤ K * z := mul_le_mul_of_nonneg_right hK z2.le
      linarith
    have hhi : ∑ p ∈ Shi, Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1) ≤ 3 * K * z := by
      have ht : ∀ p ∈ Shi, Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1) ≤ 3 * Real.log (p : ℝ) := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hp1, hgt⟩
        have hpp := hSpr p hp1
        have hpγ : (7 / 5 : ℝ) ≤ (p : ℝ) ^ γ := by
          have h1 := Real.rpow_le_rpow (Real.sqrt_nonneg z) (not_le.mp hgt).le hγ.le
          have h2 : (Real.sqrt z) ^ γ = Real.sqrt 2 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul z2.le, Real.rpow_def_of_pos z2]
            dsimp only [γ]
            have hr : Real.log z * (1 / 2 * (Real.log 2 / Real.log z)) =
                (1 / 2 : ℝ) * Real.log 2 := by field_simp
            rw [hr, Real.sqrt_eq_rpow, Real.rpow_def_of_pos zero_lt_two, mul_comm]
          have h3 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) zero_le_two]; norm_num
          linarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le)]
      have hs : ∑ p ∈ Shi, Real.log (p : ℝ) / ((p : ℝ) ^ γ - 1) ≤
          3 * ∑ p ∈ Shi, Real.log (p : ℝ) := by rw [mul_sum]; exact sum_le_sum ht
      have z5 : Shi ⊆ (range (⌊z⌋₊ + 1)).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_floor (hSz p (mem_filter.mp hp).1))),
          hSpr p (mem_filter.mp hp).1⟩
      have hth : ∑ p ∈ Shi, Real.log (p : ℝ) ≤ chebyshevTheta z :=
        sum_le_sum_of_subset_of_nonneg z5 fun p hp _ =>
          Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.one_le)
      linarith [hthK z hz2]
    linarith

private theorem pC59 {K : ℝ} (hK : 2 ≤ K)
    (hthK : ∀ x : ℝ, 2 ≤ x → chebyshevTheta x ≤ K * x)
    {X_th : ℝ}
    (hX_th : ∀ x : ℝ, X_th ≤ x →
      (92 / 100 : ℝ) * x ≤ chebyshevTheta x ∧ chebyshevTheta x ≤ (111 / 100 : ℝ) * x)
    {L : ℝ} (hL_th : X_th ≤ L) (hL_K : (16 * K) ^ 2 ≤ L) (hL_big : (2 : ℝ) ^ (50 : ℕ) ≤ L) :
    let Δ : ℝ := 46 * Real.sqrt (L * Real.log L)
    ∃ z : ℝ, ∃ S : Finset ℕ,
      16 ≤ z ∧ L / (8 * K) ≤ z ∧ z ≤ 2 * L + 4 ∧
      S.Nonempty ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, (p : ℝ) ≤ z) ∧
      (∑ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime,
          (-Real.log (1 - (p : ℝ) ^ (-(Real.log 2 / Real.log z))) - Real.log 2) =
        smoothCumulant S (Real.log 2 / Real.log z) - (S.card : ℝ) * Real.log 2) ∧
      L - Δ - Real.log z ≤ smoothMean S (Real.log 2 / Real.log z) ∧
      smoothMean S (Real.log 2 / Real.log z) ≤ L - Δ := by
  intro Δ
  have w7 : 0 < L := lt_of_lt_of_le (by norm_num) hL_big
  have hlL : 34 < Real.log L := by
    have hl := Real.log_le_log (by norm_num) hL_big
    rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.1]
  have z2 : 0 < Real.log L := by linarith
  have hΔ_ub : Δ ≤ (1 / 10 : ℝ) * L := by
    have hls : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := pC27 (by linarith)
    have h34 : (900000 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
      have h28 : (2 : ℝ) ^ (28 : ℕ) ≤ L := le_trans (by norm_num) hL_big
      have ht := Real.rpow_le_rpow (by norm_num) h28 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (28 : ℕ) * (3 / 4 : ℝ) = (21 : ℕ) by norm_num, Real.rpow_natCast] at ht
      linarith [show (900000 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) by norm_num]
    have hsp : L ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = L := by rw [← Real.rpow_add w7]; norm_num
    have hsq : Δ ^ 2 ≤ ((1 / 10 : ℝ) * L) ^ 2 := by
      dsimp only [Δ]; rw [mul_pow, Real.sq_sqrt (mul_pos w7 z2).le]
      have hm := mul_le_mul h34 hls z2.le (Real.rpow_nonneg w7.le _)
      have h1 : 211600 * Real.log L ≤ L := by linarith
      have hm2 := mul_le_mul_of_nonneg_left h1 w7.le
      linarith
    exact le_of_sq_le_sq hsq (by linarith)
  set P : ℕ → Finset ℕ := fun n => (range (n + 1)).filter Nat.Prime
  set F : ℕ → ℝ := fun n => smoothMean (P n) (Real.log 2 / Real.log (n : ℝ))
  set Nhi : ℕ := ⌊2 * L⌋₊ + 2
  have hF2 : F 2 ≤ L - Δ := by
    have hP2 : P 2 = {2} := by
      ext p; simp only [P, mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hlt, hp⟩; have := hp.two_le; omega
      · rintro rfl; exact ⟨by omega, Nat.prime_two⟩
    dsimp only [F]; rw [hP2, smoothMean, Finset.sum_singleton,
      Nat.cast_ofNat, div_self (Real.log_pos one_lt_two).ne', Real.rpow_one]
    linarith [pC23.2]
  have w1 : L - Δ < F Nhi := by
    have v5 : 2 * L ≤ (Nhi : ℝ) := by
      have := Nat.lt_floor_add_one (2 * L)
      have hc : (⌊2 * L⌋₊ : ℝ) + 1 ≤ (Nhi : ℝ) := by dsimp only [Nhi]; exact_mod_cast (by omega :
        ⌊2 * L⌋₊ + 1 ≤ ⌊2 * L⌋₊ + 2)
      linarith
    have v0 : 0 < (Nhi : ℝ) := by linarith
    have hlN : 0 < Real.log (Nhi : ℝ) := Real.log_pos (by linarith)
    have hγN : 0 < Real.log 2 / Real.log (Nhi : ℝ) := div_pos (Real.log_pos one_lt_two) hlN
    have z3 : chebyshevTheta (Nhi : ℝ) ≤ F Nhi := by
      dsimp only [F, smoothMean, chebyshevTheta]
      rw [Nat.floor_natCast]
      refine sum_le_sum fun p hp => ?_
      rcases mem_filter.mp hp with ⟨hr, hpp⟩
      have w9 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hpN : (p : ℝ) ≤ (Nhi : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr)
      have hpγ : (p : ℝ) ^ (Real.log 2 / Real.log (Nhi : ℝ)) ≤ 2 := by
        calc (p : ℝ) ^ (Real.log 2 / Real.log (Nhi : ℝ))
            ≤ (Nhi : ℝ) ^ (Real.log 2 / Real.log (Nhi : ℝ)) :=
              Real.rpow_le_rpow w9.le hpN hγN.le
          _ = 2 := by
              rw [Real.rpow_def_of_pos v0, mul_div_cancel₀ _ hlN.ne', Real.exp_log zero_lt_two]
      have v9 : 1 < (p : ℝ) ^ (Real.log 2 / Real.log (Nhi : ℝ)) :=
        Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hγN
      exact (le_div_iff₀ (by linarith)).mpr
        (by nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le)])
    have z9 := (hX_th (Nhi : ℝ) (by linarith)).1
    have v4 := mul_le_mul_of_nonneg_left v5 (by norm_num : (0 : ℝ) ≤ 92 / 100)
    have hposΔ : 0 ≤ Δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith
  set A := (Icc 2 Nhi).filter fun n : ℕ => F n ≤ L - Δ
  have h2A : 2 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 2 _⟩, hF2⟩
  set N : ℕ := A.max' ⟨2, h2A⟩
  have hNA : N ∈ A := Finset.max'_mem A ⟨2, h2A⟩
  have hN2 : 2 ≤ N := (mem_Icc.mp (mem_filter.mp hNA).1).1
  have v6 : N ≤ Nhi := (mem_Icc.mp (mem_filter.mp hNA).1).2
  have hFN : F N ≤ L - Δ := (mem_filter.mp hNA).2
  have v2 : N < Nhi := by
    by_contra hge
    have heq : N = Nhi := le_antisymm v6 (not_lt.mp hge)
    exact not_le.mpr w1 (by simpa only [heq] using hFN)
  have v8 : L - Δ < F (N + 1) := by
    by_contra hle
    have hm : N + 1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, v2⟩, not_lt.mp hle⟩
    exact absurd (Finset.le_max' A (N + 1) hm) (by omega)
  have z8 : (P N).Nonempty := ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩⟩
  have z4 : ∀ p ∈ P N, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hPN_le : ∀ p ∈ P N, p ≤ N := fun p hp =>
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
  have hex_z : ∃ z : ℝ, (N : ℝ) ≤ z ∧ z ≤ (N + 1 : ℝ) ∧
      (∑ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime,
          (-Real.log (1 - (p : ℝ) ^ (-(Real.log 2 / Real.log z))) - Real.log 2) =
        smoothCumulant (P N) (Real.log 2 / Real.log z) - ((P N).card : ℝ) * Real.log 2) ∧
      L - Δ - Real.log z ≤ smoothMean (P N) (Real.log 2 / Real.log z) ∧
      smoothMean (P N) (Real.log 2 / Real.log z) ≤ L - Δ := by
    set g : ℝ → ℝ := fun z => smoothMean (P N) (Real.log 2 / Real.log z)
    have z0 : ∑ p ∈ (range (⌊((N + 1 : ℕ) : ℝ)⌋₊ + 1)).filter Nat.Prime,
        (-Real.log (1 - (p : ℝ) ^ (-(Real.log 2 / Real.log ((N + 1 : ℕ) : ℝ)))) - Real.log 2) =
        smoothCumulant (P N) (Real.log 2 / Real.log ((N + 1 : ℕ) : ℝ)) -
          ((P N).card : ℝ) * Real.log 2 := by
      rw [Nat.floor_natCast, smoothCumulant, ← Finset.sum_neg_distrib]
      have z6 : (range (N + 1 + 1)).filter Nat.Prime =
          if (N + 1).Prime then insert (N + 1) (P N) else P N := by
        dsimp only [P]; rw [Finset.range_add_one, Finset.filter_insert]
      rw [z6]
      split_ifs with hp
      · have v1 : N + 1 ∉ P N := fun hm => absurd (hPN_le _ hm) (by omega)
        rw [sum_insert v1]
        have hz1 : 0 < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
        have hl1 : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))
        have v3 : ((N + 1 : ℕ) : ℝ) ^ (-(Real.log 2 / Real.log ((N + 1 : ℕ) : ℝ))) = 1 / 2 := by
          rw [Real.rpow_neg hz1.le, Real.rpow_def_of_pos hz1, mul_div_cancel₀ _ hl1.ne',
            Real.exp_log zero_lt_two, one_div]
        have w0 : -Real.log (1 - (1 / 2 : ℝ)) - Real.log 2 = 0 := by
          rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg, sub_self]
        rw [v3, w0, zero_add, sum_sub_distrib, sum_const, nsmul_eq_mul]
      · rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rcases le_or_gt (L - Δ) (g ((N + 1 : ℕ) : ℝ)) with hge | hlt
    · have hcont : ContinuousOn g (Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) := by
        refine continuousOn_finsetSum (P N) fun p hp => ?_
        have hpp := z4 p hp
        have w9 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
        have w8 : ContinuousOn (fun z : ℝ => Real.log 2 / Real.log z)
            (Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) := by
          refine ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_) ?_
          · intro z hz; have : (2 : ℝ) ≤ z := le_trans (by exact_mod_cast hN2) hz.1
            exact ne_of_gt (by linarith)
          · intro z hz; have : (1 : ℝ) < z := lt_of_lt_of_le one_lt_two
              (le_trans (by exact_mod_cast hN2) hz.1)
            exact (Real.log_pos this).ne'
        have v7 : ContinuousOn (fun z : ℝ => (p : ℝ) ^ (Real.log 2 / Real.log z) - 1)
            (Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) := by
          have heq : (fun z : ℝ => (p : ℝ) ^ (Real.log 2 / Real.log z) - 1) =
              fun z : ℝ => Real.exp (Real.log (p : ℝ) * (Real.log 2 / Real.log z)) - 1 := by
            ext z; rw [Real.rpow_def_of_pos w9]
          rw [heq]
          exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul w8)).sub
            continuousOn_const
        refine ContinuousOn.div continuousOn_const v7 fun z hz => ?_
        have hz1 : (1 : ℝ) < z := lt_of_lt_of_le one_lt_two (le_trans (by exact_mod_cast hN2) hz.1)
        exact (sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast hpp.one_lt)
          (div_pos (Real.log_pos one_lt_two) (Real.log_pos hz1)))).ne'
      have hmem : L - Δ ∈ Set.Icc (g (N : ℝ)) (g ((N + 1 : ℕ) : ℝ)) := ⟨hFN, hge⟩
      have hleN : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      rcases intermediate_value_Icc hleN hcont hmem with ⟨z, ⟨hzlo, hzhi⟩, hgz⟩
      refine ⟨z, hzlo, by push_cast at hzhi ⊢; exact hzhi, ?_, ?_, hgz.le⟩
      · rcases eq_or_lt_of_le hzhi with rfl | hltz
        · exact z0
        · have hfl : ⌊z⌋₊ = N := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg N) hzlo)).mpr
            ⟨hzlo, by push_cast at hltz ⊢; exact hltz⟩
          rw [hfl, smoothCumulant, ← Finset.sum_neg_distrib, sum_sub_distrib,
            sum_const, nsmul_eq_mul]
      · have hlz : 0 ≤ Real.log z :=
          Real.log_nonneg (le_trans one_le_two (le_trans (by exact_mod_cast hN2) hzlo))
        linarith
    · refine ⟨((N + 1 : ℕ) : ℝ), by exact_mod_cast Nat.le_succ N, by push_cast; rfl,
        z0, ?_, hlt.le⟩
      have w2 : F (N + 1) ≤ g ((N + 1 : ℕ) : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) := by
        dsimp only [F, g, smoothMean]
        have z6 : P (N + 1) = if (N + 1).Prime then insert (N + 1) (P N) else P N := by
          dsimp only [P]; rw [Finset.range_add_one, Finset.filter_insert]
        rw [z6]
        split_ifs with hp
        · have v1 : N + 1 ∉ P N := fun hm => absurd (hPN_le _ hm) (by omega)
          rw [sum_insert v1]
          have hz1 : 0 < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
          have hl1 : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))
          have v3 : ((N + 1 : ℕ) : ℝ) ^ (Real.log 2 / Real.log ((N + 1 : ℕ) : ℝ)) = 2 := by
            rw [Real.rpow_def_of_pos hz1, mul_div_cancel₀ _ hl1.ne', Real.exp_log zero_lt_two]
          rw [v3]; linarith
        · have hl1 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
          linarith
      linarith
  rcases hex_z with ⟨z, hzlo, hzhi, hcum, hm_lb, hm_ub⟩
  have hz2 : (2 : ℝ) ≤ z := le_trans (by exact_mod_cast hN2) hzlo
  have w3 : 0 < z := by linarith
  have z5 : 0 < Real.log z := Real.log_pos (by linarith)
  have w6 : z ≤ 2 * L + 4 := by
    have h1 : (N : ℝ) + 1 ≤ (Nhi : ℝ) := by exact_mod_cast v2
    have h2 : (Nhi : ℝ) ≤ 2 * L + 2 := by
      dsimp only [Nhi]; push_cast; linarith [Nat.floor_le (mul_nonneg zero_le_two w7.le)]
    linarith
  have hSz : ∀ p ∈ P N, (p : ℝ) ≤ z := fun p hp =>
    le_trans (by exact_mod_cast hPN_le p hp) hzlo
  have z1 : smoothMean (P N) (Real.log 2 / Real.log z) ≤ 5 * K * z + 4000 := pC58 hK hthK z4 hz2 hSz
  have z7 : Real.log z ≤ 2 * Real.log L := by
    calc Real.log z ≤ Real.log (4 * L) := Real.log_le_log w3 (by linarith)
      _ = Real.log 4 + Real.log L := Real.log_mul (by norm_num) w7.ne'
      _ ≤ 2 * Real.log L := by
          have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
          linarith [pC23.2]
  have w4 : L / (8 * K) ≤ z := by
    have h1 : (5 / 8 : ℝ) * L ≤ 5 * K * z := by
      have hll : 2 * Real.log L ≤ (1 / 10 : ℝ) * L := by
        have hs := pC28 (by linarith : (1 : ℝ) ≤ L)
        have h1' : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
        have hsq : 320 * Real.sqrt L ≤ L := by
          have h20 : (320 : ℝ) ≤ Real.sqrt L := by
            rw [Real.le_sqrt (by norm_num) w7.le]
            linarith [show (320 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (50 : ℕ) by norm_num]
          have := mul_le_mul_of_nonneg_right h20 (Real.sqrt_nonneg L)
          linarith [Real.mul_self_sqrt w7.le]
        linarith
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have q0 : (16 : ℝ) ≤ z := by
    have w5 : 0 < 8 * K := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_two hK)
    have h1 : 16 * (8 * K) ≤ (16 * K) ^ 2 := by
      have hr : (16 * K) ^ 2 - 16 * (8 * K) = 128 * K * (2 * K - 1) := by ring
      refine sub_nonneg.mp (hr ▸ mul_nonneg ?_ ?_)
      · exact mul_nonneg (by norm_num) (le_trans zero_le_two hK)
      · exact sub_nonneg.mpr (le_trans one_le_two (le_trans hK (by linarith [hK])))
    exact le_of_mul_le_mul_right
      (le_trans (le_trans h1 hL_K) ((div_le_iff₀ w5).mp w4)) w5
  exact ⟨z, P N, q0, w4, w6, z8, z4, hSz, hcum, hm_lb, hm_ub⟩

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
      ¬ IsA301893 m) := by
  have hpart1 : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ I₀ : ℕ, 3 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i →
      ∀ b : ℕ, 2 ≤ b → b.primeFactors ⊆ firstPrimes i →
        Real.log (b : ℝ) ≤
          c₀ * (Nat.nth Nat.Prime (i - 1) : ℝ) /
            (Real.log (Nat.nth Nat.Prime (i - 1) : ℝ)) ^ 2 →
        ¬ IsA301893 (b * primorial i) := by
    rcases pC48 with ⟨I₁, _, hcore⟩
    rcases primorial_saddle_point_asymptotics with ⟨_, ⟨I₂, _, hsp⟩⟩
    set I₀ : ℕ := max (max I₁ I₂) 10
    refine ⟨1 / 50000, by norm_num, I₀, by omega, fun i hi b hb hbpf hlogb hA => ?_⟩
    have hi1 : I₁ ≤ i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi
    have hi2 : I₂ ≤ i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
    set y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
    have hy2 : (5 : ℝ) ≤ y := by
      have := pC2 (i - 1); dsimp only [y]
      exact_mod_cast (by omega : 5 ≤ Nat.nth Nat.Prime (i - 1))
    have v7 : 0 < y := by linarith
    have hly : 1 < Real.log y := (Real.lt_log_iff_exp_lt v7).mpr (lt_trans pC22 (by linarith))
    have w3 : 0 < Real.log y := by linarith
    rcases pC10 i with ⟨hP1, _, hPpf, _⟩
    have hlogP_pos : 0 < Real.log (primorial i : ℝ) := by
      have h0 : 0 ∈ range i := mem_range.mpr (by omega)
      have h2P : 2 ≤ primorial i := le_trans (pC0 0).two_le
        (Finset.single_le_prod' (fun k _ => (pC0 k).one_le) h0)
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < primorial i))
    have hcalc := smoothCount_rankin_tilted_chebyshev_and_convexity (firstPrimes i)
      (pC5 (by omega)) (fun p hp => pC3 hp)
    rcases hcalc.2.2.1 (Real.log (primorial i : ℝ)) hlogP_pos with ⟨β, ⟨hβ, hβeq⟩, _⟩
    rcases hcore i hi1 β hβ hβeq with ⟨k, q, _, _, hqp, _, _, _, _, hmP, hgain⟩
    have hβ_ub : β ≤ 2 / Real.log y := by
      have hub := (hsp i hi2 β hβ hβeq).2
      have hyβ5 : y ^ β ≤ 5 := le_trans hub (by
        have : (5 / 2 : ℝ) / Real.log y ≤ 5 / 2 := div_le_self (by norm_num) hly.le; linarith)
      have hl := Real.log_le_log (Real.rpow_pos_of_pos v7 β) hyβ5
      rw [Real.log_rpow v7] at hl
      rw [le_div_iff₀ w3]
      have hl5 : Real.log (5 : ℝ) ≤ 2 := by
        have : Real.log (5 : ℝ) ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at this; push_cast at this
        have : Real.log (5 : ℝ) ≤ 2 := by
          have he : (5 : ℝ) ≤ (1 + (1 / 4 : ℝ)) ^ (8 : ℕ) := by norm_num
          have h1e : (1 : ℝ) + 1 / 4 ≤ Real.exp (1 / 4 : ℝ) := by
            have := Real.add_one_le_exp (1 / 4 : ℝ); linarith
          have hx := pow_le_pow_left₀ (by norm_num) h1e 8
          rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 / 4 : ℝ) = 2 by norm_num] at hx
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr (le_trans he hx)
        exact this
      linarith
    set M := b * primorial i
    have hM1 : 1 ≤ M := Nat.mul_pos (by omega) hP1
    have q8 : M.primeFactors = firstPrimes i := by
      rw [Nat.primeFactors_mul (by omega) (by omega), hPpf, Finset.union_eq_right.mpr hbpf]
    have v6 := hcalc.1 M hM1 β hβ
    rw [← q8, ← regularCount_support_recurrence_and_compression.2.1 M hM1] at v6
    have hdM : (2 : ℝ) ^ i ≤ (divisorCount M : ℝ) := by
      have := pC20 hM1
      rw [q8, pC4] at this; exact_mod_cast this
    have q1 : Real.log (regularDivisorRatio M) ≤
        β * Real.log (primorial i : ℝ) + smoothCumulant (firstPrimes i) β -
          (i : ℝ) * Real.log 2 + (2 / 50000 : ℝ) * y / (Real.log y) ^ 3 := by
      rw [regularDivisorRatio, Real.log_div (Nat.cast_pos.mpr (pC12 hM1)).ne'
        (Nat.cast_pos.mpr (pC11 hM1)).ne']
      have hlr : Real.log (regularCount M : ℝ) ≤
          β * Real.log (M : ℝ) + smoothCumulant (firstPrimes i) β := by
        have h' := Real.log_le_log (Nat.cast_pos.mpr (pC12 hM1)) v6
        rw [Real.log_exp] at h'; simpa only [q8] using h'
      have hld : (i : ℝ) * Real.log 2 ≤ Real.log (divisorCount M : ℝ) := by
        have := Real.log_le_log (pow_pos zero_lt_two i) hdM; rwa [Real.log_pow] at this
      have hlM : Real.log (M : ℝ) = Real.log (b : ℝ) + Real.log (primorial i : ℝ) := by
        dsimp only [M]; push_cast
        exact Real.log_mul (by exact_mod_cast (by omega : b ≠ 0))
          (Nat.cast_ne_zero.mpr (by omega))
      have hβb : β * Real.log (b : ℝ) ≤ (2 / 50000 : ℝ) * y / (Real.log y) ^ 3 := by
        have q12 : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
        calc β * Real.log (b : ℝ)
            ≤ (2 / Real.log y) * ((1 / 50000 : ℝ) * y / (Real.log y) ^ 2) :=
              mul_le_mul hβ_ub hlogb q12 (div_nonneg zero_le_two w3.le)
          _ = (2 / 50000 : ℝ) * y / (Real.log y) ^ 3 := by ring
      rw [hlM, mul_add] at hlr; linarith
    set m' := primorial (i - k) * q
    have hm'1 : 1 ≤ m' := Nat.mul_pos (pC8 (i - k)) hqp.pos
    have hm'M : m' < M := lt_of_lt_of_le hmP (Nat.le_mul_of_pos_left _ (by omega))
    have q13 : (0 : ℝ) < (1 / 4000 - 2 / 50000 : ℝ) * y / (Real.log y) ^ 3 :=
      div_pos (mul_pos (by norm_num) v7) (pow_pos w3 3)
    have z8 : Real.log (regularDivisorRatio M) < Real.log (regularDivisorRatio m') := by
      have hrw : (1 / 4000 : ℝ) * y / (Real.log y) ^ 3 - (2 / 50000 : ℝ) * y / (Real.log y) ^ 3 =
          (1 / 4000 - 2 / 50000 : ℝ) * y / (Real.log y) ^ 3 := by ring
      linarith
    have q16 := ((regularCount_support_recurrence_and_compression.1 M).mp hA).2 m' hm'1 hm'M
    have z9 := Real.log_le_log (pC14 hm'1) q16.le
    linarith
  have w4 :
      {i : ℕ | ∃ p : ℕ, p.Prime ∧ p ∣ primorial i ∧ IsA301893 (p * primorial i)}.Finite := by
    rcases hpart1 with ⟨c₀, hc₀, I₀, _, hexcl⟩
    set Y₁ : ℝ := max ((2 : ℝ) ^ (50 : ℕ)) ((20 / c₀) ^ 2 + 1)
    set I₁ : ℕ := max I₀ (⌊Y₁⌋₊ + 6)
    refine (Finset.finite_toSet (range I₁)).subset fun i hi => ?_
    rcases hi with ⟨p, hpp, hpdvd, hA⟩
    rw [Finset.mem_coe, mem_range]
    by_contra hge
    have hi1 : I₁ ≤ i := not_lt.mp hge
    have hi0 : I₀ ≤ i := le_trans (le_max_left _ _) hi1
    rcases pC10 i with ⟨hP1, _, hPpf, _⟩
    have hp_mem : p ∈ firstPrimes i := by
      rw [← hPpf]; exact Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, by omega⟩
    have q18 : p.primeFactors ⊆ firstPrimes i := by
      rw [hpp.primeFactors, Finset.singleton_subset_iff]; exact hp_mem
    set y : ℝ := (Nat.nth Nat.Prime (i - 1) : ℝ)
    have hyY : Y₁ ≤ y := by
      have h1 := pC2 (i - 1)
      have h2 : ⌊Y₁⌋₊ + 6 ≤ i := le_trans (le_max_right _ _) hi1
      exact le_trans (Nat.lt_floor_add_one Y₁).le
        (by dsimp only [y]; exact_mod_cast (by omega : ⌊Y₁⌋₊ + 1 ≤ Nat.nth Nat.Prime (i - 1)))
    have w7 : (2 : ℝ) ^ (50 : ℕ) ≤ y := le_trans (le_max_left _ _) hyY
    have q17 : (20 / c₀) ^ 2 < y := by
      have hm : (20 / c₀) ^ 2 + 1 ≤ Y₁ := le_max_right _ _; linarith
    have v7 : 0 < y := lt_of_lt_of_le (by norm_num) w7
    have hly : 1 < Real.log y := (Real.lt_log_iff_exp_lt v7).mpr (lt_trans pC22 (by linarith))
    have w3 : 0 < Real.log y := by linarith
    have hpy : (p : ℝ) ≤ y := by
      rcases mem_image.mp hp_mem with ⟨j, hj, rfl⟩
      dsimp only [y]
      exact_mod_cast pC1.monotone (by have := mem_range.mp hj; omega)
    have q2 : Real.log (p : ℝ) ≤ c₀ * y / (Real.log y) ^ 2 := by
      have hlp : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log (Nat.cast_pos.mpr hpp.pos) hpy
      refine le_trans hlp ?_
      rw [le_div_iff₀ (sq_pos_of_pos w3)]
      have hls : (Real.log y) ^ 4 ≤ 256 * y := by
        have hs := pC28 (by linarith : (1 : ℝ) ≤ y)
        have h2 := pow_le_pow_left₀ (sq_nonneg _) hs 2
        rw [mul_pow, Real.sq_sqrt v7.le] at h2
        linarith [show ((Real.log y) ^ 2) ^ 2 = (Real.log y) ^ 4 by ring]
      have _ := hls
      have q10 : Real.log y * (Real.log y) ^ 2 ≤ 20 * Real.sqrt y := by
        have h4 : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := pC27 (by linarith)
        have h8 : Real.log y ≤ (5 / 2 : ℝ) * y ^ (1 / 6 : ℝ) := by
          have ht := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2 / 5)
            (Real.rpow_pos_of_pos v7 (1 / 6 : ℝ)))
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos v7 _).ne',
            Real.log_rpow v7, show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at ht
          have q7 : Real.log (5 / 2 : ℝ) ≤ 1 := by
            have h1e : (1 : ℝ) + 1 / 8 ≤ Real.exp (1 / 8 : ℝ) := by
              have := Real.add_one_le_exp (1 / 8 : ℝ); linarith
            have h8e := pow_le_pow_left₀ (by norm_num) h1e 8
            rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num] at h8e
            have v5 : (5 / 2 : ℝ) ≤ (1 + 1 / 8) ^ (8 : ℕ) := by norm_num
            exact (Real.log_le_iff_le_exp (by norm_num)).mpr (le_trans v5 h8e)
          linarith
        have hp3 := pow_le_pow_left₀ w3.le h8 3
        have hr3 : ((5 / 2 : ℝ) * y ^ (1 / 6 : ℝ)) ^ (3 : ℕ) = (125 / 8 : ℝ) * Real.sqrt y := by
          rw [mul_pow, ← Real.rpow_natCast (y ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul v7.le,
            show (1 / 6 : ℝ) * (3 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          norm_num
        rw [hr3] at hp3
        linarith [show Real.log y * (Real.log y) ^ 2 = (Real.log y) ^ 3 by ring,
          Real.sqrt_nonneg y]
      have hsq : 20 / c₀ < Real.sqrt y := by
        rw [Real.lt_sqrt (div_nonneg (by norm_num) hc₀.le)]; exact q17
      have hc1 : 20 < c₀ * Real.sqrt y := by
        have := (div_lt_iff₀ hc₀).mp hsq; rwa [mul_comm] at this
      have hm := mul_le_mul_of_nonneg_right hc1.le (Real.sqrt_nonneg y)
      rw [mul_assoc, Real.mul_self_sqrt v7.le] at hm
      exact le_trans q10 hm
    exact hexcl i hi0 p hpp.two_le q18 q2 hA
  have v2 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      (2 : ℝ) ^ m.primeFactors.card *
          Real.exp (C₀ * Real.sqrt (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))) ≤
        (divisorCount m : ℝ) →
      ¬ IsA301893 m := by
    rcases pC30 with ⟨X_th, _, hX_th⟩
    rcases pC31 with ⟨K, hK, hthK⟩
    set L_min : ℝ := max (max (8 * K * X_th) ((100 * K) ^ 2)) ((2 : ℝ) ^ (50 : ℕ))
    set M₀ : ℕ := max 16 (⌊Real.exp L_min⌋₊ + 2)
    refine ⟨160, by norm_num, M₀, le_max_left _ _, fun m hm hdiv hA => ?_⟩
    have q11 : 16 ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : 1 ≤ m := by omega
    set L : ℝ := Real.log (m : ℝ)
    have v8 : L_min ≤ L := by
      have h1 : ⌊Real.exp L_min⌋₊ + 2 ≤ m := le_trans (le_max_right _ _) hm
      exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hm1)).mpr
        (le_trans (Nat.lt_floor_add_one _).le
          (by exact_mod_cast (by omega : ⌊Real.exp L_min⌋₊ + 1 ≤ m)))
    have z7 : 8 * K * X_th ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) v8
    have hL_th : X_th ≤ L := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 8 * K by linarith)
        (show (0 : ℝ) ≤ X_th by linarith)
      linarith
    have z6 : (100 * K) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) v8
    have hL_K : (16 * K) ^ 2 ≤ L := le_trans (by nlinarith) z6
    have _ : (100 * K) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) v8
    have hL_big : (2 : ℝ) ^ (50 : ℕ) ≤ L := le_trans (le_max_right _ _) v8
    have q4 : 0 < L := lt_of_lt_of_le (by norm_num) hL_big
    have hlL : 34 < Real.log L := by
      have hl := Real.log_le_log (by norm_num) hL_big
      rw [Real.log_pow] at hl; push_cast at hl; linarith [pC23.1]
    have w0 : 0 < Real.log L := by linarith
    set Δ : ℝ := 46 * Real.sqrt (L * Real.log L)
    rcases pC59 hK hthK hX_th hL_th hL_K hL_big with
      ⟨z, S, hz16, hz_lb, hz_ub, hSne, hSpr, hSz, hcum, hm_lb, hm_ub⟩
    have v9 : 0 < z := by linarith
    have w6 : 0 < Real.log z := Real.log_pos (by linarith)
    set γ : ℝ := Real.log 2 / Real.log z
    have hγpos : 0 < γ := div_pos (Real.log_pos one_lt_two) w6
    have hzγ : z ^ γ = 2 := by
      rw [Real.rpow_def_of_pos v9]; dsimp only [γ]
      rw [mul_div_cancel₀ _ w6.ne', Real.exp_log zero_lt_two]
    have w1 : (1 / 2 : ℝ) * Real.log L ≤ Real.log z := by
      have hsq : Real.sqrt L ≤ z := by
        have h1 : 16 * K ≤ Real.sqrt L := (Real.le_sqrt (by linarith) q4.le).mpr hL_K
        have hm' := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
        rw [Real.mul_self_sqrt q4.le] at hm'
        have hlb' := (div_le_iff₀ (by linarith : 0 < 8 * K)).mp hz_lb
        have h2 : 8 * K * Real.sqrt L ≤ 8 * K * z := by
          have := mul_nonneg (by linarith : 0 ≤ K) (Real.sqrt_nonneg L); linarith
        exact le_of_mul_le_mul_left h2 (by linarith)
      have hl := Real.log_le_log (Real.sqrt_pos.mpr q4) hsq
      rw [Real.log_sqrt q4.le] at hl; linarith
    have w9 : Real.log z ≤ 2 * Real.log L := by
      calc Real.log z ≤ Real.log (4 * L) := Real.log_le_log v9 (by linarith)
        _ = Real.log 4 + Real.log L := Real.log_mul (by norm_num) q4.ne'
        _ ≤ 2 * Real.log L := by
            have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
            linarith [pC23.2]
    have z0 : Real.log L ≤ Real.sqrt (L * Real.log L) := by
      rw [Real.le_sqrt w0.le (mul_nonneg q4.le w0.le)]
      have hs := pC28 (by linarith : (1 : ℝ) ≤ L)
      have h16 : 16 * Real.sqrt L ≤ L := by
        have h1 : (16 : ℝ) ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) q4.le).mpr
          (by linarith [show (16 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (50 : ℕ) by norm_num])
        have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
        linarith [Real.mul_self_sqrt q4.le]
      have h1 : (Real.log L) ^ 2 ≤ L := le_trans hs h16
      exact le_trans h1 (le_mul_of_one_le_right q4.le (by linarith))
    have hprod_le : (∏ p ∈ S, p) * (2 * ⌊z⌋₊ + 5) ≤ m := by
      have z1 : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤ L - Δ := by
        rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hSpr p hp).ne_zero]
        refine le_trans ?_ hm_ub
        dsimp only [smoothMean]
        refine sum_le_sum fun p hp => ?_
        have hpp := hSpr p hp
        have q5 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
        have hpγ : (p : ℝ) ^ γ ≤ 2 := by
          rw [← hzγ]; exact Real.rpow_le_rpow q5.le (hSz p hp) hγpos.le
        have hpγ1 : 1 < (p : ℝ) ^ γ := Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hγpos
        exact (le_div_iff₀ (by linarith)).mpr
          (by nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_le)])
      have z4 : Real.log ((2 * ⌊z⌋₊ + 5 : ℕ) : ℝ) ≤ Δ := by
        have h1 : ((2 * ⌊z⌋₊ + 5 : ℕ) : ℝ) ≤ 3 * z := by push_cast; linarith [Nat.floor_le v9.le]
        have h2 : Real.log ((2 * ⌊z⌋₊ + 5 : ℕ) : ℝ) ≤ 3 * Real.log L := by
          calc Real.log ((2 * ⌊z⌋₊ + 5 : ℕ) : ℝ)
              ≤ Real.log (3 * z) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * ⌊z⌋₊ + 5)) h1
            _ = Real.log 3 + Real.log z := Real.log_mul (by norm_num) v9.ne'
            _ ≤ 3 * Real.log L := by
                have hl3 : Real.log (3 : ℝ) ≤ 2 := by
                  have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4)
                  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
                    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
                    push_cast; rfl
                  linarith [pC23.2]
                linarith
        dsimp only [Δ]; linarith
      have q5 : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hSpr p hp).pos
      have q19 : Real.log (((∏ p ∈ S, p) * (2 * ⌊z⌋₊ + 5) : ℕ) : ℝ) ≤ Real.log (m : ℝ) := by
        have hf0 : ((2 * ⌊z⌋₊ + 5 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr q5.ne') hf0]
        linarith
      exact_mod_cast (Real.log_le_log_iff
        (Nat.cast_pos.mpr (Nat.mul_pos q5 (by omega))) (Nat.cast_pos.mpr hm1)).mp q19
    have hSz_fl : ∀ p ∈ S, p ≤ ⌊z⌋₊ := fun p hp => Nat.le_floor (hSz p hp)
    have hfl2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor (show (2 : ℝ) ≤ z by linarith)
    rcases pC21 hSpr hSz_fl hfl2 hprod_le with
      ⟨q, hqp, _, _, _, _, hd_w, hm_le2, hw_lt, hsm_le⟩
    set w := (∏ p ∈ S, p) * q
    have hw1 : 1 ≤ w := Nat.mul_pos (prod_pos fun p hp => (hSpr p hp).pos) hqp.pos
    have hVS : smoothVariance S γ ≤ 500 * L * Real.log L := by
      have q6 : X_th ≤ z := by
        have := (div_le_iff₀ (by linarith : 0 < 8 * K)).mp hz_lb
        exact le_of_mul_le_mul_left (show 8 * K * X_th ≤ 8 * K * z by linarith) (by linarith)
      have v3 : (100 : ℝ) ≤ z := by
        have h1 : 100 * K ≤ Real.sqrt L := (Real.le_sqrt (by linarith) q4.le).mpr z6
        have hm' := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
        rw [Real.mul_self_sqrt q4.le] at hm'
        have hlb' := (div_le_iff₀ (by linarith : 0 < 8 * K)).mp hz_lb
        have h2 : 8 * K * 100 ≤ 8 * K * z := by
          have h3 : (100 : ℝ) ≤ Real.sqrt L := by linarith
          have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 8 * K by linarith)
          have := mul_nonneg (by linarith : 0 ≤ K) (Real.sqrt_nonneg L)
          linarith
        exact le_of_mul_le_mul_left h2 (by linarith)
      have hv := pC34 hSpr v3 hSz hγpos
        (by linarith : (3 / 2 : ℝ) ≤ z ^ γ) (by linarith : z ^ γ ≤ 4)
        (by have := (hX_th z q6).2; linarith)
      have q9 : z ≤ (5 / 2 : ℝ) * L := by linarith
      have hm1' := mul_le_mul q9 w9 w6.le (by linarith)
      have hm2' := mul_le_mul_of_nonneg_left hm1' (by norm_num : (0 : ℝ) ≤ 100)
      linarith
    set δ : ℝ := Real.log (w : ℝ) - smoothMean S γ
    have z3 : L - Real.log 2 ≤ Real.log (w : ℝ) := by
      have hl := Real.log_le_log (Nat.cast_pos.mpr hm1) (by exact_mod_cast hm_le2 :
        (m : ℝ) ≤ ((2 * w : ℕ) : ℝ))
      push_cast at hl
      rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega : w ≠ 0))] at hl
      linarith
    have z2 : Real.log (w : ℝ) ≤ L :=
      Real.log_le_log (Nat.cast_pos.mpr hw1) (by exact_mod_cast hw_lt.le)
    have hδ_lb : Δ - Real.log 2 ≤ δ := by dsimp only [δ]; linarith
    have hδ_ub : δ ≤ Δ + Real.log z := by dsimp only [δ]; linarith
    have hδpos : 0 < δ := by
      have : Real.sqrt (L * Real.log L) ≥ 34 := le_trans (by linarith) z0
      dsimp only [Δ] at hδ_lb; linarith [pC23.2]
    have w2 : smoothVariance S γ ≤ δ ^ 2 / 4 := by
      have h1 : 45 * Real.sqrt (L * Real.log L) ≤ δ := by
        have : (1 : ℝ) ≤ Real.sqrt (L * Real.log L) := le_trans (by linarith) z0
        dsimp only [Δ] at hδ_lb; linarith [pC23.2]
      have h2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h1 2
      rw [mul_pow, Real.sq_sqrt (mul_pos q4 w0).le] at h2
      linarith [mul_pos q4 w0]
    have v4 := (smoothCount_rankin_tilted_chebyshev_and_convexity S hSne hSpr).2.1
      w hw1 γ δ hγpos hδpos (by dsimp only [δ]; linarith) w2
    have w5 : (1 / 2 : ℝ) * Real.exp (γ * (Real.log (w : ℝ) - 2 * δ) + smoothCumulant S γ) ≤
        (regularCount w : ℝ) := by
      have hmd : smoothMean S γ - δ = Real.log (w : ℝ) - 2 * δ := by dsimp only [δ]; ring
      rw [hmd] at v4
      exact le_trans v4 (Nat.cast_le.mpr hsm_le)
    have w8 : γ * L + smoothCumulant S γ - (S.card : ℝ) * Real.log 2 -
        150 * Real.sqrt (L / Real.log L) ≤ Real.log (regularDivisorRatio w) := by
      rw [regularDivisorRatio, Real.log_div (Nat.cast_pos.mpr (pC12 hw1)).ne'
        (Nat.cast_pos.mpr (pC11 hw1)).ne', hd_w]
      push_cast; rw [Real.log_pow]
      have hlr := Real.log_le_log (mul_pos (by norm_num) (Real.exp_pos _)) w5
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        show Real.log (1 / 2 : ℝ) = -Real.log 2 by simp] at hlr
      have q0 : γ * (L - (Real.log (w : ℝ) - 2 * δ)) + 2 * Real.log 2 ≤
          150 * Real.sqrt (L / Real.log L) := by
        have hγ_ub : γ ≤ (7 / 5 : ℝ) / Real.log L := by
          dsimp only [γ]; rw [div_le_div_iff₀ w6 w0]
          have hm1' := mul_le_mul_of_nonneg_left w1 (by norm_num : (0 : ℝ) ≤ 7 / 5)
          have hm2' := mul_le_mul_of_nonneg_right pC23.2.le w0.le
          linarith
        have q13 : L - (Real.log (w : ℝ) - 2 * δ) ≤ 98 * Real.sqrt (L * Real.log L) := by
          have : (1 : ℝ) ≤ Real.sqrt (L * Real.log L) := le_trans (by linarith) z0
          dsimp only [Δ] at hδ_ub; linarith [pC23.2]
        have q3 : 0 ≤ L - (Real.log (w : ℝ) - 2 * δ) := by linarith
        have q14 := mul_le_mul hγ_ub q13 q3 (div_nonneg (by norm_num) w0.le)
        have v1 : ((7 / 5 : ℝ) / Real.log L) * (98 * Real.sqrt (L * Real.log L)) =
            (686 / 5 : ℝ) * Real.sqrt (L / Real.log L) := by
          have hr := pC41 q4.le w0
          calc ((7 / 5 : ℝ) / Real.log L) * (98 * Real.sqrt (L * Real.log L))
              = (686 / 5 : ℝ) * (Real.sqrt (L * Real.log L) / Real.log L) := by ring
            _ = (686 / 5 : ℝ) * Real.sqrt (L / Real.log L) := by rw [hr]
        rw [v1] at q14
        have q15 : (1 : ℝ) ≤ Real.sqrt (L / Real.log L) := by
          rw [Real.le_sqrt zero_le_one (div_nonneg q4.le w0.le), one_pow, one_le_div w0]
          exact le_trans (Real.log_le_sub_one_of_pos q4) (by linarith)
        linarith [pC23.2]
      push_cast; linarith
    have v0 : Real.log (regularDivisorRatio m) ≤
        γ * L + smoothCumulant S γ - (S.card : ℝ) * Real.log 2 -
          160 * Real.sqrt (L / Real.log L) := by
      have hr := pC38 (by linarith : (2 : ℝ) ≤ z) hm1
      change Real.log (regularDivisorRatio m) ≤ γ * L + _ - _ at hr
      rw [hcum] at hr
      have hdv : 160 * Real.sqrt (L / Real.log L) ≤
          Real.log ((divisorCount m : ℝ) / (2 : ℝ) ^ m.primeFactors.card) := by
        rw [Real.le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr (pC11 hm1))
          (pow_pos zero_lt_two _)), le_div_iff₀ (pow_pos zero_lt_two _), mul_comm]
        exact hdiv
      linarith
    have z5 : 0 < Real.sqrt (L / Real.log L) := Real.sqrt_pos.mpr (div_pos q4 w0)
    have q16 := ((regularCount_support_recurrence_and_compression.1 m).mp hA).2 w hw1 hw_lt
    have z9 := Real.log_le_log (pC14 hw1) q16.le
    linarith
  exact ⟨hpart1, w4, v2⟩

/-- Unconditional disproof of Conjecture 2 of OEIS A301893 (Michael De Vlieger, Mar 28 2018): it
is false that every primorial `primorial i = A002110(i)` with `i = 0` or `2 < i` belongs to
OEIS A301893. -/
theorem not_a301893_primorial_conjecture :
    ¬ ∀ i : ℕ, i = 0 ∨ 2 < i → IsA301893 (primorial i) := by
  intro hall
  rcases primorial_ratio_stretched_exponential_deficit with ⟨_, _, I₀, hI₀, hdef⟩
  exact (hdef I₀ le_rfl).2 (hall I₀ (Or.inr (by omega)))

end OeisA301893

end
