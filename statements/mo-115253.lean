import Mathlib

/-!
# Prime values of shifted number-field norms

Source: https://mathoverflow.net/questions/115253 (Question 2).
Credit: @shen-sy

Question 2 asks whether shifted norm forms represent o(N / log N) primes.
The integer variables range over the full ring of integers via an integral basis.
The norm is the signed algebraic norm. Each prime is counted once.
The degree-one case is retained explicitly: over the rationals every integer
is a norm, so the shifted prime count has the order of N / log N.
-/

namespace OMA.S_mo_115253

open Filter Asymptotics

/-- Number of primes at most N that are one more than a norm of an algebraic integer. -/
noncomputable def shiftedNormPrimeCount (K : Type*) [Field K] [NumberField K]
    (N : ℕ) : ℝ := by
  classical
  let primes := (Finset.range (N + 1)).filter fun (p : ℕ) =>
    p.Prime ∧ ∃ a : NumberField.RingOfIntegers K,
      Algebra.norm ℚ (a : K) = (p : ℚ) - 1
  exact Nat.cast primes.card

/-- The norm forms in Question 2 have the stated sparsity precisely in degree at least two. -/
theorem main : ∀ (K : Type*) [Field K] [NumberField K],
    (shiftedNormPrimeCount K =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))) ↔
      1 < Module.finrank ℚ K := by
  sorry

end OMA.S_mo_115253
