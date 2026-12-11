import OMAReductions.R_oeis_a054978_R1

/-!
Parity of the iterated absolute differences of lucky numbers.

Source definitions: OMAStatements.S_oeis_a054978.
Reduction: oeis-a054978.R1, credit to hafidh561.
License: Apache-2.0.
-/

open OMA.S_oeis_a054978

private theorem sieve_odd (s : ℕ) :
    ∀ k : ℕ, luckySieve s k % 2 = 1 := by
  induction s with
  | zero =>
      intro k
      change (2 * k + 1) % 2 = 1
      omega
  | succ s ih =>
      intro k
      change
        luckySieve s
          (k + k / (luckySieve s (s + 1) - 1)) % 2 = 1
      exact ih _

private theorem lucky_odd (n : ℕ) :
    lucky n % 2 = 1 := by
  exact sieve_odd n n

private theorem abs_diff_even (x y : ℕ)
    (h : x % 2 = y % 2) :
    Int.natAbs ((x : ℤ) - (y : ℤ)) % 2 = 0 := by
  rcases Int.natAbs_eq ((x : ℤ) - (y : ℤ)) with hp | hp
  · omega
  · omega

private theorem row_even (k : ℕ) :
    ∀ j : ℕ, gilbreathRow (k + 1) j % 2 = 0 := by
  induction k with
  | zero =>
      intro j
      change
        Int.natAbs
          ((lucky (j + 1) : ℤ) - (lucky j : ℤ)) % 2 = 0
      apply abs_diff_even
      exact (lucky_odd (j + 1)).trans (lucky_odd j).symm
  | succ k ih =>
      intro j
      change
        Int.natAbs
          ((gilbreathRow (k + 1) (j + 1) : ℤ) -
            (gilbreathRow (k + 1) j : ℤ)) % 2 = 0
      apply abs_diff_even
      exact (ih (j + 1)).trans (ih j).symm

theorem OMA.solution : OMA.R_oeis_a054978_R1.H2 := by
  intro n hn
  cases n with
  | zero =>
      omega
  | succ k =>
      exact row_even k 0
