import OMAStatements.S_oeis_a175625
import Mathlib

-- Problem: A175625. Counterexample k = 106106334883 = 2*3*113*131*1093^2 + 1: it is prime (Lucas certificate,
-- base 2), satisfies the three conditions of the sequence, and 1093^2 divides k - 1.
-- All modular powers are evaluated by reduce_mod_char.

namespace OMA.Sonnet_a175625
open OMA.S_oeis_a175625

lemma pr : Nat.Prime 106106334883 := by
  refine lucas_primality _ (2 : ZMod 106106334883) (by reduce_mod_char) fun r hr hd => ?_
  rw [show 106106334883 - 1 = 2 * 3 * 113 * 131 * 1093 * 1093 by norm_num] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with ((((h | h) | h) | h) | h) | h <;>
    (rw [Nat.prime_dvd_prime_iff_eq hr (by norm_num)] at h; subst h; reduce_mod_char; decide)

lemma term : IsTerm 106106334883 := by
  refine ⟨by norm_num, (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_, ?_⟩
  · simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; reduce_mod_char
  · rw [show (106106334883 - 1) / 2 = 53053167441 by norm_num]
    refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; reduce_mod_char
end OMA.Sonnet_a175625

open OMA.Sonnet_a175625 OMA.S_oeis_a175625 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a175625.main) := fun H => by
  have := (H _ term pr).2 1093 ⟨88818, by norm_num⟩
  norm_num at this
