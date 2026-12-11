import OMAReductions.R_oeis_a284760_R1_H4_R2
import Mathlib

/-!
# Reflection of the odd power sum modulo `p ^ 4`

Write `T e = ∑_{0 < i < p} i ^ e` and `p = k + 5` with `k` even.  Reflecting `i ↦ p - i` and
truncating the binomial expansion of `(-i + p) ^ (k + 3)` modulo `p ^ 4` gives
`2 T (k+3) ≡ (k+3) p T (k+2) - C(k+3,2) p² T (k+1) + C(k+3,3) p³ T k (mod p⁴)`.
Now `p ∣ T e` for `0 < e < p - 1` (the sum of `x ^ e` over `ZMod p` vanishes), and the same
reflection modulo `p ^ 2` gives `2 T (k+1) ≡ (k+1) p T k ≡ 0 (mod p²)`, so the last two terms
vanish modulo `p ^ 4`.
-/

namespace OMA.A284760Refl

open Finset

theorem trunc2 (x y : ℤ) (j : ℕ) :
    y ^ 2 ∣ (x + y) ^ (j + 1) - (x ^ (j + 1) + (j + 1) * x ^ j * y) := by
  have h : y ^ 2 ∣ ∑ m ∈ range j, x ^ m * y ^ (j + 1 - m) * ((j + 1).choose m : ℤ) :=
    Finset.dvd_sum fun m hm => by
      rw [Finset.mem_range] at hm
      rw [show j + 1 - m = 2 + (j - 1 - m) by omega, pow_add]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.intro _ rfl) _) _
  convert h using 1
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
  have e1 : j + 1 - j = 1 := by omega
  rw [e1, Nat.sub_self, Nat.choose_self, Nat.choose_succ_self_right]
  push_cast
  ring

theorem trunc4 (x y : ℤ) (k : ℕ) :
    y ^ 4 ∣ (x + y) ^ (k + 3) - (x ^ (k + 3) + (k + 3) * x ^ (k + 2) * y
      + ((k + 3).choose 2 : ℤ) * x ^ (k + 1) * y ^ 2 + ((k + 3).choose 3 : ℤ) * x ^ k * y ^ 3) := by
  have h : y ^ 4 ∣ ∑ m ∈ range k, x ^ m * y ^ (k + 3 - m) * ((k + 3).choose m : ℤ) :=
    Finset.dvd_sum fun m hm => by
      rw [Finset.mem_range] at hm
      rw [show k + 3 - m = 4 + (k - 1 - m) by omega, pow_add]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.intro _ rfl) _) _
  convert h using 1
  have c1 : (k + 3).choose (k + 2) = k + 3 := Nat.choose_succ_self_right (k + 2)
  have c2 : (k + 3).choose (k + 1) = (k + 3).choose 2 := by
    have := Nat.choose_symm (show 2 ≤ k + 3 by omega)
    rwa [show k + 3 - 2 = k + 1 by omega] at this
  have c3 : (k + 3).choose k = (k + 3).choose 3 := by
    have := Nat.choose_symm (show 3 ≤ k + 3 by omega)
    rwa [show k + 3 - 3 = k by omega] at this
  have e1 : k + 3 - (k + 2) = 1 := by omega
  have e2 : k + 3 - (k + 1) = 2 := by omega
  have e3 : k + 3 - k = 3 := by omega
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, e1, e2, e3, Nat.sub_self, Nat.choose_self, c1, c2, c3]
  push_cast
  ring

theorem refl (p e : ℕ) :
    ∑ i ∈ Ico 1 p, (i : ℤ) ^ e = ∑ i ∈ Ico 1 p, (-(i : ℤ) + p) ^ e := by
  have h := Finset.sum_Ico_reflect (fun i : ℕ => (i : ℤ) ^ e) 1 (m := p) (n := p) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  rw [Nat.cast_sub hi.2.le]
  ring

theorem dvd_powsum (p : ℕ) (hp : p.Prime) (e : ℕ) (he1 : 1 ≤ e) (he : e < p - 1) :
    (p : ℤ) ∣ ∑ i ∈ Ico 1 p, (i : ℤ) ^ e := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have h1 : ∑ x : ZMod p, x ^ e = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (ZMod p) e (by rw [ZMod.card]; exact he)
  have h2 : ∑ i ∈ range p, ((i : ℕ) : ZMod p) ^ e = ∑ x : ZMod p, x ^ e := by
    refine Finset.sum_nbij' (fun i => (i : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intros; rfl
  rw [h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos] at h2
  simpa [zero_pow (show e ≠ 0 by omega)] using h2

theorem sq_dvd_powsum (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hj : Even j) (hj1 : 1 ≤ j)
    (hjp : j < p - 1) : (p : ℤ) ^ 2 ∣ ∑ i ∈ Ico 1 p, (i : ℤ) ^ (j + 1) := by
  have h : (p : ℤ) ^ 2 ∣ ∑ i ∈ Ico 1 p, ((-(i : ℤ) + p) ^ (j + 1)
      - ((-(i : ℤ)) ^ (j + 1) + (j + 1) * (-(i : ℤ)) ^ j * p)) :=
    Finset.dvd_sum fun i _ => trunc2 _ _ j
  have heq : ∑ i ∈ Ico 1 p, ((-(i : ℤ) + p) ^ (j + 1)
      - ((-(i : ℤ)) ^ (j + 1) + (j + 1) * (-(i : ℤ)) ^ j * p))
      = 2 * ∑ i ∈ Ico 1 p, (i : ℤ) ^ (j + 1)
        - ((j + 1) * p) * ∑ i ∈ Ico 1 p, (i : ℤ) ^ j := by
    have : ∀ i ∈ Ico 1 p, ((-(i : ℤ) + p) ^ (j + 1)
        - ((-(i : ℤ)) ^ (j + 1) + (j + 1) * (-(i : ℤ)) ^ j * p))
        = (-(i : ℤ) + p) ^ (j + 1) + (i : ℤ) ^ (j + 1) - ((j + 1) * p) * (i : ℤ) ^ j := by
      intro i _
      rw [hj.add_one.neg_pow, hj.neg_pow]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← refl]
    ring
  rw [heq] at h
  have h0 : (p : ℤ) ∣ ∑ i ∈ Ico 1 p, (i : ℤ) ^ j := dvd_powsum p hp j hj1 hjp
  have h3 : (p : ℤ) ^ 2 ∣ ((j + 1) * p) * ∑ i ∈ Ico 1 p, (i : ℤ) ^ j := by
    obtain ⟨t, ht⟩ := h0
    exact ⟨(j + 1) * t, by rw [ht]; ring⟩
  have h4 : (p : ℤ) ^ 2 ∣ (∑ i ∈ Ico 1 p, (i : ℤ) ^ (j + 1)) * 2 := by
    exact (dvd_add h h3).trans (dvd_of_eq (by ring))
  have hcop : IsCoprime ((p : ℤ) ^ 2) 2 := by
    have : Nat.Coprime (p ^ 2) 2 :=
      ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
    have := Nat.isCoprime_iff_coprime.mpr this
    push_cast at this
    exact this
  exact hcop.dvd_of_dvd_mul_right h4

end OMA.A284760Refl

open OMA.A284760Refl Finset in
theorem OMA.solution : OMA.R_oeis_a284760_R1_H4_R2.H1 := by
  intro p hp hp7
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ : ∃ k, p = k + 5 := ⟨p - 5, by omega⟩
  have hkev : Even k := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨t - 2, by omega⟩
  have e2 : p - 2 = k + 3 := by omega
  have e3 : p - 3 = k + 2 := by omega
  have hpz : (p : ℤ) = k + 5 := by exact_mod_cast hk
  rw [e2, e3]
  have h : (p : ℤ) ^ 4 ∣ ∑ i ∈ Ico 1 p, ((-(i : ℤ) + p) ^ (k + 3)
      - ((-(i : ℤ)) ^ (k + 3) + (k + 3) * (-(i : ℤ)) ^ (k + 2) * p
        + ((k + 3).choose 2 : ℤ) * (-(i : ℤ)) ^ (k + 1) * (p : ℤ) ^ 2
        + ((k + 3).choose 3 : ℤ) * (-(i : ℤ)) ^ k * (p : ℤ) ^ 3)) :=
    Finset.dvd_sum fun i _ => trunc4 _ _ k
  have heq : ∑ i ∈ Ico 1 p, ((-(i : ℤ) + p) ^ (k + 3)
      - ((-(i : ℤ)) ^ (k + 3) + (k + 3) * (-(i : ℤ)) ^ (k + 2) * p
        + ((k + 3).choose 2 : ℤ) * (-(i : ℤ)) ^ (k + 1) * (p : ℤ) ^ 2
        + ((k + 3).choose 3 : ℤ) * (-(i : ℤ)) ^ k * (p : ℤ) ^ 3))
      = 2 * ∑ i ∈ Ico 1 p, (i : ℤ) ^ (k + 3)
        - ((k + 3) * p) * ∑ i ∈ Ico 1 p, (i : ℤ) ^ (k + 2)
        + (((k + 3).choose 2 : ℤ) * (p : ℤ) ^ 2) * ∑ i ∈ Ico 1 p, (i : ℤ) ^ (k + 1)
        - (((k + 3).choose 3 : ℤ) * (p : ℤ) ^ 3) * ∑ i ∈ Ico 1 p, (i : ℤ) ^ k := by
    have : ∀ i ∈ Ico 1 p, ((-(i : ℤ) + p) ^ (k + 3)
        - ((-(i : ℤ)) ^ (k + 3) + (k + 3) * (-(i : ℤ)) ^ (k + 2) * p
          + ((k + 3).choose 2 : ℤ) * (-(i : ℤ)) ^ (k + 1) * (p : ℤ) ^ 2
          + ((k + 3).choose 3 : ℤ) * (-(i : ℤ)) ^ k * (p : ℤ) ^ 3))
        = (-(i : ℤ) + p) ^ (k + 3) + (i : ℤ) ^ (k + 3) - ((k + 3) * p) * (i : ℤ) ^ (k + 2)
          + (((k + 3).choose 2 : ℤ) * (p : ℤ) ^ 2) * (i : ℤ) ^ (k + 1)
          - (((k + 3).choose 3 : ℤ) * (p : ℤ) ^ 3) * (i : ℤ) ^ k := by
      intro i _
      have o3 : Odd (k + 3) := by
        rcases hkev with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      have o2 : Even (k + 2) := by
        rcases hkev with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      rw [o3.neg_pow, o2.neg_pow, hkev.add_one.neg_pow, hkev.neg_pow]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← refl]
    ring
  rw [heq] at h
  have hk1 : (p : ℤ) ^ 2 ∣ ∑ i ∈ Ico 1 p, (i : ℤ) ^ (k + 1) :=
    sq_dvd_powsum p k hp (by omega) hkev (by omega) (by omega)
  have hk0 : (p : ℤ) ∣ ∑ i ∈ Ico 1 p, (i : ℤ) ^ k := dvd_powsum p hp k (by omega) (by omega)
  have h1 : (p : ℤ) ^ 4 ∣ (((k + 3).choose 2 : ℤ) * (p : ℤ) ^ 2)
      * ∑ i ∈ Ico 1 p, (i : ℤ) ^ (k + 1) := by
    obtain ⟨t, ht⟩ := hk1
    exact ⟨((k + 3).choose 2 : ℤ) * t, by rw [ht]; ring⟩
  have h0 : (p : ℤ) ^ 4 ∣ (((k + 3).choose 3 : ℤ) * (p : ℤ) ^ 3)
      * ∑ i ∈ Ico 1 p, (i : ℤ) ^ k := by
    obtain ⟨t, ht⟩ := hk0
    exact ⟨((k + 3).choose 3 : ℤ) * t, by rw [ht]; ring⟩
  refine (dvd_add (dvd_sub h h1) h0).trans (dvd_of_eq ?_)
  rw [hpz]
  ring
