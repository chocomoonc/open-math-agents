import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H2.R1.H2.R1.H1: three finite sums (a prime reciprocal prefix, a wheel residue count, a harmonic sum).

/-!
All three parts are finite computations. Each is rewritten as a plain recursive sum `sumFrom g a n`
(the sum of g over a, a+1, ..., a+n-1), which the kernel evaluates in blocks of 1000 (`decide +kernel`);
`chain` joins the blocks.

Part 1 sums over primes. No primality test is run: `noDiv p 173` says that no d with 2 <= d <= 173 and
d < p divides p, which holds for every prime (`noDiv_of_prime`), so the sum over the primes in the
residue classes is at most the sum over the numbers passing `cand` (in fact the two are equal, but
only the inequality is needed).
-/

namespace GiugaWheelCert

open Finset

/-- g a + g (a+1) + ... + g (a+n-1), by plain recursion. -/
def sumFrom (g : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => g a + sumFrom g (a + 1) n

theorem sumFrom_eq (g : ℕ → ℕ) (a n : ℕ) : sumFrom g a n = ∑ i ∈ range n, g (a + i) := by
  induction n generalizing a with
  | zero => simp [sumFrom]
  | succ n ih =>
    rw [sumFrom, ih, Finset.sum_range_succ', Nat.add_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega

theorem sumFrom_add (g : ℕ → ℕ) (a m n : ℕ) :
    sumFrom g a (m + n) = sumFrom g a m + sumFrom g (a + m) n := by
  rw [sumFrom_eq, sumFrom_eq, sumFrom_eq, Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem chain (g : ℕ → ℕ) (a L x v : ℕ) (h1 : sumFrom g 0 a = x) (h2 : sumFrom g a L = v) :
    sumFrom g 0 (a + L) = x + v := by
  rw [sumFrom_add, Nat.zero_add, h1, h2]

theorem sumFrom_zero_eq (g : ℕ → ℕ) (n : ℕ) : sumFrom g 0 n = ∑ i ∈ range n, g i := by
  rw [sumFrom_eq]
  simp only [Nat.zero_add]

/-- No d with 2 <= d <= k and d < p divides p. -/
def noDiv (p : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (decide (p ≤ d + 1) || decide (d = 0) || decide (p % (d + 1) ≠ 0)) && noDiv p d

theorem noDiv_of_prime {p : ℕ} (hp : p.Prime) (k : ℕ) : noDiv p k = true := by
  induction k with
  | zero => rfl
  | succ d ih =>
    rw [noDiv, ih, Bool.and_true]
    by_contra hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, ne_eq, not_not] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h4 := hp.eq_one_or_self_of_dvd (d + 1) (Nat.dvd_of_mod_eq_zero h3)
    omega

def cand (p : ℕ) : Bool :=
  decide (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) && noDiv p 173

def g1 (p : ℕ) : ℕ := if cand p = true then 1000000000 / p + 1 else 0

def g2 (r : ℕ) : ℕ := if Nat.gcd r 30030 = 1 ∧ r % 3 = 2 then 1 else 0

def g3 (i : ℕ) : ℕ := 1000000000 / (i + 1) + 1

theorem cand_of {p : ℕ}
    (h : p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)) :
    cand p = true := by
  rw [cand, noDiv_of_prime h.1, Bool.and_true]
  exact decide_eq_true h.2


theorem g1_t0 : sumFrom g1 0 0 = 0 := rfl

theorem g1_c1 : sumFrom g1 0 1000 = 885565254 := by decide +kernel
theorem g1_t1 : sumFrom g1 0 1000 = 885565254 := chain g1 0 1000 0 885565254 g1_t0 g1_c1

theorem g1_c2 : sumFrom g1 1000 1000 = 46791202 := by decide +kernel
theorem g1_t2 : sumFrom g1 0 2000 = 932356456 := chain g1 1000 1000 885565254 46791202 g1_t1 g1_c2

theorem g1_c3 : sumFrom g1 2000 1000 = 27460921 := by decide +kernel
theorem g1_t3 : sumFrom g1 0 3000 = 959817377 := chain g1 2000 1000 932356456 27460921 g1_t2 g1_c3

theorem g1_c4 : sumFrom g1 3000 1000 = 16032872 := by decide +kernel
theorem g1_t4 : sumFrom g1 0 4000 = 975850249 := chain g1 3000 1000 959817377 16032872 g1_t3 g1_c4

theorem g1_c5 : sumFrom g1 4000 1000 = 13455407 := by decide +kernel
theorem g1_t5 : sumFrom g1 0 5000 = 989305656 := chain g1 4000 1000 975850249 13455407 g1_t4 g1_c5

theorem g1_c6 : sumFrom g1 5000 1000 = 10952845 := by decide +kernel
theorem g1_t6 : sumFrom g1 0 6000 = 1000258501 := chain g1 5000 1000 989305656 10952845 g1_t5 g1_c6

theorem g1_c7 : sumFrom g1 6000 1000 = 8772329 := by decide +kernel
theorem g1_t7 : sumFrom g1 0 7000 = 1009030830 := chain g1 6000 1000 1000258501 8772329 g1_t6 g1_c7

theorem g1_c8 : sumFrom g1 7000 1000 = 7479254 := by decide +kernel
theorem g1_t8 : sumFrom g1 0 8000 = 1016510084 := chain g1 7000 1000 1009030830 7479254 g1_t7 g1_c8

theorem g1_c9 : sumFrom g1 8000 1000 = 6237800 := by decide +kernel
theorem g1_t9 : sumFrom g1 0 9000 = 1022747884 := chain g1 8000 1000 1016510084 6237800 g1_t8 g1_c9

theorem g1_c10 : sumFrom g1 9000 1000 = 5590833 := by decide +kernel
theorem g1_t10 : sumFrom g1 0 10000 = 1028338717 := chain g1 9000 1000 1022747884 5590833 g1_t9 g1_c10

theorem g1_c11 : sumFrom g1 10000 1000 = 5359919 := by decide +kernel
theorem g1_t11 : sumFrom g1 0 11000 = 1033698636 := chain g1 10000 1000 1028338717 5359919 g1_t10 g1_c11

theorem g1_c12 : sumFrom g1 11000 1000 = 4600888 := by decide +kernel
theorem g1_t12 : sumFrom g1 0 12000 = 1038299524 := chain g1 11000 1000 1033698636 4600888 g1_t11 g1_c12

theorem g1_c13 : sumFrom g1 12000 1000 = 4325682 := by decide +kernel
theorem g1_t13 : sumFrom g1 0 13000 = 1042625206 := chain g1 12000 1000 1038299524 4325682 g1_t12 g1_c13

theorem g1_c14 : sumFrom g1 13000 1000 = 4074312 := by decide +kernel
theorem g1_t14 : sumFrom g1 0 14000 = 1046699518 := chain g1 13000 1000 1042625206 4074312 g1_t13 g1_c14

theorem g1_c15 : sumFrom g1 14000 1000 = 3646344 := by decide +kernel
theorem g1_t15 : sumFrom g1 0 15000 = 1050345862 := chain g1 14000 1000 1046699518 3646344 g1_t14 g1_c15

theorem g1_c16 : sumFrom g1 15000 1000 = 3359223 := by decide +kernel
theorem g1_t16 : sumFrom g1 0 16000 = 1053705085 := chain g1 15000 1000 1050345862 3359223 g1_t15 g1_c16

theorem g1_c17 : sumFrom g1 16000 1000 = 3094506 := by decide +kernel
theorem g1_t17 : sumFrom g1 0 17000 = 1056799591 := chain g1 16000 1000 1053705085 3094506 g1_t16 g1_c17

theorem g1_c18 : sumFrom g1 17000 1000 = 2685152 := by decide +kernel
theorem g1_t18 : sumFrom g1 0 18000 = 1059484743 := chain g1 17000 1000 1056799591 2685152 g1_t17 g1_c18

theorem g1_c19 : sumFrom g1 18000 1000 = 2543017 := by decide +kernel
theorem g1_t19 : sumFrom g1 0 19000 = 1062027760 := chain g1 18000 1000 1059484743 2543017 g1_t18 g1_c19

theorem g1_c20 : sumFrom g1 19000 1000 = 2664689 := by decide +kernel
theorem g1_t20 : sumFrom g1 0 20000 = 1064692449 := chain g1 19000 1000 1062027760 2664689 g1_t19 g1_c20

theorem g1_c21 : sumFrom g1 20000 1000 = 2389769 := by decide +kernel
theorem g1_t21 : sumFrom g1 0 21000 = 1067082218 := chain g1 20000 1000 1064692449 2389769 g1_t20 g1_c21

theorem g1_c22 : sumFrom g1 21000 1000 = 2373662 := by decide +kernel
theorem g1_t22 : sumFrom g1 0 22000 = 1069455880 := chain g1 21000 1000 1067082218 2373662 g1_t21 g1_c22

theorem g1_c23 : sumFrom g1 22000 1000 = 2488137 := by decide +kernel
theorem g1_t23 : sumFrom g1 0 23000 = 1071944017 := chain g1 22000 1000 1069455880 2488137 g1_t22 g1_c23

theorem g1_c24 : sumFrom g1 23000 1000 = 2215133 := by decide +kernel
theorem g1_t24 : sumFrom g1 0 24000 = 1074159150 := chain g1 23000 1000 1071944017 2215133 g1_t23 g1_c24

theorem g1_c25 : sumFrom g1 24000 1000 = 1838045 := by decide +kernel
theorem g1_t25 : sumFrom g1 0 25000 = 1075997195 := chain g1 24000 1000 1074159150 1838045 g1_t24 g1_c25

theorem g1_c26 : sumFrom g1 25000 1000 = 1843578 := by decide +kernel
theorem g1_t26 : sumFrom g1 0 26000 = 1077840773 := chain g1 25000 1000 1075997195 1843578 g1_t25 g1_c26

theorem g1_c27 : sumFrom g1 26000 1000 = 2223377 := by decide +kernel
theorem g1_t27 : sumFrom g1 0 27000 = 1080064150 := chain g1 26000 1000 1077840773 2223377 g1_t26 g1_c27

theorem g1_c28 : sumFrom g1 27000 1000 = 1670000 := by decide +kernel
theorem g1_t28 : sumFrom g1 0 28000 = 1081734150 := chain g1 27000 1000 1080064150 1670000 g1_t27 g1_c28

theorem g1_c29 : sumFrom g1 28000 1000 = 1579748 := by decide +kernel
theorem g1_t29 : sumFrom g1 0 29000 = 1083313898 := chain g1 28000 1000 1081734150 1579748 g1_t28 g1_c29

theorem g1_c30 : sumFrom g1 29000 1030 = 1661951 := by decide +kernel
theorem g1_t30 : sumFrom g1 0 30030 = 1084975849 := chain g1 29000 1030 1083313898 1661951 g1_t29 g1_c30

theorem g2_t0 : sumFrom g2 0 0 = 0 := rfl

theorem g2_c1 : sumFrom g2 0 1000 = 96 := by decide +kernel
theorem g2_t1 : sumFrom g2 0 1000 = 96 := chain g2 0 1000 0 96 g2_t0 g2_c1

theorem g2_c2 : sumFrom g2 1000 1000 = 96 := by decide +kernel
theorem g2_t2 : sumFrom g2 0 2000 = 192 := chain g2 1000 1000 96 96 g2_t1 g2_c2

theorem g2_c3 : sumFrom g2 2000 1000 = 98 := by decide +kernel
theorem g2_t3 : sumFrom g2 0 3000 = 290 := chain g2 2000 1000 192 98 g2_t2 g2_c3

theorem g2_c4 : sumFrom g2 3000 1000 = 93 := by decide +kernel
theorem g2_t4 : sumFrom g2 0 4000 = 383 := chain g2 3000 1000 290 93 g2_t3 g2_c4

theorem g2_c5 : sumFrom g2 4000 1000 = 96 := by decide +kernel
theorem g2_t5 : sumFrom g2 0 5000 = 479 := chain g2 4000 1000 383 96 g2_t4 g2_c5

theorem g2_c6 : sumFrom g2 5000 1000 = 97 := by decide +kernel
theorem g2_t6 : sumFrom g2 0 6000 = 576 := chain g2 5000 1000 479 97 g2_t5 g2_c6

theorem g2_c7 : sumFrom g2 6000 1000 = 95 := by decide +kernel
theorem g2_t7 : sumFrom g2 0 7000 = 671 := chain g2 6000 1000 576 95 g2_t6 g2_c7

theorem g2_c8 : sumFrom g2 7000 1000 = 96 := by decide +kernel
theorem g2_t8 : sumFrom g2 0 8000 = 767 := chain g2 7000 1000 671 96 g2_t7 g2_c8

theorem g2_c9 : sumFrom g2 8000 1000 = 95 := by decide +kernel
theorem g2_t9 : sumFrom g2 0 9000 = 862 := chain g2 8000 1000 767 95 g2_t8 g2_c9

theorem g2_c10 : sumFrom g2 9000 1000 = 96 := by decide +kernel
theorem g2_t10 : sumFrom g2 0 10000 = 958 := chain g2 9000 1000 862 96 g2_t9 g2_c10

theorem g2_c11 : sumFrom g2 10000 1000 = 98 := by decide +kernel
theorem g2_t11 : sumFrom g2 0 11000 = 1056 := chain g2 10000 1000 958 98 g2_t10 g2_c11

theorem g2_c12 : sumFrom g2 11000 1000 = 95 := by decide +kernel
theorem g2_t12 : sumFrom g2 0 12000 = 1151 := chain g2 11000 1000 1056 95 g2_t11 g2_c12

theorem g2_c13 : sumFrom g2 12000 1000 = 95 := by decide +kernel
theorem g2_t13 : sumFrom g2 0 13000 = 1246 := chain g2 12000 1000 1151 95 g2_t12 g2_c13

theorem g2_c14 : sumFrom g2 13000 1000 = 97 := by decide +kernel
theorem g2_t14 : sumFrom g2 0 14000 = 1343 := chain g2 13000 1000 1246 97 g2_t13 g2_c14

theorem g2_c15 : sumFrom g2 14000 1000 = 96 := by decide +kernel
theorem g2_t15 : sumFrom g2 0 15000 = 1439 := chain g2 14000 1000 1343 96 g2_t14 g2_c15

theorem g2_c16 : sumFrom g2 15000 1000 = 94 := by decide +kernel
theorem g2_t16 : sumFrom g2 0 16000 = 1533 := chain g2 15000 1000 1439 94 g2_t15 g2_c16

theorem g2_c17 : sumFrom g2 16000 1000 = 96 := by decide +kernel
theorem g2_t17 : sumFrom g2 0 17000 = 1629 := chain g2 16000 1000 1533 96 g2_t16 g2_c17

theorem g2_c18 : sumFrom g2 17000 1000 = 98 := by decide +kernel
theorem g2_t18 : sumFrom g2 0 18000 = 1727 := chain g2 17000 1000 1629 98 g2_t17 g2_c18

theorem g2_c19 : sumFrom g2 18000 1000 = 94 := by decide +kernel
theorem g2_t19 : sumFrom g2 0 19000 = 1821 := chain g2 18000 1000 1727 94 g2_t18 g2_c19

theorem g2_c20 : sumFrom g2 19000 1000 = 98 := by decide +kernel
theorem g2_t20 : sumFrom g2 0 20000 = 1919 := chain g2 19000 1000 1821 98 g2_t19 g2_c20

theorem g2_c21 : sumFrom g2 20000 1000 = 93 := by decide +kernel
theorem g2_t21 : sumFrom g2 0 21000 = 2012 := chain g2 20000 1000 1919 93 g2_t20 g2_c21

theorem g2_c22 : sumFrom g2 21000 1000 = 97 := by decide +kernel
theorem g2_t22 : sumFrom g2 0 22000 = 2109 := chain g2 21000 1000 2012 97 g2_t21 g2_c22

theorem g2_c23 : sumFrom g2 22000 1000 = 95 := by decide +kernel
theorem g2_t23 : sumFrom g2 0 23000 = 2204 := chain g2 22000 1000 2109 95 g2_t22 g2_c23

theorem g2_c24 : sumFrom g2 23000 1000 = 99 := by decide +kernel
theorem g2_t24 : sumFrom g2 0 24000 = 2303 := chain g2 23000 1000 2204 99 g2_t23 g2_c24

theorem g2_c25 : sumFrom g2 24000 1000 = 93 := by decide +kernel
theorem g2_t25 : sumFrom g2 0 25000 = 2396 := chain g2 24000 1000 2303 93 g2_t24 g2_c25

theorem g2_c26 : sumFrom g2 25000 1000 = 97 := by decide +kernel
theorem g2_t26 : sumFrom g2 0 26000 = 2493 := chain g2 25000 1000 2396 97 g2_t25 g2_c26

theorem g2_c27 : sumFrom g2 26000 1000 = 98 := by decide +kernel
theorem g2_t27 : sumFrom g2 0 27000 = 2591 := chain g2 26000 1000 2493 98 g2_t26 g2_c27

theorem g2_c28 : sumFrom g2 27000 1000 = 94 := by decide +kernel
theorem g2_t28 : sumFrom g2 0 28000 = 2685 := chain g2 27000 1000 2591 94 g2_t27 g2_c28

theorem g2_c29 : sumFrom g2 28000 1000 = 98 := by decide +kernel
theorem g2_t29 : sumFrom g2 0 29000 = 2783 := chain g2 28000 1000 2685 98 g2_t28 g2_c29

theorem g2_c30 : sumFrom g2 29000 1030 = 97 := by decide +kernel
theorem g2_t30 : sumFrom g2 0 30030 = 2880 := chain g2 29000 1030 2783 97 g2_t29 g2_c30

theorem g3_t0 : sumFrom g3 0 0 = 0 := rfl

theorem g3_c1 : sumFrom g3 0 1000 = 7485471391 := by decide +kernel
theorem g3_t1 : sumFrom g3 0 1000 = 7485471391 := chain g3 0 1000 0 7485471391 g3_t0 g3_c1

theorem g3_c2 : sumFrom g3 1000 1000 = 692897750 := by decide +kernel
theorem g3_t2 : sumFrom g3 0 2000 = 8178369141 := chain g3 1000 1000 7485471391 692897750 g3_t1 g3_c2

theorem g3_c3 : sumFrom g3 2000 800 = 336401229 := by decide +kernel
theorem g3_t3 : sumFrom g3 0 2800 = 8514770370 := chain g3 2000 800 8178369141 336401229 g3_t2 g3_c3

theorem part1 : (∑ p ∈ (Finset.range 30030).filter (fun p =>
      p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)),
      (1000000000 / p + 1)) ≤ (1085000000 : ℕ) := by
  have h : (∑ p ∈ (Finset.range 30030).filter (fun p =>
      p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)),
      (1000000000 / p + 1)) ≤ sumFrom g1 0 30030 := by
    rw [sumFrom_zero_eq, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)
    · rw [if_pos hp, g1, if_pos (cand_of hp)]
    · rw [if_neg hp]
      exact Nat.zero_le _
  rw [g1_t30] at h
  omega

theorem part2 : ((Finset.range 30030).filter (fun r => Nat.Coprime r 30030 ∧ r % 3 = 2)).card ≤ 2880 := by
  have h : ((Finset.range 30030).filter (fun r => Nat.Coprime r 30030 ∧ r % 3 = 2)).card
      ≤ sumFrom g2 0 30030 := by
    rw [sumFrom_zero_eq, Finset.card_filter]
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : Nat.Coprime r 30030 ∧ r % 3 = 2
    · rw [if_pos hr, g2, if_pos hr]
    · rw [if_neg hr]
      exact Nat.zero_le _
  rw [g2_t30] at h
  omega

theorem part3 : (∑ i ∈ Finset.range 2800, (1000000000 / (i + 1) + 1)) ≤ (8515000000 : ℕ) := by
  have h : (∑ i ∈ Finset.range 2800, (1000000000 / (i + 1) + 1)) = sumFrom g3 0 2800 := by
    rw [sumFrom_zero_eq]
    rfl
  rw [h, g3_t3]
  omega

end GiugaWheelCert

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1_H2_R1.H1 :=
  ⟨GiugaWheelCert.part1, GiugaWheelCert.part2, GiugaWheelCert.part3⟩
