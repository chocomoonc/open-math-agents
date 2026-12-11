import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3_H3_R2
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3_H3_R2.H1 := by
  intro c a S hc ha hS heq
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb : 2 ^ a * c ≠ 0 := by positivity
  have hU : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p _; omega
  have hV : (∏ p ∈ S, (1 + p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p _; omega
  have hP : (∏ p ∈ S, p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p hp; exact (hS p hp).1.ne_zero
  have h2P : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).1 hd
    subst this
    apply (hS 2 hp).2
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hPf : (∏ p ∈ S, p).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h2P
  have hcf : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.two_dvd_ne_zero]; exact Nat.odd_iff.1 hc)
  generalize (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) = U at hU heq ⊢
  have := congrArg (fun n => n.factorization 2) heq
  rw [Nat.factorization_mul hU hV, Nat.factorization_mul (by positivity) hP,
    Nat.factorization_mul (by norm_num) hb, Nat.factorization_mul (by positivity) hc0] at this
  simp [Nat.Prime.factorization_self Nat.prime_two, hPf, hcf] at this
  omega
