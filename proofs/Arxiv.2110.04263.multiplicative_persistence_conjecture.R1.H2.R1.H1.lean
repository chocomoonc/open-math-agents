import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1

open Arxiv.«2110.04263»

namespace OMA.MPH1

theorem dp_small (x : ℕ) (hx : x < 10) : digitProduct x = x := by
  rcases x with _ | x
  · rfl
  · rw [digitProduct, Nat.digits_of_lt 10 (x + 1) (by omega) hx]
    simp

theorem iter_small (x : ℕ) (hx : x < 10) (k : ℕ) : digitProduct^[k] x = x :=
  Function.iterate_fixed (dp_small x hx) k

theorem dp_ten (j : ℕ) : digitProduct (10 * j) = 0 := by
  rcases j with _ | j
  · rfl
  · obtain ⟨t, ht⟩ : ∃ t, 10 * (j + 1) = t + 1 := ⟨10 * (j + 1) - 1, by omega⟩
    rw [ht, digitProduct, ← ht, Nat.digits_def' (by norm_num) (by omega)]
    simp

theorem dp_five (n : ℕ) (h5 : n % 10 = 5) (h10 : 10 ≤ n) :
    digitProduct n = 5 * digitProduct (n / 10) := by
  obtain ⟨t, ht⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, n / 10 = s + 1 := ⟨n / 10 - 1, by omega⟩
  rw [hs, digitProduct, ← hs, ht, digitProduct, ← ht, Nat.digits_def' (by norm_num) (by omega),
    List.prod_cons, h5]

end OMA.MPH1

theorem OMA.solution : OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1.H1 := by
  intro h b c d
  set n := 3 ^ b * 5 ^ (c + 1) * 7 ^ d with hn
  have hodd : n % 2 = 1 := by
    have : Odd n := by
      rw [hn]
      exact ((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
    exact Nat.odd_iff.mp this
  have h5 : 5 ∣ n := by
    rw [hn]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) _) _
  have hmod : n % 10 = 5 := by omega
  rcases Nat.lt_or_ge n 10 with hlt | hge
  · rw [OMA.MPH1.iter_small n hlt]; exact hlt
  · have hbcd : 1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d := by
      by_contra hc
      push Not at hc
      have : n = 5 := by
        rw [hn]
        obtain ⟨rfl, rfl, rfl⟩ : b = 0 ∧ c = 0 ∧ d = 0 := ⟨by omega, by omega, by omega⟩
        rfl
      omega
    rw [show 10 = 9 + 1 from rfl, Function.iterate_succ_apply, OMA.MPH1.dp_five n hmod hge]
    rcases Nat.even_or_odd (digitProduct (n / 10)) with ⟨j, hj⟩ | hj
    · rw [hj, show 5 * (j + j) = 10 * j by ring, show 9 = 8 + 1 from rfl,
        Function.iterate_succ_apply, OMA.MPH1.dp_ten, OMA.MPH1.iter_small 0 (by norm_num)]
      norm_num
    · exact h b c d hbcd hj
