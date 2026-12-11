import OMAReductions.R_oeis_a284919_R1

-- Step oeis-a284919.R1.H1: hypothesis H1 of reduction oeis-a284919.R1
-- Credit: @Whiteoak789
-- H1 := ∀ E : ℕ, E ≤ 900 → InSeq E → 0 < E → E ≠ 6 → Nat.Coprime E 3
-- Method: if 3 ∣ E then E = 6k with 2 ≤ k ≤ 150, and an explicit table gives a prime p < E with
-- E - p and E + p prime (each primality certified by a kernel-checked trial division), so E ∉ InSeq.
-- Otherwise E is coprime to 3 directly.

namespace OMA.A284919H1

/-- Trial division primality test. -/
def isP (n : ℕ) : Bool := decide (2 ≤ n) && (List.range n).all (fun m => decide (m < 2) || n % m != 0)

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine Nat.prime_def_lt.2 ⟨h.1, fun m hmn hd => ?_⟩
  rcases h.2 m hmn with h1 | h1
  · interval_cases m
    · rw [Nat.zero_dvd] at hd
      omega
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) (by simpa using h1)

def T : List ℕ := [0, 0, 5, 5, 5, 7, 5, 5, 5, 7, 7, 5, 11, 5, 5, 7, 7, 5, 5, 13, 7, 13, 5, 11, 5, 13, 7, 5, 5, 7, 13, 5, 19, 31, 7, 13, 17, 11, 5, 5, 11, 5, 11, 19, 7, 7, 5, 11, 5, 13, 7, 43, 5, 41, 7, 17, 23, 5, 11, 5, 7, 7, 59, 5, 5, 7, 13, 19, 11, 5, 11, 5, 11, 5, 5, 7, 7, 5, 11, 13, 19, 23, 29, 11, 5, 11, 7, 19, 19, 13, 17, 23, 5, 11, 7, 7, 67, 5, 11, 7, 7, 7, 5, 41, 7, 11, 5, 11, 5, 7, 13, 7, 11, 5, 7, 29, 5, 41, 31, 5, 19, 7, 41, 5, 17, 7, 5, 11, 29, 13, 7, 43, 5, 11, 7, 13, 5, 61, 31, 5, 13, 7, 29, 5, 43, 7, 53, 5, 31, 13, 19]

theorem table : ∀ k < 151, 2 ≤ k → isP (T.getD k 0) = true ∧ T.getD k 0 < 6 * k ∧
    isP (6 * k - T.getD k 0) = true ∧ isP (6 * k + T.getD k 0) = true := by
  decide +kernel

end OMA.A284919H1

theorem OMA.solution : OMA.R_oeis_a284919_R1.H1 := by
  intro E hE hIn hpos h6
  by_cases h3 : 3 ∣ E
  · exfalso
    obtain ⟨⟨m, hm⟩, hno⟩ := hIn
    obtain ⟨k, rfl⟩ : 6 ∣ E := by omega
    obtain ⟨a, b, c, d⟩ := OMA.A284919H1.table k (by omega) (by omega)
    exact hno ⟨_, OMA.A284919H1.isP_sound _ a, b, OMA.A284919H1.isP_sound _ c,
      OMA.A284919H1.isP_sound _ d⟩
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    exact h3
