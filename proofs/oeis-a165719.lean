import OMAStatements.S_oeis_a165719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a165719.main := by
  have key (k : ℕ) (hk : 1 ≤ k) : 8 ∣ k * (k + 9) ↔ ∃ m, 1 ≤ m ∧ (k = 8 * m - 1 ∨ k = 8 * m) := by
    have : 8 ∣ k * (k + 9) ↔ k % 8 = 0 ∨ k % 8 = 7 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod]
      have := Nat.mod_lt k (by norm_num : 0 < 8)
      interval_cases k % 8 <;> simp
    rw [this]
    constructor
    · rintro (h | h)
      · exact ⟨k / 8, by omega, Or.inr (by omega)⟩
      · exact ⟨k / 8 + 1, by omega, Or.inl (by omega)⟩
    · rintro ⟨m, hm, h | h⟩ <;> omega
  refine ⟨key, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨k, hk, hkv⟩, hv⟩
    obtain ⟨m, hm, rfl | rfl⟩ := (key k hk).1 ⟨v, hkv⟩
    · obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
      rw [show 8 * (c + 1) - 1 = 8 * c + 7 by omega] at hkv
      rw [show v = (8 * c + 7) * (c + 2) by nlinarith] at hv
      rcases Nat.prime_mul_iff.1 hv with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
    · rw [show v = m * (8 * m + 9) by nlinarith] at hv ⊢
      rcases Nat.prime_mul_iff.1 hv with ⟨-, h2⟩ | ⟨-, rfl⟩
      · omega
      · norm_num
  · rintro rfl
    exact ⟨⟨8, by norm_num, by norm_num⟩, by norm_num⟩
