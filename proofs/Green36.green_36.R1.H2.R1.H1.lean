import OMAReductions.R_Green36_green_36_R1_H2_R1
import Mathlib

namespace MyAux
lemma up (n d : ℕ) (hd : 1 ≤ d) :
    ((n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ (2 * d + 1) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  rw [← Real.rpow_natCast]
  congr 1
  push_cast
  field_simp

lemma lo (n d : ℕ) (hd : 1 ≤ d) :
    ((n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ (2 * d - 1) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  rw [← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp
end MyAux

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  unfold OMA.R_Green36_green_36_R1_H2_R1.H1
  intro h d N hd
  obtain ⟨n, hN, hn, H, i1, i2, A, B, h1, h2, h3⟩ := h d N hd
  refine ⟨n, hN, hn, H, i1, i2, A, B, ?_, ?_, h3⟩
  · have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : d ≠ 0)).1
      (show ((Nat.card H : ℝ)) ^ d ≤ ((n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ))) ^ d by
        rw [MyAux.up n d hd]; exact_mod_cast h1)
    exact this
  · intro i
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : d ≠ 0)).1
      (show ((n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ))) ^ d ≤ (((A i).card : ℝ) * ((B i).card : ℝ)) ^ d by
        rw [MyAux.lo n d hd]; exact_mod_cast h2 i)
    exact this
