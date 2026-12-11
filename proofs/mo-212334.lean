import OMAStatements.S_mo_212334
import Mathlib

open OMA.S_mo_212334

-- F is the face of the closed cone cut out by H, which is nonnegative on every v c.
theorem OMA.solution : type_of% @OMA.S_mo_212334.main := by
  intro P Q C I V _ _ _ _ _ _ _ π pts v r Z Line H K Kpull E hr hpts hzero hpos hex hline hK
  dsimp only
  have hc c : v c ∈ closure (effectiveCone v) :=
    subset_closure ⟨1, fun _ => c, fun _ => 1, fun _ => zero_le_one, by simp⟩
  have hn c : 0 ≤ H (v c) := by
    by_cases h : ∃ q, ∀ p ∈ pts c, π p = q
    · rw [hzero c h]
    obtain ⟨d, b, -, hb, he⟩ := hpos c h
    rw [he]
    positivity
  have iff c : H (v c) = 0 ↔ ∃ q, ∀ p ∈ pts c, π p = q := ⟨fun he => by
    by_contra h
    obtain ⟨d, b, hd, hb, e⟩ := hpos c h
    have : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith, hzero c⟩
  have hs : closure (effectiveCone v) ⊆ {x | 0 ≤ H x} := closure_minimal (by
    rintro _ ⟨n, c, a, ha, rfl⟩
    simp only [Set.mem_ofPred_eq, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hn _))
    (isClosed_le continuous_const H.continuous_of_finiteDimensional)
  refine ⟨_, ⟨H, hs, rfl⟩, fun x hx y hy ⟨_, h⟩ => ?_,
    fun c => ⟨fun h => (iff c).1 h.2, fun h => ⟨hc c, (iff c).2 h⟩⟩, fun p ⟨i, hi, hz⟩ => ?_⟩
  · rw [map_add] at h
    have : 0 ≤ H x := hs hx
    have : 0 ≤ H y := hs hy
    exact ⟨⟨hx, by linarith⟩, hy, by linarith⟩
  · obtain ⟨c, h⟩ := hex i p hi hz
    obtain ⟨hp, hπ, hpull, he⟩ := hline i p c h
    have : (2 : ℝ) ≤ r i := by exact_mod_cast hi
    exact ⟨c, hp, hπ, ⟨hc c, hzero c ⟨π p, hπ⟩⟩, by rw [hK i p c h, hpull, he]; linarith⟩
