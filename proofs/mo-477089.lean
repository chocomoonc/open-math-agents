import OMAStatements.S_mo_477089
import Mathlib

def OMA.lat477 (n k : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | n ∣ z.1 + k * z.2}
  add_mem' := by
    intro x y hx hy
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by simp only [Prod.fst_add, Prod.snd_add]; linarith⟩
  zero_mem' := by simp
  neg_mem' := by
    intro x hx
    obtain ⟨u, hu⟩ := hx
    exact ⟨-u, by simp only [Prod.fst_neg, Prod.snd_neg]; linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  refine ⟨⟨OMA.lat477 5 2, ?_⟩, ⟨OMA.lat477 7 2, ?_⟩⟩
  · rintro ⟨x, y⟩
    apply existsUnique_of_exists_of_unique
    · have h : (x + 2 * y) % 5 = 0 ∨ (x + 2 * y) % 5 = 1 ∨ (x + 2 * y) % 5 = 2 ∨
          (x + 2 * y) % 5 = 3 ∨ (x + 2 * y) % 5 = 4 := by omega
      rcases h with h | h | h | h | h
      · refine ⟨((x, y), (0, 0)), ?_, by simp [OMA.S_mo_477089.plus], by simp⟩
        show (5 : ℤ) ∣ x + 2 * y; omega
      · refine ⟨((x - 1, y), (1, 0)), ?_, by simp [OMA.S_mo_477089.plus], by simp⟩
        show (5 : ℤ) ∣ x - 1 + 2 * y; omega
      · refine ⟨((x, y - 1), (0, 1)), ?_, by simp [OMA.S_mo_477089.plus], by simp⟩
        show (5 : ℤ) ∣ x + 2 * (y - 1); omega
      · refine ⟨((x, y + 1), (0, -1)), ?_, by simp [OMA.S_mo_477089.plus], by simp⟩
        show (5 : ℤ) ∣ x + 2 * (y + 1); omega
      · refine ⟨((x + 1, y), (-1, 0)), ?_, by simp [OMA.S_mo_477089.plus], by simp⟩
        show (5 : ℤ) ∣ x + 1 + 2 * y; omega
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
      change (5 : ℤ) ∣ a + 2 * b at h1
      change (5 : ℤ) ∣ a' + 2 * b' at h1'
      simp only [OMA.S_mo_477089.plus, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at h2 h2'
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h3 h3'
      simp only [Prod.mk.injEq]
      omega
  · rintro ⟨x, y⟩
    apply existsUnique_of_exists_of_unique
    · have h : (x + 2 * y) % 7 = 0 ∨ (x + 2 * y) % 7 = 1 ∨ (x + 2 * y) % 7 = 2 ∨
          (x + 2 * y) % 7 = 3 ∨ (x + 2 * y) % 7 = 4 ∨ (x + 2 * y) % 7 = 5 ∨
          (x + 2 * y) % 7 = 6 := by omega
      rcases h with h | h | h | h | h | h | h
      · refine ⟨((x, y), (0, 0)), ?_, by simp [OMA.S_mo_477089.rosette], by simp⟩
        show (7 : ℤ) ∣ x + 2 * y; omega
      · refine ⟨((x - 1, y), (1, 0)), ?_, by simp [OMA.S_mo_477089.rosette], by simp⟩
        show (7 : ℤ) ∣ x - 1 + 2 * y; omega
      · refine ⟨((x, y - 1), (0, 1)), ?_, by simp [OMA.S_mo_477089.rosette], by simp⟩
        show (7 : ℤ) ∣ x + 2 * (y - 1); omega
      · refine ⟨((x - 1, y - 1), (1, 1)), ?_, by simp [OMA.S_mo_477089.rosette], by simp⟩
        show (7 : ℤ) ∣ x - 1 + 2 * (y - 1); omega
      · refine ⟨((x + 1, y + 1), (-1, -1)), ?_, by simp [OMA.S_mo_477089.rosette], by simp⟩
        show (7 : ℤ) ∣ x + 1 + 2 * (y + 1); omega
      · refine ⟨((x, y + 1), (0, -1)), ?_, by simp [OMA.S_mo_477089.rosette], by simp⟩
        show (7 : ℤ) ∣ x + 2 * (y + 1); omega
      · refine ⟨((x + 1, y), (-1, 0)), ?_, by simp [OMA.S_mo_477089.rosette], by simp⟩
        show (7 : ℤ) ∣ x + 1 + 2 * y; omega
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
      change (7 : ℤ) ∣ a + 2 * b at h1
      change (7 : ℤ) ∣ a' + 2 * b' at h1'
      simp only [OMA.S_mo_477089.rosette, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at h2 h2'
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h3 h3'
      simp only [Prod.mk.injEq]
      omega
