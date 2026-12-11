-- Credit: @longvvy
import OMAReductions.R_arxiv_2603_17434_R3

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3.H1 := by
  intro n hn
  have hsub : OMA.S_arxiv_2603_17434.setA n ⊆ {1, n - 1} := by
    intro a ha
    simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases ha with ⟨⟨ha1, han⟩, hndvd, _⟩
    have hmul : n ∣ (a - 1) * (a + 1) := by
      have ha2 : 1 ≤ a ^ 2 := by nlinarith
      have heq : (a - 1) * (a + 1) = a ^ 2 - 1 := by
        zify [ha1, ha2]
        ring
      rwa [heq]
    rcases hn.dvd_mul.mp hmul with h1 | h2
    · have ha1' : a - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
      simp [show a = 1 by omega]
    · have ha2 : a + 1 = n := by
        rcases h2 with ⟨k, hk⟩
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this
          simp at hk
        rcases eq_or_lt_of_le hkpos with rfl | hk1
        · omega
        · have : n * 2 ≤ n * k := Nat.mul_le_mul_left n hk1
          omega
      simp [show a = n - 1 by omega]
  calc (OMA.S_arxiv_2603_17434.setA n).card
      ≤ ({1, n - 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two
    _ ≤ 3 := by decide
