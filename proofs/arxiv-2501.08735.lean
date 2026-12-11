import OMAStatements.S_arxiv_2501_08735
import Mathlib

open OMA.S_arxiv_2501_08735

private lemma card_filter_eq_add_ne {V : Type} [DecidableEq V] (s : Finset V) (c : V → Bool)
    (b : Bool) :
    (s.filter (fun u => c u = b)).card + (s.filter (fun u => c u ≠ b)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : c u = b <;> simp [h]
  · rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma biclique_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {c : V → Bool} (hd : 1 ≤ d)
    (hcol : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    {A B : Finset V} (hA : 2 * d + 1 ≤ A.card) (hB : 2 * d ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, c v = c w := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hBmono : ∀ b₁ ∈ B, ∀ b₂ ∈ B, c b₁ = c b₂ := by
    intro b₁ hb₁ b₂ hb₂
    by_contra hne
    have hsub1 : A.filter (fun a => c a ≠ c b₁) ⊆
        Finset.univ.filter (fun u => G.Adj b₁ u ∧ c u ≠ c b₁) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, (hadj a ha.1 b₁ hb₁).symm, ha.2⟩
    have hsub2 : A.filter (fun a => c a = c b₁) ⊆
        Finset.univ.filter (fun u => G.Adj b₂ u ∧ c u ≠ c b₂) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, (hadj a ha.1 b₂ hb₂).symm, by rw [ha.2]; exact hne⟩
    have hc1 := le_trans (Finset.card_le_card hsub1) (hcol b₁)
    have hc2 := le_trans (Finset.card_le_card hsub2) (hcol b₂)
    have hpart := card_filter_eq_add_ne A c (c b₁)
    omega
  obtain ⟨b₀, hb₀⟩ := hBne
  have hA_eq : ∀ a ∈ A, c a = c b₀ := by
    intro a ha
    by_contra hne
    have hsub : B ⊆ Finset.univ.filter (fun u => G.Adj a u ∧ c u ≠ c a) := by
      intro b hb
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hadj a ha b hb, by rw [hBmono b hb b₀ hb₀]; exact Ne.symm hne⟩
    have hc := le_trans (Finset.card_le_card hsub) (hcol a)
    omega
  intro v hv w hw
  have hveq : c v = c b₀ := by
    rcases Finset.mem_union.mp hv with hvA | hvB
    · exact hA_eq v hvA
    · exact hBmono v hvB b₀ hb₀
  have hweq : c w = c b₀ := by
    rcases Finset.mem_union.mp hw with hwA | hwB
    · exact hA_eq w hwA
    · exact hBmono w hwB b₀ hb₀
  rw [hveq, hweq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd ⟨_, _, hcol⟩
  constructor
  · intro r K hr hK v hv w hw
    by_contra hne
    have hsub1 : K.filter (fun u => c u ≠ c v) ⊆
        Finset.univ.filter (fun u => G.Adj v u ∧ c u ≠ c v) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      have huv : v ≠ u := fun h => hu.2 (by rw [h])
      exact ⟨Finset.mem_univ _, hK.1 hv hu.1 huv, hu.2⟩
    have hsub2 : K.filter (fun u => c u = c v) ⊆
        Finset.univ.filter (fun u => G.Adj w u ∧ c u ≠ c w) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      have huw : w ≠ u := fun h => hne (by rw [← hu.2, ← h])
      exact ⟨Finset.mem_univ _, hK.1 hw hu.1 huw, by rw [hu.2]; exact hne⟩
    have hc1 := le_trans (Finset.card_le_card hsub1) (hcol v)
    have hc2 := le_trans (Finset.card_le_card hsub2) (hcol w)
    have hpart := card_filter_eq_add_ne K c (c v)
    have hKcard : K.card = r := hK.2
    omega
  · intro r s A B _ hA hB hadj hmin hmax
    rcases le_total r s with hrs | hsr
    · rw [min_eq_left hrs] at hmin
      rw [max_eq_right hrs] at hmax
      have h := biclique_mono G hd hcol (A := B) (B := A) (by omega) (by omega)
        (fun b hb a ha => (hadj a ha b hb).symm)
      intro v hv w hw
      rw [Finset.union_comm] at h
      exact h v hv w hw
    · rw [min_eq_right hsr] at hmin
      rw [max_eq_left hsr] at hmax
      exact biclique_mono G hd hcol (A := A) (B := B) (by omega) (by omega) hadj
