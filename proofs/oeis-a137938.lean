import OMAStatements.S_oeis_a137938
import Mathlib

open OMA.S_oeis_a137938

lemma a137938_vert_im (k : Fin 30) :
    (vert 30 k).im = Real.sin (2 * Real.pi * ((k : ℕ) : ℝ) / 30) := by
  unfold vert
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / ((30 : ℕ) : ℂ)
      = ((2 * Real.pi * ((k : ℕ) : ℝ) / 30 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_im]

lemma a137938_h78 : (vert 30 8).im - (vert 30 7).im = 0 := by
  rw [a137938_vert_im, a137938_vert_im]
  have e : 2 * Real.pi * (((8 : Fin 30) : ℕ) : ℝ) / 30
      = Real.pi - 2 * Real.pi * (((7 : Fin 30) : ℕ) : ℝ) / 30 := by
    have a : ((8 : Fin 30) : ℕ) = 8 := rfl
    have b : ((7 : Fin 30) : ℕ) = 7 := rfl
    rw [a, b]
    push_cast
    ring
  rw [e, Real.sin_pi_sub, sub_self]

lemma a137938_h2223 : (vert 30 22).im - (vert 30 23).im = 0 := by
  rw [a137938_vert_im, a137938_vert_im]
  have e : 2 * Real.pi * (((22 : Fin 30) : ℕ) : ℝ) / 30
      = (Real.pi - 2 * Real.pi * (((23 : Fin 30) : ℕ) : ℝ) / 30) + 2 * Real.pi := by
    have a : ((22 : Fin 30) : ℕ) = 22 := rfl
    have b : ((23 : Fin 30) : ℕ) = 23 := rfl
    rw [a, b]
    push_cast
    ring
  rw [e, Real.sin_add_two_pi, Real.sin_pi_sub, sub_self]

lemma a137938_mem_pts (n : ℕ) (q : (Fin n × Fin n) × (Fin n × Fin n))
    (h : (q.1.1 : ℕ) < (q.1.2 : ℕ) ∧ (q.1.2 : ℕ) < (q.2.1 : ℕ) ∧
      (q.2.1 : ℕ) < (q.2.2 : ℕ)) : crossPt n q ∈ pts n := by
  classical
  unfold pts
  rw [Finset.mem_image]
  refine ⟨q, ?_, rfl⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h⟩

lemma a137938_cross (n : ℕ) (a b c d : Fin n)
    (h1 : (vert n b).im - (vert n a).im = 0)
    (h2 : (vert n c).im - (vert n d).im = 0) :
    crossPt n ((a, b), (c, d)) = vert n a := by
  have e1 : (vert n b - vert n a).im = 0 := by
    rw [Complex.sub_im]
    exact h1
  have e2 : (star (vert n c - vert n d)).im = 0 := by
    show ((starRingEnd ℂ) (vert n c - vert n d)).im = 0
    rw [Complex.conj_im, Complex.sub_im, h2, neg_zero]
  have hd : ((vert n b - vert n a) * star (vert n c - vert n d)).im = 0 := by
    rw [Complex.mul_im, e1, e2, mul_zero, zero_mul, add_zero]
  show chordMeet (vert n a) (vert n d) (vert n b) (vert n c) = vert n a
  unfold chordMeet
  rw [hd, div_zero, neg_zero, Complex.ofReal_zero, zero_mul, add_zero]

lemma a137938_card_le (n : ℕ) (p : ℂ) (s : Finset (Fin n × Fin n))
    (h : ∀ d ∈ s, OnDiag n p d) : s.card ≤ mult n p := by
  classical
  unfold mult
  refine Finset.card_le_card (fun d hd => ?_)
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h d hd⟩

lemma a137938_onDiag (n : ℕ) (a j : Fin n) (h1 : (a : ℕ) + 1 < (j : ℕ))
    (h2 : ¬ ((a : ℕ) = 0 ∧ (j : ℕ) + 1 = n)) : OnDiag n (vert n a) (a, j) := by
  refine ⟨h1, h2, ?_⟩
  show ((vert n a - vert n a) / (vert n j - vert n a)).im = 0
  rw [sub_self, zero_div, Complex.zero_im]

lemma a137938_bad (n : ℕ) (hmain : ∀ p ∈ pts n, p ≠ 0 → mult n p ≤ 7)
    (a b c d : Fin n)
    (hlt : (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < (c : ℕ) ∧ (c : ℕ) < (d : ℕ))
    (h1 : (vert n b).im - (vert n a).im = 0)
    (h2 : (vert n c).im - (vert n d).im = 0)
    (s : Finset (Fin n × Fin n)) (hs : 8 ≤ s.card)
    (hon : ∀ e ∈ s, OnDiag n (vert n a) e) : False := by
  have hmem := a137938_mem_pts n ((a, b), (c, d)) hlt
  rw [a137938_cross n a b c d h1 h2] at hmem
  have hne : vert n a ≠ 0 := by
    unfold vert
    exact Complex.exp_ne_zero _
  have h7 := hmain _ hmem hne
  have h8 := a137938_card_le n (vert n a) s hon
  omega

set_option maxRecDepth 20000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a137938.main) := by
  intro h
  have h4 := h.2.2.2 1 le_rfl
  rw [mul_one] at h4
  refine a137938_bad 30 h4 7 8 22 23 (by decide) a137938_h78 a137938_h2223
    {(7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14), (7, 15), (7, 16)}
    (by decide) ?_
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact a137938_onDiag 30 7 _ (by decide) (by decide)
