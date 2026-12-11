import OMAStatements.S_arxiv_1805_00575
import Mathlib

namespace W290

theorem allPerm (n : ℕ) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ) :
    ∑ π : Equiv.Perm (Fin (n + 1)),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * OMA.S_arxiv_1805_00575.vertexTensor π B = 0 := by
  unfold OMA.S_arxiv_1805_00575.vertexTensor
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  obtain ⟨j, k, hjk, hx⟩ := Fintype.exists_ne_map_eq_of_card_lt x (by simp)
  have hdet : (Matrix.of fun i l => B i (x i) (x l)).det = 0 :=
    Matrix.det_zero_of_column_eq hjk (fun r => by simp [hx])
  rw [← Matrix.det_transpose, Matrix.det_apply'] at hdet
  simpa using hdet

theorem fixedZero (n : ℕ) (hn : 0 < n) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (htr : ∀ i, ∑ u, B i u u = 0) (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1))
    (hi : π i = i) : OMA.S_arxiv_1805_00575.vertexTensor π B = 0 := by
  unfold OMA.S_arxiv_1805_00575.vertexTensor
  rw [← (Fin.insertNthEquiv (fun _ => Fin n) i).sum_comp, Fintype.sum_prod_type]
  have hind : ∀ (u : Fin n) (y : Fin n → Fin n) (m : Fin (n + 1)), m ≠ i →
      Fin.insertNth (α := fun _ => Fin n) i u y m = Fin.insertNth (α := fun _ => Fin n) i (⟨0, hn⟩ : Fin n) y m := by
    intro u y m hm
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hm
    simp
  have hne : ∀ j : Fin n, π (i.succAbove j) ≠ i := by
    intro j h
    exact Fin.succAbove_ne i j (π.injective (h.trans hi.symm))
  have e : ∀ (u : Fin n) (y : Fin n → Fin n),
      ∏ l, B l ((Fin.insertNthEquiv (fun _ => Fin n) i) (u, y) l)
          ((Fin.insertNthEquiv (fun _ => Fin n) i) (u, y) (π l)) =
        B i u u * ∏ j : Fin n, B (i.succAbove j) (y j)
          (Fin.insertNth (α := fun _ => Fin n) i (⟨0, hn⟩ : Fin n) y (π (i.succAbove j))) := by
    intro u y
    simp only [Fin.insertNthEquiv_apply]
    rw [Fin.prod_univ_succAbove _ i, hi, Fin.insertNth_apply_same]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [Fin.insertNth_apply_succAbove, hind u y _ (hne j)]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  rw [← Finset.sum_mul, htr, zero_mul]

theorem traceZero (n : ℕ) (hn : 0 < n) (a b : Fin n) :
    ∑ u, OMA.S_arxiv_1805_00575.edgeMatrix n a b u u = 0 := by
  unfold OMA.S_arxiv_1805_00575.edgeMatrix
  rw [Finset.sum_sub_distrib]
  by_cases h : a = b
  · subst h
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [Finset.sum_ite_eq', hn']
  · simp [h]

theorem keyT (n : ℕ) (hn : 0 < n) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (htr : ∀ i, ∑ u, B i u u = 0) :
    ∑ σ : OMA.S_arxiv_1805_00575.Tangle (n + 1),
      ((Equiv.Perm.sign σ.val : ℤ) : ℝ) * OMA.S_arxiv_1805_00575.vertexTensor σ.val B = 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) => ∀ i, π i ≠ i)
    (by simp) (fun π => ((Equiv.Perm.sign π : ℤ) : ℝ) * OMA.S_arxiv_1805_00575.vertexTensor π B)]
  rw [Finset.sum_filter_of_ne, allPerm n B]
  intro π _ hne i hi
  apply hne
  rw [fixedZero n hn B htr π i hi, mul_zero]

end W290

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_00575.main := by
  intro n hn
  refine ⟨fun σ => ((Equiv.Perm.sign σ.val : ℤ) : ℝ) * (n : ℝ) ^ σ.val.cycleFactorsFinset.card,
    ?_, ?_⟩
  · intro hc
    have hrot : ∀ i, finRotate (n + 1) i ≠ i := by
      intro i h
      rw [finRotate_apply] at h
      have h2 := congrArg Fin.val h
      rw [Fin.val_add_one] at h2
      split_ifs at h2 with h3
      · rw [h3] at h2
        simp at h2
        omega
      · omega
    have := congrFun hc ⟨finRotate (n + 1), hrot⟩
    simp only [Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero, Units.ne_zero, false_or] at this
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact pow_ne_zero _ hn' this
  · intro τ
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : ∀ σ : OMA.S_arxiv_1805_00575.Tangle (n + 1),
        ((Equiv.Perm.sign σ.val : ℤ) : ℝ) * (n : ℝ) ^ σ.val.cycleFactorsFinset.card *
          OMA.S_arxiv_1805_00575.pairing n σ τ =
        ((n : ℝ) ^ (n + 1) * OMA.S_arxiv_1805_00575.vertexScale n τ) *
          ∑ a : Fin (n + 1) → Fin n, ∑ b : Fin (n + 1) → Fin n,
            OMA.S_arxiv_1805_00575.vertexTensor τ.val
              (fun i => OMA.S_arxiv_1805_00575.edgeMatrix n (a i) (b i)) *
            (((Equiv.Perm.sign σ.val : ℤ) : ℝ) * OMA.S_arxiv_1805_00575.vertexTensor σ.val
              (fun i => OMA.S_arxiv_1805_00575.edgeMatrix n (a i) (b i))) := by
      intro σ
      have hk : (n : ℝ) ^ σ.val.cycleFactorsFinset.card *
          ((n : ℝ) ^ σ.val.cycleFactorsFinset.card)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero _ hn')
      unfold OMA.S_arxiv_1805_00575.pairing OMA.S_arxiv_1805_00575.tensorPairing
        OMA.S_arxiv_1805_00575.vertexScale
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      linear_combination ((n : ℝ) ^ (n + 1) * ((n : ℝ) ^ τ.val.cycleFactorsFinset.card)⁻¹ *
        OMA.S_arxiv_1805_00575.vertexTensor τ.val
          (fun i => OMA.S_arxiv_1805_00575.edgeMatrix n (a i) (b i)) *
        ((Equiv.Perm.sign σ.val : ℤ) : ℝ) * OMA.S_arxiv_1805_00575.vertexTensor σ.val
          (fun i => OMA.S_arxiv_1805_00575.edgeMatrix n (a i) (b i))) * hk
    rw [Finset.sum_congr rfl (fun σ _ => e σ), ← Finset.mul_sum]
    rw [Finset.sum_comm]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [← Finset.mul_sum, W290.keyT n hn _ (fun i => W290.traceZero n hn _ _), mul_zero]
