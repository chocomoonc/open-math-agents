import OMAStatements.S_arxiv_2103_06930

open scoped TensorProduct

lemma OMA.classOf_pow {G : Type*} [Group G] (g : G) (n : ℕ) :
    OMA.S_arxiv_2103_06930.classOf (g ^ n) = (n : ℚ) • OMA.S_arxiv_2103_06930.classOf g := by
  unfold OMA.S_arxiv_2103_06930.classOf
  rw [map_pow, ofMul_pow, TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℚ]

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (by intro x hx; exact hx.1))
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨n, hn, -, hU⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := U)) k
    have hmem : OMA.S_arxiv_2103_06930.classOf (k ^ n) ∈
        Submodule.span ℚ (OMA.S_arxiv_2103_06930.classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨k ^ n, ⟨K.pow_mem hk n, hU⟩, rfl⟩
    rw [OMA.classOf_pow] at hmem
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have := Submodule.smul_mem _ ((n : ℚ)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ hn', one_smul] at this
