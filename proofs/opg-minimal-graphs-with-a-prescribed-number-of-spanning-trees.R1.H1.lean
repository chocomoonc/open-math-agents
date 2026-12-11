import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

-- Step H1 of reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1
-- Proves subadditivity alpha(d * q) <= alpha(d) + alpha(q) for d, q >= 3 by showing
-- alpha(n) is realized for all n >= 3 (via cycle graphs C_n) and joining optimal
-- graphs for d and q by a single bridge edge on Fin (k_1 + k_2).

section Proof

open Classical
open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private def spanningTrees {V : Type*} (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}

private lemma fromEdgeSet_edgeSet_of_subset {V : Type*} {G : SimpleGraph V} {T : Set (Sym2 V)}
    (hsub : T ⊆ G.edgeSet) : (SimpleGraph.fromEdgeSet T).edgeSet = T := by
  ext z
  induction z using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
    exact ⟨fun h => h.1, fun hT => ⟨hT, G.ne_of_adj (G.mem_edgeSet.mp (hsub hT))⟩⟩

private lemma spanningTrees_ncard_comap {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) (e : V ≃ W) :
    (spanningTrees (G.comap e)).ncard = (spanningTrees G).ncard := by
  let se : Sym2 V ≃ Sym2 W :=
    { toFun := Sym2.map e
      invFun := Sym2.map e.symm
      left_inv := fun z => by simp [Sym2.map_map]
      right_inv := fun z => by simp [Sym2.map_map] }
  have hmem_edge : ∀ z : Sym2 V, z ∈ (G.comap e).edgeSet ↔ se z ∈ G.edgeSet := by
    intro z
    induction z using Sym2.ind with
    | _ a b => simp [se]
  have hiso_tree : ∀ T : Set (Sym2 V),
      (SimpleGraph.fromEdgeSet T).IsTree ↔ (SimpleGraph.fromEdgeSet (se '' T)).IsTree := by
    intro T
    let giso : SimpleGraph.fromEdgeSet T ≃g SimpleGraph.fromEdgeSet (se '' T) :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.fromEdgeSet_adj, e.injective.ne_iff]
          have hmem : s(e a, e b) ∈ se '' T ↔ s(a, b) ∈ T := by
            change se s(a, b) ∈ se '' T ↔ s(a, b) ∈ T
            exact se.injective.mem_set_image
          rw [hmem] }
    exact giso.isTree_iff
  have hmap_mem : ∀ T : Set (Sym2 V), T ∈ spanningTrees (G.comap e) ↔ se '' T ∈ spanningTrees G := by
    intro T
    dsimp only [spanningTrees]
    change (T ⊆ (G.comap e).edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree) ↔
      (se '' T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (se '' T)).IsTree)
    rw [hiso_tree T]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro hsub _ ⟨z, hzT, rfl⟩
      exact (hmem_edge z).mp (hsub hzT)
    · intro hsub z hzT
      exact (hmem_edge z).mpr (hsub ⟨z, hzT, rfl⟩)
  have himg_symm : ∀ S : Set (Sym2 W), se '' (se.symm '' S) = S := by
    intro S
    ext z
    simp
  have hsymm_img : ∀ S : Set (Sym2 V), se.symm '' (se '' S) = S := by
    intro S
    ext z
    simp
  let eqv : spanningTrees (G.comap e) ≃ spanningTrees G :=
    { toFun := fun T => ⟨se '' T.1, (hmap_mem T.1).mp T.2⟩
      invFun := fun U => ⟨se.symm '' U.1, by
        apply (hmap_mem _).mpr
        rw [himg_symm U.1]
        exact U.2⟩
      left_inv := fun T => Subtype.ext (hsymm_img T.1)
      right_inv := fun U => Subtype.ext (himg_symm U.1) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr eqv

/-! ### Part 1: Every `n >= 3` is realized by `cycleGraph n` -/

private lemma numSpanningTrees_cycleGraph (m : ℕ) :
    numSpanningTrees (SimpleGraph.cycleGraph (m + 3)) = m + 3 := by
  let C := SimpleGraph.cycleGraph (m + 3)
  have hdeg : ∀ v : Fin (m + 3), C.degree v = 2 :=
    fun v => SimpleGraph.cycleGraph_degree_three_le (n := m) (v := v)
  have hcard_finset : C.edgeFinset.card = m + 3 := by
    have hsum := C.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hcard_set : C.edgeSet.ncard = m + 3 := by
    rw [Set.ncard_eq_toFinset_card' C.edgeSet]
    have hfs : C.edgeSet.toFinset = C.edgeFinset := by
      ext z
      simp
    rw [hfs]
    exact hcard_finset
  have hdel_tree : ∀ e ∈ C.edgeSet, C.edgeSet \ {e} ∈ spanningTrees C := by
    intro e he
    refine ⟨Set.sdiff_subset, ?_⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have hedge_eq : (SimpleGraph.fromEdgeSet (C.edgeSet \ {e})).edgeSet = C.edgeSet \ {e} :=
      fromEdgeSet_edgeSet_of_subset Set.sdiff_subset
    refine ⟨?_, ?_⟩
    · induction e using Sym2.ind with
      | _ u v =>
        have hadj : C.Adj u v := C.mem_edgeSet.mp he
        rw [SimpleGraph.cycleGraph_adj] at hadj
        have hex_r : ∃ r : Fin (m + 3), s(u, v) = s(r, r + 1) := by
          rcases hadj with h1 | h2
          · refine ⟨v, ?_⟩
            have hu : u = v + 1 := eq_add_of_sub_eq' h1
            rw [hu, Sym2.eq_swap]
          · refine ⟨u, ?_⟩
            have hv : v = u + 1 := eq_add_of_sub_eq' h2
            rw [hv]
        obtain ⟨r, he_eq⟩ := hex_r
        rw [he_eq]
        let g : Fin (m + 3) ≃ Fin (m + 3) := Equiv.addLeft (r + 1)
        have hstep : ∀ (i j : Fin (m + 3)), i.val + 1 = j.val →
            (SimpleGraph.fromEdgeSet (C.edgeSet \ {s(r, r + 1)})).Adj (g i) (g j) := by
          intro i j hij
          have hj_eq_i1 : j = i + 1 := by
            apply Fin.ext
            change j.val = (i.val + 1 % (m + 3)) % (m + 3)
            rw [Nat.mod_eq_of_lt (by omega : 1 < m + 3), hij, Nat.mod_eq_of_lt j.isLt]
          have hsub1 : g j - g i = 1 := by
            change ((r + 1) + j) - ((r + 1) + i) = 1
            rw [hj_eq_i1]
            abel
          have hCadj : C.Adj (g i) (g j) := by
            rw [SimpleGraph.cycleGraph_adj]
            exact Or.inr hsub1
          have hne_edge : s(g i, g j) ≠ s(r, r + 1) := by
            intro hsym
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨hgi, hgj⟩ | ⟨hgi, hgj⟩
            · change (r + 1) + j = r + 1 at hgj
              have hj0 : j = 0 := add_left_cancel (hgj.trans (add_zero (r + 1)).symm)
              have hjv : j.val = 0 := congrArg Fin.val hj0
              omega
            · change (r + 1) + i = r + 1 at hgi
              change (r + 1) + j = r at hgj
              have hi0 : i = 0 := add_left_cancel (hgi.trans (add_zero (r + 1)).symm)
              have hiv : i.val = 0 := congrArg Fin.val hi0
              have hjv : j.val = 1 := by omega
              have hj1 : j = 1 := by
                apply Fin.ext
                change j.val = 1 % (m + 3)
                rw [hjv, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
              rw [hj1] at hgj
              have h20 : (2 : Fin (m + 3)) = 0 := by
                have hrr : r + (2 : Fin (m + 3)) = r + 0 := by
                  calc r + (2 : Fin (m + 3)) = (r + 1) + 1 := by abel
                    _ = r := hgj
                    _ = r + 0 := (add_zero r).symm
                exact add_left_cancel hrr
              have h2v : (2 : Fin (m + 3)).val = 0 := congrArg Fin.val h20
              have h2mod : (2 : Fin (m + 3)).val = 2 := by
                change 2 % (m + 3) = 2
                exact Nat.mod_eq_of_lt (by omega : 2 < m + 3)
              omega
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨⟨C.mem_edgeSet.mpr hCadj, hne_edge⟩, C.ne_of_adj hCadj⟩
        let hom : SimpleGraph.pathGraph (m + 3) →g
            SimpleGraph.fromEdgeSet (C.edgeSet \ {s(r, r + 1)}) :=
          { toFun := g
            map_rel' := by
              intro i j hp
              rw [SimpleGraph.pathGraph_adj] at hp
              rcases hp with h | h
              · exact hstep i j h
              · exact (hstep j i h).symm }
        exact (SimpleGraph.pathGraph_connected (m + 2)).map hom g.surjective
    · rw [hedge_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hfin : C.edgeSet.Finite := Set.toFinite C.edgeSet
      have hsdiff : (C.edgeSet \ {e}).ncard + 1 = C.edgeSet.ncard := by
        have henc := Set.encard_sdiff_singleton_add_one he
        rw [← (hfin.subset Set.sdiff_subset).cast_ncard_eq, ← hfin.cast_ncard_eq] at henc
        exact_mod_cast henc
      omega
  have htree_form : ∀ T ∈ spanningTrees C, ∃ e ∈ C.edgeSet, C.edgeSet \ T = {e} ∧ T = C.edgeSet \ {e} := by
    rintro T ⟨hsub, htree⟩
    rw [SimpleGraph.isTree_iff_connected_and_card] at htree
    have hedge_eq : (SimpleGraph.fromEdgeSet T).edgeSet = T := fromEdgeSet_edgeSet_of_subset hsub
    rw [hedge_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at htree
    have hfinC : C.edgeSet.Finite := Set.toFinite C.edgeSet
    have hfinT : T.Finite := hfinC.subset hsub
    have hadd : (C.edgeSet \ T).ncard + T.ncard = C.edgeSet.ncard := by
      have henc := Set.encard_sdiff_add_encard_of_subset hsub
      rw [← (hfinC.subset Set.sdiff_subset).cast_ncard_eq, ← hfinT.cast_ncard_eq,
          ← hfinC.cast_ncard_eq] at henc
      exact_mod_cast henc
    have hdiff1 : (C.edgeSet \ T).ncard = 1 := by omega
    obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hdiff1
    have heC : e ∈ C.edgeSet := by
      have hmem : e ∈ C.edgeSet \ T := by rw [he_eq]; exact Set.mem_singleton e
      exact hmem.1
    have hTeq : T = C.edgeSet \ {e} := by
      ext z
      rw [← he_eq]
      simp only [Set.mem_sdiff]
      exact ⟨fun hz => ⟨hsub hz, fun h => h.2 hz⟩, fun hz => Classical.not_not.mp (not_and.mp hz.2 hz.1)⟩
    exact ⟨e, heC, he_eq, hTeq⟩
  let bij : C.edgeSet ≃ spanningTrees C :=
    { toFun := fun e => ⟨C.edgeSet \ {e.1}, hdel_tree e.1 e.2⟩
      invFun := fun T =>
        ⟨Classical.choose (htree_form T.1 T.2),
         (Classical.choose_spec (htree_form T.1 T.2)).1⟩
      left_inv := fun e => by
        apply Subtype.ext
        have hspec := (Classical.choose_spec (htree_form (C.edgeSet \ {e.1}) (hdel_tree e.1 e.2))).2.1
        have hself : C.edgeSet \ (C.edgeSet \ {e.1}) = {e.1} := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun h => Classical.not_not.mp (not_and.mp h.2 h.1),
                 fun h => ⟨h ▸ e.2, fun h2 => h2.2 h⟩⟩
        exact Set.singleton_eq_singleton_iff.mp (hspec.symm.trans hself)
      right_inv := fun T => by
        apply Subtype.ext
        exact (Classical.choose_spec (htree_form T.1 T.2)).2.2.symm }
  change (spanningTrees C).ncard = m + 3
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr bij, Nat.card_coe_set_eq, hcard_set]

private lemma exists_graph_with_trees {n : ℕ} (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin (α n)), numSpanningTrees G = n := by
  have hne : {k : ℕ | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = n}.Nonempty := by
    refine ⟨n, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
    exact ⟨SimpleGraph.cycleGraph (m + 3), numSpanningTrees_cycleGraph m⟩
  exact Nat.sInf_mem hne

private lemma pos_of_numSpanningTrees_ge_three {k : ℕ} (G : SimpleGraph (Fin k))
    (h : 3 ≤ numSpanningTrees G) : 0 < k := by
  by_contra hk0
  have hk : k = 0 := by omega
  subst hk
  have hemp : spanningTrees G = ∅ := by
    ext T
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, htree⟩
    obtain ⟨v⟩ := htree.connected.nonempty
    exact Fin.elim0 v
  change 3 ≤ (spanningTrees G).ncard at h
  rw [hemp, Set.ncard_empty] at h
  omega

/-! ### Part 2: Bridge join of two graphs multiplies spanning-tree counts -/

private def bridgeJoin {k₁ k₂ : ℕ} (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
    (u₀ : Fin k₁) (v₀ : Fin k₂) : SimpleGraph (Fin k₁ ⊕ Fin k₂) where
  Adj
    | Sum.inl a, Sum.inl b => G₁.Adj a b
    | Sum.inr a, Sum.inr b => G₂.Adj a b
    | Sum.inl a, Sum.inr b => a = u₀ ∧ b = v₀
    | Sum.inr b, Sum.inl a => a = u₀ ∧ b = v₀
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact G₁.loopless.irrefl a h
    · exact G₂.loopless.irrefl a h⟩

private lemma spanningTrees_bridgeJoin {k₁ k₂ : ℕ}
    (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
    (u₀ : Fin k₁) (v₀ : Fin k₂) :
    (spanningTrees (bridgeJoin G₁ G₂ u₀ v₀)).ncard =
      (spanningTrees G₁).ncard * (spanningTrees G₂).ncard := by
  let W := Fin k₁ ⊕ Fin k₂
  let H := bridgeJoin G₁ G₂ u₀ v₀
  let emb₁ : Sym2 (Fin k₁) → Sym2 W := Sym2.map Sum.inl
  let emb₂ : Sym2 (Fin k₂) → Sym2 W := Sym2.map Sum.inr
  let e_br : Sym2 W := s(Sum.inl u₀, Sum.inr v₀)
  have hemb₁_inj : Function.Injective emb₁ := Sym2.map.injective Sum.inl_injective
  have hemb₂_inj : Function.Injective emb₂ := Sym2.map.injective Sum.inr_injective
  have hdisj12 : ∀ a b, emb₁ a ≠ emb₂ b := by
    intro a b
    induction a using Sym2.ind with
    | _ x₁ y₁ =>
      induction b using Sym2.ind with
      | _ x₂ y₂ =>
        intro heq
        dsimp only [emb₁, emb₂] at heq
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Bool.noConfusion (congrArg Sum.isLeft h)
  have hdisj1b : ∀ a, emb₁ a ≠ e_br := by
    intro a
    induction a using Sym2.ind with
    | _ x₁ y₁ =>
      intro heq
      dsimp only [emb₁, e_br] at heq
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Bool.noConfusion (congrArg Sum.isLeft h)
  have hdisj2b : ∀ b, emb₂ b ≠ e_br := by
    intro b
    induction b using Sym2.ind with
    | _ x₂ y₂ =>
      intro heq
      dsimp only [emb₂, e_br] at heq
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Bool.noConfusion (congrArg Sum.isLeft h)
  have hH_edges : H.edgeSet = (emb₁ '' G₁.edgeSet) ∪ (emb₂ '' G₂.edgeSet) ∪ {e_br} := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rcases x with a | a <;> rcases y with b | b
      · simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · intro hadj
          exact Or.inl (Or.inl ⟨s(a, b), hadj, Sym2.map_mk Sum.inl a b⟩)
        · rintro ((⟨z₁, hz₁, heq⟩ | ⟨z₂, _, heq⟩) | heq)
          · have hz := hemb₁_inj (heq.trans (Sym2.map_mk Sum.inl a b).symm)
            rw [hz] at hz₁
            exact G₁.mem_edgeSet.mp hz₁
          · exact False.elim (hdisj12 s(a, b) z₂ ((Sym2.map_mk Sum.inl a b).trans heq.symm))
          · exact False.elim (hdisj1b s(a, b) ((Sym2.map_mk Sum.inl a b).trans heq))
      · simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact Or.inr rfl
        · rintro ((⟨z₁, _, heq⟩ | ⟨z₂, _, heq⟩) | heq)
          · induction z₁ using Sym2.ind with
            | _ p q =>
              dsimp only [emb₁] at heq
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Bool.noConfusion (congrArg Sum.isLeft h)
          · induction z₂ using Sym2.ind with
            | _ p q =>
              dsimp only [emb₂] at heq
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Bool.noConfusion (congrArg Sum.isLeft h)
          · dsimp only [e_br] at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
            · exact Bool.noConfusion (congrArg Sum.isLeft h1)
      · simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact Or.inr Sym2.eq_swap
        · rintro ((⟨z₁, _, heq⟩ | ⟨z₂, _, heq⟩) | heq)
          · induction z₁ using Sym2.ind with
            | _ p q =>
              dsimp only [emb₁] at heq
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Bool.noConfusion (congrArg Sum.isLeft h)
          · induction z₂ using Sym2.ind with
            | _ p q =>
              dsimp only [emb₂] at heq
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Bool.noConfusion (congrArg Sum.isLeft h)
          · dsimp only [e_br] at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact Bool.noConfusion (congrArg Sum.isLeft h1)
            · exact ⟨Sum.inl.inj h2, Sum.inr.inj h1⟩
      · simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · intro hadj
          exact Or.inl (Or.inr ⟨s(a, b), hadj, Sym2.map_mk Sum.inr a b⟩)
        · rintro ((⟨z₁, _, heq⟩ | ⟨z₂, hz₂, heq⟩) | heq)
          · exact False.elim (hdisj12 z₁ s(a, b) (heq.trans (Sym2.map_mk Sum.inr a b).symm))
          · have hz := hemb₂_inj (heq.trans (Sym2.map_mk Sum.inr a b).symm)
            rw [hz] at hz₂
            exact G₂.mem_edgeSet.mp hz₂
          · exact False.elim (hdisj2b s(a, b) ((Sym2.map_mk Sum.inr a b).trans heq))
  -- Forward map: combine (T₁, T₂) with bridge edge e_br
  let buildT : Set (Sym2 (Fin k₁)) → Set (Sym2 (Fin k₂)) → Set (Sym2 W) :=
    fun T₁ T₂ => (emb₁ '' T₁) ∪ (emb₂ '' T₂) ∪ {e_br}
  have hpre₁ : ∀ T₁ T₂, emb₁ ⁻¹' buildT T₁ T₂ = T₁ := by
    intro T₁ T₂
    ext z
    simp only [buildT, Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨z', hz', heq⟩ | ⟨z₂, _, heq⟩) | heq)
      · rwa [← hemb₁_inj heq]
      · exact False.elim (hdisj12 z z₂ heq.symm)
      · exact False.elim (hdisj1b z heq)
    · intro hz
      exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
  have hpre₂ : ∀ T₁ T₂, emb₂ ⁻¹' buildT T₁ T₂ = T₂ := by
    intro T₁ T₂
    ext z
    simp only [buildT, Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨z₁, _, heq⟩ | ⟨z', hz', heq⟩) | heq)
      · exact False.elim (hdisj12 z₁ z heq)
      · rwa [← hemb₂_inj heq]
      · exact False.elim (hdisj2b z heq)
    · intro hz
      exact Or.inl (Or.inr ⟨z, hz, rfl⟩)
  have hbuild_mem : ∀ {T₁ T₂}, T₁ ∈ spanningTrees G₁ → T₂ ∈ spanningTrees G₂ →
      buildT T₁ T₂ ∈ spanningTrees H := by
    rintro T₁ T₂ ⟨hsub₁, htree₁⟩ ⟨hsub₂, htree₂⟩
    have hsub : buildT T₁ T₂ ⊆ H.edgeSet := by
      rw [hH_edges]
      dsimp only [buildT]
      refine Set.union_subset_union_left _ (Set.union_subset_union
        (Set.image_mono hsub₁) (Set.image_mono hsub₂))
    refine ⟨hsub, ?_⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨Sum.inl u₀, fun w => ?_⟩
      let hom₁ : SimpleGraph.fromEdgeSet T₁ →g SimpleGraph.fromEdgeSet (buildT T₁ T₂) :=
        { toFun := Sum.inl
          map_rel' := by
            rintro a b ⟨hmem, hne⟩
            exact ⟨Or.inl (Or.inl ⟨s(a, b), hmem, Sym2.map_mk Sum.inl a b⟩), Sum.inl_injective.ne hne⟩ }
      let hom₂ : SimpleGraph.fromEdgeSet T₂ →g SimpleGraph.fromEdgeSet (buildT T₁ T₂) :=
        { toFun := Sum.inr
          map_rel' := by
            rintro a b ⟨hmem, hne⟩
            exact ⟨Or.inl (Or.inr ⟨s(a, b), hmem, Sym2.map_mk Sum.inr a b⟩), Sum.inr_injective.ne hne⟩ }
      have hbr_adj : (SimpleGraph.fromEdgeSet (buildT T₁ T₂)).Adj (Sum.inl u₀) (Sum.inr v₀) :=
        ⟨Or.inr rfl, fun h => Bool.noConfusion (congrArg Sum.isLeft h)⟩
      rcases w with a | b
      · exact (htree₁.connected u₀ a).map hom₁
      · exact hbr_adj.reachable.trans ((htree₂.connected v₀ b).map hom₂)
    · have hedge_eq := fromEdgeSet_edgeSet_of_subset hsub
      rw [hedge_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin]
      have hc₁ := (SimpleGraph.isTree_iff_connected_and_card.mp htree₁).2
      rw [fromEdgeSet_edgeSet_of_subset hsub₁, Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card, Fintype.card_fin] at hc₁
      have hc₂ := (SimpleGraph.isTree_iff_connected_and_card.mp htree₂).2
      rw [fromEdgeSet_edgeSet_of_subset hsub₂, Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card, Fintype.card_fin] at hc₂
      have hd12 : Disjoint (emb₁ '' T₁) (emb₂ '' T₂) := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨b, _, heq⟩
        exact hdisj12 a b heq.symm
      have hd12_br : Disjoint ((emb₁ '' T₁) ∪ (emb₂ '' T₂)) {e_br} := by
        rw [Set.disjoint_singleton_right, Set.mem_union]
        rintro (⟨a, _, heq⟩ | ⟨b, _, heq⟩)
        · exact hdisj1b a heq
        · exact hdisj2b b heq
      dsimp only [buildT]
      rw [Set.ncard_union_eq hd12_br (Set.toFinite _) (Set.toFinite _),
          Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _),
          Set.ncard_singleton,
          Set.ncard_image_of_injective T₁ hemb₁_inj,
          Set.ncard_image_of_injective T₂ hemb₂_inj]
      omega
  -- Inverse decomposition of any spanning tree T of H
  have hdecomp : ∀ T ∈ spanningTrees H,
      emb₁ ⁻¹' T ∈ spanningTrees G₁ ∧ emb₂ ⁻¹' T ∈ spanningTrees G₂ ∧
        buildT (emb₁ ⁻¹' T) (emb₂ ⁻¹' T) = T := by
    rintro T ⟨hsub, htree⟩
    let T₁ := emb₁ ⁻¹' T
    let T₂ := emb₂ ⁻¹' T
    have hsub₁ : T₁ ⊆ G₁.edgeSet := by
      intro z hz
      have hzH : emb₁ z ∈ H.edgeSet := hsub hz
      rw [hH_edges] at hzH
      rcases hzH with ((⟨z', hz', heq⟩ | ⟨z₂, _, heq⟩) | heq)
      · rwa [← hemb₁_inj heq]
      · exact False.elim (hdisj12 z z₂ heq.symm)
      · exact False.elim (hdisj1b z heq)
    have hsub₂ : T₂ ⊆ G₂.edgeSet := by
      intro z hz
      have hzH : emb₂ z ∈ H.edgeSet := hsub hz
      rw [hH_edges] at hzH
      rcases hzH with ((⟨z₁, _, heq⟩ | ⟨z', hz', heq⟩) | heq)
      · exact False.elim (hdisj12 z₁ z heq)
      · rwa [← hemb₂_inj heq]
      · exact False.elim (hdisj2b z heq)
    -- 1. Bridge edge e_br must belong to T
    have hbr_mem : e_br ∈ T := by
      by_contra hnot
      have hwalk_left : ∀ {x y : W}, (SimpleGraph.fromEdgeSet T).Walk x y →
          x.isLeft = y.isLeft := by
        intro x y p
        induction p with
        | nil => rfl
        | @cons x m y hadj _ ih =>
          rw [← ih]
          have hmT : s(x, m) ∈ T := hadj.1
          have hmH : s(x, m) ∈ H.edgeSet := hsub hmT
          rw [hH_edges] at hmH
          rcases hmH with ((⟨z₁, _, heq⟩ | ⟨z₂, _, heq⟩) | heq)
          · induction z₁ using Sym2.ind with
            | _ a b =>
              dsimp only [emb₁] at heq
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          · induction z₂ using Sym2.ind with
            | _ a b =>
              dsimp only [emb₂] at heq
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          · rw [heq] at hmT
            exact False.elim (hnot hmT)
      obtain ⟨p⟩ := htree.connected (Sum.inl u₀) (Sum.inr v₀)
      exact Bool.noConfusion (hwalk_left p)
    have hTeq : buildT T₁ T₂ = T := by
      ext z
      dsimp only [buildT, T₁, T₂]
      simp only [Set.mem_union, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ((⟨z₁, hz₁, rfl⟩ | ⟨z₂, hz₂, rfl⟩) | rfl)
        · exact hz₁
        · exact hz₂
        · exact hbr_mem
      · intro hzT
        have hzH : z ∈ H.edgeSet := hsub hzT
        rw [hH_edges] at hzH
        rcases hzH with ((⟨z₁, _, rfl⟩ | ⟨z₂, _, rfl⟩) | rfl)
        · exact Or.inl (Or.inl ⟨z₁, hzT, rfl⟩)
        · exact Or.inl (Or.inr ⟨z₂, hzT, rfl⟩)
        · exact Or.inr rfl
    -- 2. Acyclicity of T₁ and T₂ via injective homomorphisms
    let hom₁ : SimpleGraph.fromEdgeSet T₁ →g SimpleGraph.fromEdgeSet T :=
      { toFun := Sum.inl
        map_rel' := by
          rintro a b ⟨hmem, hne⟩
          have hmem' : s(Sum.inl a, Sum.inl b) ∈ T := by
            rw [← Sym2.map_mk Sum.inl a b]
            exact hmem
          exact ⟨hmem', Sum.inl_injective.ne hne⟩ }
    let hom₂ : SimpleGraph.fromEdgeSet T₂ →g SimpleGraph.fromEdgeSet T :=
      { toFun := Sum.inr
        map_rel' := by
          rintro a b ⟨hmem, hne⟩
          have hmem' : s(Sum.inr a, Sum.inr b) ∈ T := by
            rw [← Sym2.map_mk Sum.inr a b]
            exact hmem
          exact ⟨hmem', Sum.inr_injective.ne hne⟩ }
    have hacyc₁ : (SimpleGraph.fromEdgeSet T₁).IsAcyclic :=
      htree.isAcyclic.comap hom₁ (show Function.Injective hom₁ from Sum.inl_injective)
    have hacyc₂ : (SimpleGraph.fromEdgeSet T₂).IsAcyclic :=
      htree.isAcyclic.comap hom₂ (show Function.Injective hom₂ from Sum.inr_injective)
    -- 3. Connectivity of T₁ and T₂ via walk projections
    let proj₁ : W → Fin k₁ := fun w => match w with | Sum.inl a => a | Sum.inr _ => u₀
    have hstep₁ : ∀ {x y : W}, (SimpleGraph.fromEdgeSet T).Adj x y →
        (SimpleGraph.fromEdgeSet T₁).Reachable (proj₁ x) (proj₁ y) := by
      intro x y ⟨hmT, _⟩
      have hmH : s(x, y) ∈ H.edgeSet := hsub hmT
      rcases x with a | a <;> rcases y with b | b
      · by_cases hab : a = b
        · subst hab
          exact SimpleGraph.Reachable.refl _
        · have hmT₁ : s(a, b) ∈ T₁ := by
            change Sym2.map Sum.inl s(a, b) ∈ T
            rw [Sym2.map_mk]
            exact hmT
          exact (show (SimpleGraph.fromEdgeSet T₁).Adj a b from ⟨hmT₁, hab⟩).reachable
      · have hbridge : a = u₀ ∧ b = v₀ := H.mem_edgeSet.mp hmH
        rcases hbridge with ⟨rfl, rfl⟩
        exact SimpleGraph.Reachable.refl _
      · have hbridge : b = u₀ ∧ a = v₀ := H.mem_edgeSet.mp hmH
        rcases hbridge with ⟨rfl, rfl⟩
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Reachable.refl _
    have hconn₁ : (SimpleGraph.fromEdgeSet T₁).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨u₀, fun a => ?_⟩
      obtain ⟨p⟩ := htree.connected (Sum.inl u₀) (Sum.inl a)
      have hwalk : ∀ {x y : W}, (SimpleGraph.fromEdgeSet T).Walk x y →
          (SimpleGraph.fromEdgeSet T₁).Reachable (proj₁ x) (proj₁ y) := by
        intro x y q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih => exact (hstep₁ hadj).trans ih
      exact hwalk p
    let proj₂ : W → Fin k₂ := fun w => match w with | Sum.inl _ => v₀ | Sum.inr b => b
    have hstep₂ : ∀ {x y : W}, (SimpleGraph.fromEdgeSet T).Adj x y →
        (SimpleGraph.fromEdgeSet T₂).Reachable (proj₂ x) (proj₂ y) := by
      intro x y ⟨hmT, _⟩
      have hmH : s(x, y) ∈ H.edgeSet := hsub hmT
      rcases x with a | a <;> rcases y with b | b
      · exact SimpleGraph.Reachable.refl _
      · have hbridge : a = u₀ ∧ b = v₀ := H.mem_edgeSet.mp hmH
        rcases hbridge with ⟨rfl, rfl⟩
        exact SimpleGraph.Reachable.refl _
      · have hbridge : b = u₀ ∧ a = v₀ := H.mem_edgeSet.mp hmH
        rcases hbridge with ⟨rfl, rfl⟩
        exact SimpleGraph.Reachable.refl _
      · by_cases hab : a = b
        · subst hab
          exact SimpleGraph.Reachable.refl _
        · have hmT₂ : s(a, b) ∈ T₂ := by
            change Sym2.map Sum.inr s(a, b) ∈ T
            rw [Sym2.map_mk]
            exact hmT
          exact (show (SimpleGraph.fromEdgeSet T₂).Adj a b from ⟨hmT₂, hab⟩).reachable
    have hconn₂ : (SimpleGraph.fromEdgeSet T₂).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨v₀, fun b => ?_⟩
      obtain ⟨p⟩ := htree.connected (Sum.inr v₀) (Sum.inr b)
      have hwalk : ∀ {x y : W}, (SimpleGraph.fromEdgeSet T).Walk x y →
          (SimpleGraph.fromEdgeSet T₂).Reachable (proj₂ x) (proj₂ y) := by
        intro x y q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih => exact (hstep₂ hadj).trans ih
      exact hwalk p
    exact ⟨⟨hsub₁, ⟨hconn₁, hacyc₁⟩⟩, ⟨hsub₂, ⟨hconn₂, hacyc₂⟩⟩, hTeq⟩
  let eqv : spanningTrees G₁ × spanningTrees G₂ ≃ spanningTrees H :=
    { toFun := fun p => ⟨buildT p.1.1 p.2.1, hbuild_mem p.1.2 p.2.2⟩
      invFun := fun T =>
        (⟨emb₁ ⁻¹' T.1, (hdecomp T.1 T.2).1⟩,
         ⟨emb₂ ⁻¹' T.1, (hdecomp T.1 T.2).2.1⟩)
      left_inv := fun p => Prod.ext (Subtype.ext (hpre₁ p.1.1 p.2.1)) (Subtype.ext (hpre₂ p.1.1 p.2.1))
      right_inv := fun T => Subtype.ext (hdecomp T.1 T.2).2.2 }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr eqv, Nat.card_prod,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]

private lemma alpha_mul_le (d q : ℕ) (hd : 3 ≤ d) (hq : 3 ≤ q) :
    α (d * q) ≤ α d + α q := by
  obtain ⟨G₁, hG₁⟩ := exists_graph_with_trees hd
  obtain ⟨G₂, hG₂⟩ := exists_graph_with_trees hq
  have hk₁ : 0 < α d := pos_of_numSpanningTrees_ge_three G₁ (by omega)
  have hk₂ : 0 < α q := pos_of_numSpanningTrees_ge_three G₂ (by omega)
  let H := bridgeJoin G₁ G₂ ⟨0, hk₁⟩ ⟨0, hk₂⟩
  let H' : SimpleGraph (Fin (α d + α q)) := H.comap finSumFinEquiv.symm
  have hcount : numSpanningTrees H' = d * q := by
    change (spanningTrees H').ncard = d * q
    rw [spanningTrees_ncard_comap H finSumFinEquiv.symm,
        spanningTrees_bridgeJoin G₁ G₂ ⟨0, hk₁⟩ ⟨0, hk₂⟩]
    change numSpanningTrees G₁ * numSpanningTrees G₂ = d * q
    rw [hG₁, hG₂]
  exact Nat.sInf_le ⟨H', hcount⟩

end Proof

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H1 := by
  intro d q hd hq
  exact alpha_mul_le d q hd hq
