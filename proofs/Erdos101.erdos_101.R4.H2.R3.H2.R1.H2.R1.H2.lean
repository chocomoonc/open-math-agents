import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R1
-- Credit: @josusanmartin
-- The triples are edge-disjoint triangles of the tripartite graph on three copies of V, so it is delta/9-far from triangle-free; the triangle removal lemma gives c |V|^3 triangles, each coming from a triple (i1, i2, i3) of A, and at most |A| <= |V|^2 of them are the trivial ones with i1 = i2 = i3.

lemma oma_tri_count {α ι : Type*} [DecidableEq α] [DecidableEq ι] (V : Finset α) (A : Finset ι)
    (x y z : ι → α) (δ : ℝ) (hδ : 0 < δ) (hA : δ * (V.card : ℝ) ^ 2 ≤ A.card)
    (hmem : ∀ i ∈ A, x i ∈ V ∧ y i ∈ V ∧ z i ∈ V)
    (hxy : Set.InjOn (fun i => (x i, y i)) (A : Set ι))
    (hyz : Set.InjOn (fun i => (y i, z i)) (A : Set ι))
    (hzx : Set.InjOn (fun i => (z i, x i)) (A : Set ι)) (v0 : α) (hv0 : v0 ∈ V)
    (G : Finset (ι × ι × ι)) (hG : ∀ i1 ∈ A, ∀ i2 ∈ A, ∀ i3 ∈ A, i1 ≠ i2 → i2 ≠ i3 → i3 ≠ i1 →
      x i1 = x i2 → y i2 = y i3 → z i3 = z i1 → (i1, i2, i3) ∈ G) :
    SimpleGraph.triangleRemovalBound (δ / 9) * 27 * (V.card : ℝ) ^ 3 ≤ G.card + A.card := by
  let w0 : V := ⟨v0, hv0⟩
  let f : ι → V × V × V := fun i => if h : x i ∈ V ∧ y i ∈ V ∧ z i ∈ V then
    (⟨x i, h.1⟩, ⟨y i, h.2.1⟩, ⟨z i, h.2.2⟩) else (w0, w0, w0)
  have hf : ∀ i ∈ A, ((f i).1 : α) = x i ∧ ((f i).2.1 : α) = y i ∧ ((f i).2.2 : α) = z i := by
    intro i hi
    simp [f, hmem i hi]
  let t := A.image f
  have ht : t.card = A.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj e
    apply hxy hi hj
    have e' : f i = f j := e
    have e1 : x i = x j := by rw [← (hf i hi).1, ← (hf j hj).1, e']
    have e2 : y i = y j := by rw [← (hf i hi).2.1, ← (hf j hj).2.1, e']
    simp only [e1, e2]
  have : SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint t := by
    constructor
    · intro a b c a' h1 h2
      obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp h1
      obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp h2
      have e1 : y i = y j := by rw [← (hf i hi).2.1, ← (hf j hj).2.1, ei, ej]
      have e2 : z i = z j := by rw [← (hf i hi).2.2, ← (hf j hj).2.2, ei, ej]
      have hij : i = j := hyz hi hj (by simp only [e1, e2])
      have : f i = f j := by rw [hij]
      rw [ei, ej] at this
      exact (Prod.mk.inj this).1
    · intro a b c b' h1 h2
      obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp h1
      obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp h2
      have e1 : x i = x j := by rw [← (hf i hi).1, ← (hf j hj).1, ei, ej]
      have e2 : z i = z j := by rw [← (hf i hi).2.2, ← (hf j hj).2.2, ei, ej]
      have hij : i = j := hzx hi hj (by simp only [e1, e2])
      have : f i = f j := by rw [hij]
      rw [ei, ej] at this
      exact (Prod.mk.inj (Prod.mk.inj this).2).1
    · intro a b c c' h1 h2
      obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp h1
      obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp h2
      have e1 : x i = x j := by rw [← (hf i hi).1, ← (hf j hj).1, ei, ej]
      have e2 : y i = y j := by rw [← (hf i hi).2.1, ← (hf j hj).2.1, ei, ej]
      have hij : i = j := hxy hi hj (by simp only [e1, e2])
      have : f i = f j := by rw [hij]
      rw [ei, ej] at this
      exact (Prod.mk.inj (Prod.mk.inj this).2).2
  have hfar := SimpleGraph.TripartiteFromTriangles.farFromTriangleFree (t := t) (𝕜 := ℝ)
    (ε := δ / 9) (by
      rw [ht, Fintype.card_coe]
      push_cast
      nlinarith)
  have hcl := hfar.le_card_cliqueFinset
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe] at hcl
  have hsurj : Set.SurjOn (fun p : ι × ι × ι => SimpleGraph.TripartiteFromTriangles.toTriangle
      ((f p.1).1, (f p.2.1).2.1, (f p.2.2).2.2))
      ((G ∪ A.image (fun i => (i, i, i)) : Finset _) : Set (ι × ι × ι))
      (((SimpleGraph.TripartiteFromTriangles.graph t).cliqueFinset 3 : Finset _) :
        Set (Finset (V ⊕ V ⊕ V))) := by
    intro s hs
    have hs' := (SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_coe.mp hs))
    rw [SimpleGraph.is3Clique_iff] at hs'
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := hs'
    obtain ⟨a, b, c, habc, hab, hac, hbc⟩ :=
      SimpleGraph.TripartiteFromTriangles.graph_triple huv huw hvw
    obtain ⟨c', hc'⟩ := SimpleGraph.TripartiteFromTriangles.Graph.in₀₁_iff.mp hab
    obtain ⟨b', hb'⟩ := SimpleGraph.TripartiteFromTriangles.Graph.in₀₂_iff.mp hac
    obtain ⟨a', ha'⟩ := SimpleGraph.TripartiteFromTriangles.Graph.in₁₂_iff.mp hbc
    obtain ⟨i2, hi2, e2⟩ := Finset.mem_image.mp hc'
    obtain ⟨i1, hi1, e1⟩ := Finset.mem_image.mp hb'
    obtain ⟨i3, hi3, e3⟩ := Finset.mem_image.mp ha'
    refine ⟨(i1, i2, i3), ?_, ?_⟩
    · have q1 : x i1 = x i2 := by rw [← (hf i1 hi1).1, ← (hf i2 hi2).1, e1, e2]
      have q2 : y i2 = y i3 := by rw [← (hf i2 hi2).2.1, ← (hf i3 hi3).2.1, e2, e3]
      have q3 : z i3 = z i1 := by rw [← (hf i3 hi3).2.2, ← (hf i1 hi1).2.2, e3, e1]
      rw [Finset.coe_union, Set.mem_union]
      by_cases d12 : i1 = i2
      · right
        subst d12
        have : i3 = i1 := hyz hi3 hi1 (by simp only [q2, q3])
        subst this
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i3, hi3, rfl⟩)
      by_cases d23 : i2 = i3
      · exfalso
        subst d23
        exact d12 (hzx hi1 hi2 (by simp only [q1, q3]))
      by_cases d31 : i3 = i1
      · exfalso
        subst d31
        exact d12 (hxy hi3 hi2 (by simp only [q1, q2]))
      left
      exact Finset.mem_coe.mpr (hG i1 hi1 i2 hi2 i3 hi3 d12 d23 d31 q1 q2 q3)
    · simp only
      rw [e1, e2, e3, ← habc]
      rfl
  have hle := Finset.card_le_card_of_surjOn _ hsurj
  have hU := Finset.card_union_le G (A.image (fun i => (i, i, i)))
  have hI : (A.image (fun i => (i, i, i))).card ≤ A.card := Finset.card_image_le
  have hfin : (((SimpleGraph.TripartiteFromTriangles.graph t).cliqueFinset 3).card : ℝ) ≤
      G.card + A.card := by exact_mod_cast (hle.trans (hU.trans (by omega)))
  have e27 : ((V.card + (V.card + V.card) : ℕ) : ℝ) ^ 3 = 27 * (V.card : ℝ) ^ 3 := by
    push_cast
    ring
  rw [e27] at hcl
  linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1.H2 := by
  intro δ hδ
  have hc0 : 0 < SimpleGraph.triangleRemovalBound (δ / 9) * 27 :=
    mul_pos (SimpleGraph.triangleRemovalBound_pos (by positivity)) (by norm_num)
  refine ⟨SimpleGraph.triangleRemovalBound (δ / 9) * 27 / 2, by positivity,
    ⌈2 / (SimpleGraph.triangleRemovalBound (δ / 9) * 27)⌉₊ + 1, ?_⟩
  intro α ι V A x y z hN hA hmem hxy hyz hzx
  classical
  have hV1 : 0 < V.card := by omega
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hV1
  have key := oma_tri_count V A x y z δ hδ hA hmem hxy hyz hzx v0 hv0
    ((A ×ˢ (A ×ˢ A)).filter (fun p => p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1 ∧
      x p.1 = x p.2.1 ∧ y p.2.1 = y p.2.2 ∧ z p.2.2 = z p.1))
    (fun i1 h1 i2 h2 i3 h3 d12 d23 d31 q1 q2 q3 => Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩, d12, d23, d31, q1, q2, q3⟩)
  have hAV : A.card ≤ (V ×ˢ V).card := by
    apply Finset.card_le_card_of_injOn (fun i => (x i, y i))
    · intro i hi
      exact Finset.mem_product.mpr ⟨(hmem i hi).1, (hmem i hi).2.1⟩
    · exact hxy
  rw [Finset.card_product] at hAV
  have hAV' : (A.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hAV
  set c0 := SimpleGraph.triangleRemovalBound (δ / 9) * 27 with hc0def
  have hVc : 2 ≤ c0 * (V.card : ℝ) := by
    have h1 : 2 / c0 ≤ (V.card : ℝ) := by
      have := Nat.ceil_le.mp (show ⌈2 / c0⌉₊ ≤ V.card by omega)
      exact this
    rw [div_le_iff₀ hc0] at h1
    linarith
  have hsq : 0 ≤ (V.card : ℝ) ^ 2 := by positivity
  have : (V.card : ℝ) ^ 2 * 2 ≤ (V.card : ℝ) ^ 2 * (c0 * V.card) := mul_le_mul_of_nonneg_left hVc hsq
  nlinarith
