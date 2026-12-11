import OMAStatements.S_mo_329901
import Mathlib

open Matrix CongruenceSubgroup ModularGroup in
open scoped MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  classical
  have : NeZero M := ⟨hM.ne'⟩
  set r := OMA.S_mo_329901.reduce M with hr
  have hker : ∀ g w : SL(2, ℤ), r g = r w ↔ g⁻¹ * w ∈ Gamma M := by
    intro g w
    rw [Gamma_mem']
    show r g = r w ↔ r (g⁻¹ * w) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
  refine ⟨?_, hker⟩
  have hle : ∀ x, x ∈ Gamma M → x ∈ Gamma N := by
    intro x hx
    rw [Gamma_mem] at hx ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have c : ∀ a : ℤ, ∀ b : ℤ, (a : ZMod M) = (b : ZMod M) → (a : ZMod N) = (b : ZMod N) := by
      intro a b h
      have := congrArg (ZMod.castHom hNM (ZMod N)) h
      simpa using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := c (x 0 0) 1 (by simpa using h1); simpa using this
    · have := c (x 0 1) 0 (by simpa using h2); simpa using this
    · have := c (x 1 0) 0 (by simpa using h3); simpa using this
    · have := c (x 1 1) 1 (by simpa using h4); simpa using this
  let W : ℕ → Finset (SL(2, ZMod M)) :=
    fun k => ((OMA.S_mo_329901.candidates k).map r).toFinset
  have memW : ∀ k x, x ∈ W k ↔ ∃ w ∈ OMA.S_mo_329901.candidates k, r w = x := by
    intro k x; simp [W]
  have succW : ∀ k x, x ∈ W (k+1) ↔ x ∈ W k ∨ (∃ y ∈ W k, x = r S * y) ∨
      (∃ y ∈ W k, x = r T * y) := by
    intro k x
    simp only [memW, OMA.S_mo_329901.candidates, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨w, (hw | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩, rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr (Or.inl ⟨r u, ⟨u, hu, rfl⟩, map_mul _ _ _⟩)
      · exact Or.inr (Or.inr ⟨r u, ⟨u, hu, rfl⟩, map_mul _ _ _⟩)
    · rintro (⟨w, hw, rfl⟩ | ⟨y, ⟨u, hu, rfl⟩, rfl⟩ | ⟨y, ⟨u, hu, rfl⟩, rfl⟩)
      · exact ⟨w, Or.inl (Or.inl hw), rfl⟩
      · exact ⟨S * u, Or.inl (Or.inr ⟨u, hu, rfl⟩), map_mul _ _ _⟩
      · exact ⟨T * u, Or.inr ⟨u, hu, rfl⟩, map_mul _ _ _⟩
  have mono : ∀ k, W k ⊆ W (k+1) := fun k x hx => (succW k x).2 (Or.inl hx)
  have monoLE : ∀ a b, a ≤ b → W a ⊆ W b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (mono b)
  have stable : ∀ k, W (k+1) = W k → ∀ m, W (k + m) = W k := by
    intro k h m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      ext x
      rw [succW, ih, ← succW, h]
  let U : Set (SL(2, ZMod M)) := {x | ∃ k, x ∈ W k}
  have closedU : ∀ x ∈ U, r S * x ∈ U ∧ r T * x ∈ U := by
    rintro x ⟨k, hk⟩
    exact ⟨⟨k+1, (succW k _).2 (Or.inr (Or.inl ⟨x, hk, rfl⟩))⟩,
      ⟨k+1, (succW k _).2 (Or.inr (Or.inr ⟨x, hk, rfl⟩))⟩⟩
  have oneW : (1 : SL(2, ZMod M)) ∈ W 0 := by
    rw [memW]; exact ⟨1, by simp [OMA.S_mo_329901.candidates], map_one _⟩
  have allU : ∀ g, r g ∈ U := by
    have hP : ∀ g : SL(2, ℤ), ∀ u ∈ U, r g * u ∈ U := by
      intro g
      have hg : g ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
        rw [SpecialLinearGroup.SL2Z_generators]; trivial
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact fun u hu => (closedU u hu).1
        · exact fun u hu => (closedU u hu).2
      | one => intro u hu; simpa using hu
      | mul x y _ _ hx hy => intro u hu; rw [map_mul, mul_assoc]; exact hx _ (hy u hu)
      | inv x _ hx =>
        have hpow : ∀ n : ℕ, ∀ u ∈ U, (r x) ^ n * u ∈ U := by
          intro n
          induction n with
          | zero => intro u hu; simpa using hu
          | succ n ihn => intro u hu; rw [pow_succ, mul_assoc]; exact ihn _ (hx u hu)
        have hc : (r x) ^ (Fintype.card (SL(2, ZMod M))) = 1 := pow_card_eq_one
        have hn : Fintype.card (SL(2, ZMod M)) ≠ 0 := Fintype.card_ne_zero
        have : (r x)⁻¹ = (r x) ^ (Fintype.card (SL(2, ZMod M)) - 1) := by
          rw [eq_comm]; apply eq_inv_of_mul_eq_one_left; rw [pow_sub_one_mul hn, hc]
        rw [map_inv, this]; exact hpow _
    intro g
    simpa using hP g 1 ⟨0, oneW⟩
  have cardG : Fintype.card (SL(2, ZMod M)) ≤ M ^ 4 := by
    have h1 := Fintype.card_le_of_injective
      (fun x : SL(2, ZMod M) => ((x : Matrix (Fin 2) (Fin 2) (ZMod M)) : Fin 2 → Fin 2 → ZMod M))
      Subtype.val_injective
    have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod M) = M ^ 4 := by
      simp; ring
    exact h1.trans (le_of_eq (by convert h2))
  have growth : ∀ k, (∃ x ∈ U, x ∉ W k) → k + 1 ≤ (W k).card := by
    intro k
    induction k with
    | zero => intro _; exact Finset.card_pos.2 ⟨1, oneW⟩
    | succ k ih =>
      rintro ⟨x, ⟨j, hj⟩, hx⟩
      have hxk : x ∉ W k := fun h => hx (mono k h)
      have h1 := ih ⟨x, ⟨j, hj⟩, hxk⟩
      have hne : W (k+1) ≠ W k := by
        intro h
        apply hxk
        have := stable k h j
        rw [← this]
        exact monoLE j (k + j) (by omega) hj
      have hss : W k ⊂ W (k+1) := Finset.ssubset_iff_subset_ne.2 ⟨mono k, fun h => hne h.symm⟩
      have := Finset.card_lt_card hss
      omega
  have claim : ∀ g, ∃ w ∈ OMA.S_mo_329901.candidates (M ^ 4), r w = r g := by
    intro g
    rw [← memW]
    by_contra hcon
    have h1 := growth (M ^ 4) ⟨r g, allU g, hcon⟩
    have h2 : (W (M ^ 4)).card ≤ Fintype.card (SL(2, ZMod M)) := Finset.card_le_univ _
    omega
  intro g hg
  obtain ⟨w, hw, hrw⟩ := claim g
  have hgw : g⁻¹ * w ∈ Gamma M := (hker g w).1 hrw.symm
  refine ⟨w, hw, ?_, hgw⟩
  have := Subgroup.mul_mem _ hg (hle _ hgw)
  simpa using this
