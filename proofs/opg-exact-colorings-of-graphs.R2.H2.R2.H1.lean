import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H2_R2
import Mathlib

/-!
Proof of the two constructive infinite families for 2m < c in Erickson's
exact-coloring conjecture: m = 3 (for all c > 10) and clique-edge colorings
with c = k*(k-1)/2 + 1 avoiding m for all s <= k.
-/

open scoped Sym2

private def pick3 (a b : ℕ) : ℕ :=
  if 1 ≠ a ∧ 1 ≠ b then 1 else if 2 ≠ a ∧ 2 ≠ b then 2 else 3

private lemma pick3_comm (a b : ℕ) : pick3 a b = pick3 b a := by
  simp only [pick3, and_comm]

private lemma pick3_bounds (a b : ℕ) :
    1 ≤ pick3 a b ∧ pick3 a b ≤ 3 ∧ pick3 a b ≠ a ∧ pick3 a b ≠ b := by
  unfold pick3
  split_ifs <;> omega

private lemma family_m3 (c : ℕ) (hc : 10 < c) :
    ∃ n ≤ 2 * c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) =>
        insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))
      color Finset.univ = Finset.univ ∧ ∀ U, none ∈ U → (color U).card ≠ 3 := by
  refine ⟨c - 1, by omega, ?_⟩
  let f : Option (Fin (c - 1)) → Option (Fin (c - 1)) → Fin c := fun x y =>
    match x, y with
    | none, none => ⟨0, by omega⟩
    | none, some i => ⟨i.1 + 1, by omega⟩
    | some i, none => ⟨i.1 + 1, by omega⟩
    | some i, some j => ⟨pick3 (i.1 + 1) (j.1 + 1), by have := (pick3_bounds (i.1 + 1) (j.1 + 1)).2.1; omega⟩
  have hf_symm : ∀ x y, f x y = f y x := by
    intro x y
    rcases x with _ | i <;> rcases y with _ | j <;> simp only [f]
    exact Fin.ext (pick3_comm _ _)
  let code : Sym2 (Option (Fin (c - 1))) → Fin c := Sym2.lift ⟨f, hf_symm⟩
  refine ⟨code, ?_, ?_⟩
  · ext k
    simp only [Finset.mem_univ, iff_true, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, true_and]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · left
      exact Fin.ext hk0
    · right
      refine ⟨(none, some ⟨k.1 - 1, by omega⟩), ?_, ?_⟩
      · simp
      · exact Fin.ext (by simp [code, f]; omega)
  · intro U _ hcard
    by_cases h2 : ∃ i j : Fin (c - 1), i ≠ j ∧ some i ∈ U ∧ some j ∈ U
    · obtain ⟨i, j, hij, hiU, hjU⟩ := h2
      let c0 : Fin c := code s(none, none)
      let c1 : Fin c := code s(none, some i)
      let c2 : Fin c := code s(none, some j)
      let c3 : Fin c := code s(some i, some j)
      have hc0_mem : c0 ∈ insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2)) :=
        Finset.mem_insert_self _ _
      have hc1_mem : c1 ∈ insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2)) := by
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨(none, some i), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨‹none ∈ U›, hiU⟩, by simp⟩
      have hc2_mem : c2 ∈ insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2)) := by
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨(none, some j), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨‹none ∈ U›, hjU⟩, by simp⟩
      have hc3_mem : c3 ∈ insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2)) := by
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨(some i, some j), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiU, hjU⟩, by simpa using hij⟩
      have hb := pick3_bounds (i.1 + 1) (j.1 + 1)
      have h01 : c0 ≠ c1 := by simp [c0, c1, code, f, Fin.ext_iff]
      have h02 : c0 ≠ c2 := by simp [c0, c2, code, f, Fin.ext_iff]
      have h03 : c0 ≠ c3 := by simp [c0, c3, code, f, Fin.ext_iff]; omega
      have h12 : c1 ≠ c2 := by simp [c1, c2, code, f, Fin.ext_iff]; exact Fin.val_ne_of_ne hij
      have h13 : c1 ≠ c3 := by simp [c1, c3, code, f, Fin.ext_iff]; exact hb.2.2.1.symm
      have h23 : c2 ≠ c3 := by simp [c2, c3, code, f, Fin.ext_iff]; exact hb.2.2.2.symm
      have hsub : ({c0, c1, c2, c3} : Finset (Fin c)) ⊆
          insert (code s(none, none))
            (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have h4 : 4 ≤ ({c0, c1, c2, c3} : Finset (Fin c)).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [h12, h13]
        · simp [h01, h02, h03]
      have hle := Finset.card_le_card hsub
      dsimp only at hcard
      omega
    · have hle2 : ∃ i : Fin (c - 1),
          insert (code s(none, none))
            (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2)) ⊆
          {code s(none, none), code s(none, some i)} := by
        by_cases h1 : ∃ i : Fin (c - 1), some i ∈ U
        · obtain ⟨i, hiU⟩ := h1
          refine ⟨i, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_filter, Finset.mem_product] at hx ⊢
          rcases hx with rfl | ⟨⟨a, b⟩, ⟨⟨haU, hbU⟩, hab⟩, rfl⟩
          · left; rfl
          · rcases a with _ | ia <;> rcases b with _ | jb
            · exact absurd rfl hab
            · have hjb : jb = i := by
                by_contra hne
                exact h2 ⟨jb, i, hne, hbU, hiU⟩
              right; subst hjb; rfl
            · have hia : ia = i := by
                by_contra hne
                exact h2 ⟨ia, i, hne, haU, hiU⟩
              right; subst hia; simp [Sym2.eq_swap]
            · have hia : ia = i := by
                by_contra hne
                exact h2 ⟨ia, i, hne, haU, hiU⟩
              have hjb : jb = i := by
                by_contra hne
                exact h2 ⟨jb, i, hne, hbU, hiU⟩
              subst hia hjb
              exact absurd rfl hab
        · refine ⟨⟨0, by omega⟩, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_filter, Finset.mem_product] at hx ⊢
          rcases hx with rfl | ⟨⟨a, b⟩, ⟨⟨haU, hbU⟩, hab⟩, rfl⟩
          · left; rfl
          · rcases a with _ | ia <;> rcases b with _ | jb
            · exact absurd rfl hab
            · exact absurd ⟨jb, hbU⟩ h1
            · exact absurd ⟨ia, haU⟩ h1
            · exact absurd ⟨ia, haU⟩ h1
      obtain ⟨i, hsub⟩ := hle2
      have hcard_le : (insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))).card ≤ 2 :=
        (Finset.card_le_card hsub).trans (Finset.card_le_two)
      dsimp only at hcard
      omega

private lemma card_sym2_offDiag_subset {k : ℕ} (S : Finset (Fin k)) :
    2 * (Finset.univ.filter fun q : {p : Sym2 (Fin k) // ¬ p.IsDiag} =>
      ∀ i ∈ q.1, i ∈ S).card = S.card * (S.card - 1) := by
  let E : Finset {p : Sym2 (Fin k) // ¬ p.IsDiag} :=
    Finset.univ.filter fun q => ∀ i ∈ q.1, i ∈ S
  have hmap : S.offDiag.card = 2 * E.card := by
    have hcard_fiber : ∀ q ∈ E, (S.offDiag.filter fun p => s(p.1, p.2) = q.1).card = 2 := by
      intro ⟨q, hq_nd⟩ hqE
      induction q using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hq_nd
        have hqE' : a ∈ S ∧ b ∈ S := by
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hqE
          exact ⟨hqE a (Or.inl rfl), hqE b (Or.inr rfl)⟩
        have hfib : S.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨⟨hx, hy, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hqE'.1, hqE'.2, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hqE'.2, hqE'.1, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib, Finset.card_pair]
        intro h
        exact hab (Prod.mk.inj h).1
    have hpart : S.offDiag = E.biUnion (fun q => S.offDiag.filter fun p => s(p.1, p.2) = q.1) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_filter, E,
        Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨hx, hy, hxy⟩
        refine ⟨s(x, y), by simpa [Sym2.mk_isDiag_iff] using hxy, ?_, ⟨⟨hx, hy, hxy⟩, rfl⟩⟩
        intro i hi
        simp only [Sym2.mem_iff] at hi
        rcases hi with rfl | rfl <;> assumption
      · rintro ⟨_, _, _, hmem, _⟩
        exact hmem
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hcard_fiber, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro q1 _ q2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      apply hne
      exact Subtype.ext (hp1.2.symm.trans hp2.2)
  rw [← hmap, Finset.offDiag_card]
  have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · simp [h0]
    · rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  exact hmul

private lemma family_clique (c m k : ℕ) (hk5 : 5 ≤ k) (hc : c = k * (k - 1) / 2 + 1)
    (havoid : ∀ s ≤ k, s * (s - 1) / 2 + 1 ≠ m) :
    ∃ n ≤ 2 * c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) =>
        insert (code s(none, none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))
      color Finset.univ = Finset.univ ∧ ∀ U, none ∈ U → (color U).card ≠ m := by
  have hk_le : k ≤ 2 * c := by
    have h1 : 2 * k ≤ k * (k - 1) := by
      calc 2 * k = k * 2 := mul_comm 2 k
        _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    have : k ≤ k * (k - 1) / 2 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
    omega
  refine ⟨k, hk_le, ?_⟩
  have hcard_univ : Fintype.card {p : Sym2 (Fin k) // ¬ p.IsDiag} = c - 1 := by
    have h := card_sym2_offDiag_subset (Finset.univ : Finset (Fin k))
    have hfilt : (Finset.univ.filter fun q : {p : Sym2 (Fin k) // ¬ p.IsDiag} =>
        ∀ i ∈ q.1, i ∈ (Finset.univ : Finset (Fin k))) = Finset.univ := by
      ext q; simp
    rw [hfilt, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h
    omega
  let e : {p : Sym2 (Fin k) // ¬ p.IsDiag} ≃ Fin (c - 1) :=
    Fintype.equivFinOfCardEq hcard_univ
  let f : Option (Fin k) → Option (Fin k) → Fin c := fun x y =>
    match x, y with
    | none, _ => ⟨0, by omega⟩
    | _, none => ⟨0, by omega⟩
    | some i, some j =>
      if h : i = j then ⟨0, by omega⟩
      else ⟨(e ⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using h⟩).1 + 1, by
        have := (e ⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using h⟩).2
        omega⟩
  have hf_symm : ∀ x y, f x y = f y x := by
    intro x y
    rcases x with _ | i <;> rcases y with _ | j
    · rfl
    · rfl
    · rfl
    · dsimp only [f]
      by_cases h : i = j
      · subst h; simp
      · have hji : j ≠ i := Ne.symm h
        simp only [h, hji, ↓reduceDIte]
        congr 1
        have hs : (⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
            {p : Sym2 (Fin k) // ¬ p.IsDiag}) =
            ⟨s(j, i), by simpa [Sym2.mk_isDiag_iff] using hji⟩ :=
          Subtype.ext (Sym2.eq_swap)
        rw [hs]
  let code : Sym2 (Option (Fin k)) → Fin c := Sym2.lift ⟨f, hf_symm⟩
  have hcolor_card : ∀ U : Finset (Option (Fin k)),
      (insert (code s(none, none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))).card =
      (Finset.univ.filter fun i : Fin k => some i ∈ U).card *
        ((Finset.univ.filter fun i : Fin k => some i ∈ U).card - 1) / 2 + 1 := by
    intro U
    let S : Finset (Fin k) := Finset.univ.filter fun i => some i ∈ U
    let E : Finset {p : Sym2 (Fin k) // ¬ p.IsDiag} :=
      Finset.univ.filter fun q => ∀ i ∈ q.1, i ∈ S
    have hset : insert (code s(none, none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2)) =
        insert ⟨0, by omega⟩ (E.image fun q => ⟨(e q).1 + 1, by have := (e q).2; omega⟩) := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (rfl | ⟨⟨a, b⟩, ⟨⟨haU, hbU⟩, hab⟩, rfl⟩)
        · left; rfl
        · rcases a with _ | i <;> rcases b with _ | j
          · exact absurd rfl hab
          · left; rfl
          · left; rfl
          · have hij : i ≠ j := by simpa using hab
            right
            refine ⟨⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩, ?_, ?_⟩
            · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
              intro z hz
              simp only [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl <;> simpa [S]
            · simp [code, f, hij]
      · rintro (rfl | ⟨⟨q, hq_nd⟩, hqE, rfl⟩)
        · left; rfl
        · induction q using Sym2.ind with
          | _ i j =>
            have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hq_nd
            have hqE' : ∀ z ∈ s(i, j), z ∈ S := by
              simpa [E] using hqE
            have hiU : some i ∈ U := by
              have := hqE' i (by simp)
              simpa [S] using this
            have hjU : some j ∈ U := by
              have := hqE' j (by simp)
              simpa [S] using this
            right
            refine ⟨(some i, some j), ⟨⟨hiU, hjU⟩, by simpa using hij⟩, ?_⟩
            simp [code, f, hij]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
    · have h2 := card_sym2_offDiag_subset S
      have : E.card = S.card * (S.card - 1) / 2 := by
        dsimp only [E]
        rw [← h2, Nat.mul_div_right _ (by omega)]
      rw [this]
    · intro q1 q2 hq
      have : (e q1).1 = (e q2).1 := by
        have := Fin.val_eq_of_eq hq
        dsimp at this
        omega
      exact e.injective (Fin.ext this)
    · simp only [Finset.mem_image, not_exists, not_and]
      intro q _ hq
      have := Fin.val_eq_of_eq hq
      dsimp at this
      omega
  refine ⟨code, ?_, ?_⟩
  · apply Finset.eq_univ_of_card
    rw [hcolor_card, Fintype.card_fin]
    have hS : (Finset.univ.filter fun i : Fin k => some i ∈ (Finset.univ : Finset (Option (Fin k)))) =
        Finset.univ := by ext i; simp
    rw [hS, Finset.card_univ, Fintype.card_fin]
    exact hc.symm
  · intro U _
    rw [hcolor_card]
    apply havoid
    calc (Finset.univ.filter fun i : Fin k => some i ∈ U).card
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2_H2_R2.H1 := by
  intro c m hc hm h2m hcond
  rcases hcond with rfl | ⟨k, hk5, hck, havoid⟩
  · exact family_m3 c hc
  · exact family_clique c m k hk5 hck havoid
