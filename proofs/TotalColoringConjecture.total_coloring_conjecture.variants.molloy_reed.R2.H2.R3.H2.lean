import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3

/-!
# Proof of `TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.H2.R3.H2`

We complete a partial proper vertex colouring `old : V → Option (Fin (d + 1))` using a list of
`8 * r` fresh colours at each uncoloured vertex `u ∈ U`, where every vertex `z ∈ V` has at most
`r` uncoloured neighbours and at most `B` already-coloured neighbours matching their incident
edge colour `label z w`.

We sample `ω : U → Fin (8 * r)` uniformly at random and forbid two families of bad events:
1. Type I (`Idx1`): monochromatic edges `{u, v}` inside `U`, each of probability `≤ 1 / (8 * r)`.
2. Type II (`Idx2`): pairs `{u, w}` of distinct uncoloured neighbours of a vertex `z ∈ V` that
   both match their edge colours `label z u` and `label z w` (when both colours lie in their
   respective lists), each of probability `= 1 / (64 * r^2)`.

Since `e` is a proper edge colouring, at most `8 * r` neighbours `z` of any `u ∈ U` have
`label z u` in `u`'s list, and each such `z` has at most `r - 1` other uncoloured neighbours `w`.
Thus each vertex `u ∈ U` appears in at most `r` Type I events and at most `8 * r * (r - 1)`
Type II events, and all events containing `u` form a clique in the dependency graph `Γ`.

Using a self-contained clique-aware Lovász Local Lemma (via Shearer's lemma and an elementary
inductive positivity criterion for the alternating independence polynomial with weights
`μ₁ = 1 / (2 * r)` and `μ₂ = 1 / (16 * r^2)`), a colour assignment avoiding all bad events
exists. In the resulting colouring `full`, every vertex `z` has at most `1` incident edge
matching `full z` (properness of `e`), at most `B` matching an already-coloured neighbour, and
at most `1` matching a newly coloured neighbour, giving at most `B + 2` rejected edges at `z`.
-/

namespace TotalColoringR2H2R3H2Proof

open Finset SimpleGraph
open scoped Classical

section CliqueAwareLLL

variable {α : Type*} [Fintype α] [DecidableEq α]

private def N (adj : α → α → Prop) [DecidableRel adj] (v : α) : Finset α :=
  Finset.univ.filter (adj v)

private def Nplus (adj : α → α → Prop) [DecidableRel adj] (v : α) : Finset α :=
  insert v (N adj v)

private def indepSets (adj : α → α → Prop) [DecidableRel adj] (S : Finset α) : Finset (Finset α) :=
  S.powerset.filter (fun J => ∀ x ∈ J, ∀ y ∈ J, ¬ adj x y)

private def Ipoly (adj : α → α → Prop) [DecidableRel adj] (p : α → ℚ) (S : Finset α) : ℚ :=
  ∑ J ∈ indepSets adj S, (-1 : ℚ) ^ J.card * ∏ j ∈ J, p j

private def Wpoly (adj : α → α → Prop) [DecidableRel adj] (μ : α → ℚ) (S : Finset α) : ℚ :=
  ∑ J ∈ indepSets adj S, ∏ j ∈ J, μ j

private lemma mem_indepSets {adj : α → α → Prop} [DecidableRel adj] {S J : Finset α} :
    J ∈ indepSets adj S ↔ J ⊆ S ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ adj x y := by
  simp [indepSets]

private lemma empty_mem_indepSets (adj : α → α → Prop) [DecidableRel adj] (S : Finset α) :
    ∅ ∈ indepSets adj S := by
  simp [indepSets]

private lemma indepSets_empty (adj : α → α → Prop) [DecidableRel adj] :
    indepSets adj ∅ = {∅} := by
  ext J
  simp only [indepSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
    Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩

private lemma Ipoly_empty (adj : α → α → Prop) [DecidableRel adj] (p : α → ℚ) :
    Ipoly adj p ∅ = 1 := by
  simp [Ipoly, indepSets_empty]

private lemma Wpoly_empty (adj : α → α → Prop) [DecidableRel adj] (μ : α → ℚ) :
    Wpoly adj μ ∅ = 1 := by
  simp [Wpoly, indepSets_empty]

private lemma Wpoly_mono {adj : α → α → Prop} [DecidableRel adj] {μ : α → ℚ}
    (hμ : ∀ v, 0 ≤ μ v) {A B : Finset α} (hAB : A ⊆ B) :
    Wpoly adj μ A ≤ Wpoly adj μ B := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro J hJ
    rw [mem_indepSets] at hJ ⊢
    exact ⟨hJ.1.trans hAB, hJ.2⟩
  · intro J _ _
    exact Finset.prod_nonneg (fun j _ => hμ j)

private lemma one_le_Wpoly {adj : α → α → Prop} [DecidableRel adj] {μ : α → ℚ}
    (hμ : ∀ v, 0 ≤ μ v) (A : Finset α) :
    1 ≤ Wpoly adj μ A := by
  simpa [Wpoly_empty] using Wpoly_mono (adj := adj) hμ (Finset.empty_subset A)

private lemma indepSets_insert_split {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {v : α} {S : Finset α} (hv : v ∉ S) :
    indepSets adj (insert v S) =
      indepSets adj S ∪ (indepSets adj (S \ N adj v)).image (insert v) ∧
    Disjoint (indepSets adj S) ((indepSets adj (S \ N adj v)).image (insert v)) := by
  constructor
  · ext J
    simp only [mem_indepSets, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hJsub, hJind⟩
      by_cases hvJ : v ∈ J
      · right
        refine ⟨J.erase v, ⟨?_, ?_⟩, Finset.insert_erase hvJ⟩
        · intro x hx
          rw [Finset.mem_sdiff, N, Finset.mem_filter]
          have hxJ := Finset.mem_of_mem_erase hx
          have hxv := Finset.ne_of_mem_erase hx
          refine ⟨(Finset.mem_insert.mp (hJsub hxJ)).resolve_left hxv, ?_⟩
          intro hnv
          exact hJind v hvJ x hxJ hnv.2
        · intro x hx y hy
          exact hJind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      · left
        refine ⟨?_, hJind⟩
        intro x hx
        exact (Finset.mem_insert.mp (hJsub hx)).resolve_left (fun h => hvJ (h ▸ hx))
    · rintro (⟨hJsub, hJind⟩ | ⟨K, ⟨hKsub, hKind⟩, rfl⟩)
      · exact ⟨hJsub.trans (Finset.subset_insert v S), hJind⟩
      · refine ⟨Finset.insert_subset_insert v (hKsub.trans Finset.sdiff_subset), ?_⟩
        intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hxK <;>
        rcases Finset.mem_insert.mp hy with rfl | hyK
        · exact hirr _
        · intro hadj
          exact (Finset.mem_sdiff.mp (hKsub hyK)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        · intro hadj
          exact (Finset.mem_sdiff.mp (hKsub hxK)).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm _ _ hadj⟩)
        · exact hKind x hxK y hyK
  · rw [Finset.disjoint_left]
    intro J hJ1 hJ2
    rw [Finset.mem_image] at hJ2
    obtain ⟨K, _, rfl⟩ := hJ2
    exact hv ((mem_indepSets.mp hJ1).1 (Finset.mem_insert_self v K))

private lemma Ipoly_insert {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (p : α → ℚ) {v : α} {S : Finset α} (hv : v ∉ S) :
    Ipoly adj p (insert v S) = Ipoly adj p S - p v * Ipoly adj p (S \ N adj v) := by
  obtain ⟨hsplit, hdisj⟩ := indepSets_insert_split hsymm hirr hv
  unfold Ipoly
  rw [hsplit, Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert v) (indepSets adj (S \ N adj v) : Set (Finset α)) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have hv1 : v ∉ K₁ := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK₁).1 h)).1
    have hv2 : v ∉ K₂ := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK₂).1 h)).1
    have := congrArg (fun T => T.erase v) heq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
  rw [Finset.sum_image hinj]
  have hsum :
      ∑ K ∈ indepSets adj (S \ N adj v), (-1 : ℚ) ^ (insert v K).card * ∏ j ∈ insert v K, p j =
        -(p v * ∑ K ∈ indepSets adj (S \ N adj v), (-1 : ℚ) ^ K.card * ∏ j ∈ K, p j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hvK : v ∉ K := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK).1 h)).1
    rw [Finset.card_insert_of_notMem hvK, Finset.prod_insert hvK, pow_succ]
    ring
  rw [hsum]
  ring

private lemma Wpoly_insert {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (μ : α → ℚ) {v : α} {S : Finset α} (hv : v ∉ S) :
    Wpoly adj μ (insert v S) = Wpoly adj μ S + μ v * Wpoly adj μ (S \ N adj v) := by
  obtain ⟨hsplit, hdisj⟩ := indepSets_insert_split hsymm hirr hv
  unfold Wpoly
  rw [hsplit, Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert v) (indepSets adj (S \ N adj v) : Set (Finset α)) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have hv1 : v ∉ K₁ := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK₁).1 h)).1
    have hv2 : v ∉ K₂ := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK₂).1 h)).1
    have := congrArg (fun T => T.erase v) heq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
  rw [Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun K hK => ?_
  have hvK : v ∉ K := fun h => hv (Finset.mem_sdiff.mp ((mem_indepSets.mp hK).1 h)).1
  rw [Finset.prod_insert hvK]

private lemma sdiff_Nplus_eq_erase_sdiff_N {adj : α → α → Prop} [DecidableRel adj]
    (S : Finset α) (v : α) :
    S \ Nplus adj v = S.erase v \ N adj v := by
  ext x
  simp only [Nplus, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
  tauto

private lemma Ipoly_eq_erase {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (p : α → ℚ) {v : α} {S : Finset α} (hv : v ∈ S) :
    Ipoly adj p S = Ipoly adj p (S.erase v) - p v * Ipoly adj p (S \ Nplus adj v) := by
  have h := Ipoly_insert hsymm hirr p (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv, ← sdiff_Nplus_eq_erase_sdiff_N] at h
  exact h

private lemma Wpoly_eq_erase {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (μ : α → ℚ) {v : α} {S : Finset α} (hv : v ∈ S) :
    Wpoly adj μ S = Wpoly adj μ (S.erase v) + μ v * Wpoly adj μ (S \ Nplus adj v) := by
  have h := Wpoly_insert hsymm hirr μ (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv, ← sdiff_Nplus_eq_erase_sdiff_N] at h
  exact h

/-- Elementary clique-aware positivity theorem for the alternating independence polynomial. -/
private lemma Ipoly_pos_and_bounds {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {p μ : α → ℚ} (hp : ∀ v, 0 ≤ p v) (hμ : ∀ v, 0 ≤ μ v)
    (hcond : ∀ v, p v * (1 + μ v) * Wpoly adj μ (N adj v) ≤ μ v) :
    ∀ S : Finset α,
      0 < Ipoly adj p S ∧
      (∀ v ∈ S, p v * Ipoly adj p (S \ Nplus adj v) ≤ μ v * Ipoly adj p S) ∧
      (∀ A ⊆ S, Ipoly adj p (S \ A) ≤ Wpoly adj μ A * Ipoly adj p S) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hSne : S.Nonempty
    · have hstep : ∀ v ∈ S,
          0 < Ipoly adj p S ∧ p v * Ipoly adj p (S \ Nplus adj v) ≤ μ v * Ipoly adj p S := by
        intro v hv
        have hScard : (S.erase v).card < k := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hv
        obtain ⟨hI', -, hW'⟩ := ih (S.erase v).card hScard (S.erase v) rfl
        have hsubA : S.erase v ∩ N adj v ⊆ S.erase v := Finset.inter_subset_left
        have hdiff_eq : S.erase v \ (S.erase v ∩ N adj v) = S \ Nplus adj v := by
          rw [sdiff_Nplus_eq_erase_sdiff_N]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_inter]
          tauto
        have hbound1 : Ipoly adj p (S \ Nplus adj v) ≤ Wpoly adj μ (N adj v) * Ipoly adj p (S.erase v) := by
          have h1 := hW' (S.erase v ∩ N adj v) hsubA
          rw [hdiff_eq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (Wpoly_mono hμ Finset.inter_subset_right) hI'.le)
        have hIeq : Ipoly adj p S = Ipoly adj p (S.erase v) - p v * Ipoly adj p (S \ Nplus adj v) :=
          Ipoly_eq_erase hsymm hirr p hv
        have h1μ : 0 < 1 + μ v := by linarith [hμ v]
        have hkey : (1 + μ v) * (p v * Ipoly adj p (S \ Nplus adj v)) ≤ μ v * Ipoly adj p (S.erase v) := by
          calc (1 + μ v) * (p v * Ipoly adj p (S \ Nplus adj v))
              = (p v * (1 + μ v)) * Ipoly adj p (S \ Nplus adj v) := by ring
            _ ≤ (p v * (1 + μ v)) * (Wpoly adj μ (N adj v) * Ipoly adj p (S.erase v)) :=
                mul_le_mul_of_nonneg_left hbound1 (mul_nonneg (hp v) h1μ.le)
            _ = (p v * (1 + μ v) * Wpoly adj μ (N adj v)) * Ipoly adj p (S.erase v) := by ring
            _ ≤ μ v * Ipoly adj p (S.erase v) := mul_le_mul_of_nonneg_right (hcond v) hI'.le
        constructor
        · have hpos : 0 < (1 + μ v) * Ipoly adj p S := by nlinarith
          nlinarith
        · nlinarith
      obtain ⟨v₀, hv₀⟩ := hSne
      have hIpos : 0 < Ipoly adj p S := (hstep v₀ hv₀).1
      have hratio : ∀ v ∈ S, p v * Ipoly adj p (S \ Nplus adj v) ≤ μ v * Ipoly adj p S :=
        fun v hv => (hstep v hv).2
      refine ⟨hIpos, hratio, ?_⟩
      intro A hAS
      induction hAcard : A.card using Nat.strong_induction_on generalizing A with
      | h m ihA =>
        by_cases hAne : A.Nonempty
        · obtain ⟨v, hvA⟩ := hAne
          have hvS : v ∈ S := hAS hvA
          let A' := A.erase v
          have hA'sub : A' ⊆ S := (Finset.erase_subset v A).trans hAS
          have hA'card : A'.card < m := by
            rw [← hAcard]; exact Finset.card_erase_lt_of_mem hvA
          have hIH_A' : Ipoly adj p (S \ A') ≤ Wpoly adj μ A' * Ipoly adj p S :=
            ihA A'.card hA'card A' hA'sub rfl
          have hvSA' : v ∈ S \ A' := Finset.mem_sdiff.mpr ⟨hvS, Finset.notMem_erase v A⟩
          have herase_eq : (S \ A').erase v = S \ A := by
            ext x
            simp only [A', Finset.mem_erase, Finset.mem_sdiff]
            by_cases hxv : x = v <;> simp [hxv, hvA]
          have hNplus_eq : (S \ A') \ Nplus adj v = (S \ Nplus adj v) \ (A \ Nplus adj v) := by
            ext x
            simp only [A', Finset.mem_sdiff, Finset.mem_erase, Nplus, Finset.mem_insert]
            by_cases hxv : x = v <;> by_cases hxN : x ∈ N adj v <;> simp [hxv, hxN]
          have hI_split : Ipoly adj p (S \ A) =
              Ipoly adj p (S \ A') + p v * Ipoly adj p ((S \ Nplus adj v) \ (A \ Nplus adj v)) := by
            have h := Ipoly_eq_erase hsymm hirr p hvSA'
            rw [herase_eq, hNplus_eq] at h
            linarith
          have hS1_card : (S \ Nplus adj v).card < k := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have : v ∈ S \ Nplus adj v := heq.symm ▸ hvS
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self v _)
          have hA1_sub : A \ Nplus adj v ⊆ S \ Nplus adj v := Finset.sdiff_subset_sdiff hAS subset_rfl
          obtain ⟨-, -, hW_S1⟩ := ih (S \ Nplus adj v).card hS1_card (S \ Nplus adj v) rfl
          have hbound2 : Ipoly adj p ((S \ Nplus adj v) \ (A \ Nplus adj v)) ≤
              Wpoly adj μ (A \ Nplus adj v) * Ipoly adj p (S \ Nplus adj v) :=
            hW_S1 (A \ Nplus adj v) hA1_sub
          have hW_nn : 0 ≤ Wpoly adj μ (A \ Nplus adj v) := (one_le_Wpoly hμ _).trans' zero_le_one
          have hmul2 : p v * Ipoly adj p ((S \ Nplus adj v) \ (A \ Nplus adj v)) ≤
              μ v * Wpoly adj μ (A \ Nplus adj v) * Ipoly adj p S := by
            calc p v * Ipoly adj p ((S \ Nplus adj v) \ (A \ Nplus adj v))
                ≤ p v * (Wpoly adj μ (A \ Nplus adj v) * Ipoly adj p (S \ Nplus adj v)) :=
                  mul_le_mul_of_nonneg_left hbound2 (hp v)
              _ = Wpoly adj μ (A \ Nplus adj v) * (p v * Ipoly adj p (S \ Nplus adj v)) := by ring
              _ ≤ Wpoly adj μ (A \ Nplus adj v) * (μ v * Ipoly adj p S) :=
                  mul_le_mul_of_nonneg_left (hratio v hvS) hW_nn
              _ = μ v * Wpoly adj μ (A \ Nplus adj v) * Ipoly adj p S := by ring
          have hW_split : Wpoly adj μ A = Wpoly adj μ A' + μ v * Wpoly adj μ (A \ Nplus adj v) :=
            Wpoly_eq_erase hsymm hirr μ hvA
          rw [hI_split, hW_split]
          linarith
        · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
          subst hAempty
          simp [Wpoly_empty]
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      subst hSempty
      refine ⟨by simp [Ipoly_empty], fun _ h => absurd h (Finset.notMem_empty _), fun A hA => ?_⟩
      have hAempty : A = ∅ := Finset.subset_empty.mp hA
      subst hAempty
      simp [Ipoly_empty, Wpoly_empty]

/-- Shearer's lemma on a finite probability space `Ω`. -/
private lemma shearer_lemma {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hΩ : 0 < Fintype.card Ω)
    {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (E : α → Finset Ω)
    (hdep : ∀ (i : α) (S : Finset α), Disjoint S (Nplus adj i) →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
        (Fintype.card Ω : ℚ) ≤
      (((E i).card : ℚ) / (Fintype.card Ω : ℚ)) *
        (((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
          (Fintype.card Ω : ℚ)))
    (hIpos : ∀ S : Finset α,
      0 < Ipoly adj (fun i => ((E i).card : ℚ) / (Fintype.card Ω : ℚ)) S) :
    ∃ ω : Ω, ∀ i : α, ω ∉ E i := by
  let p : α → ℚ := fun i => ((E i).card : ℚ) / (Fintype.card Ω : ℚ)
  let Z : Finset α → ℚ := fun S =>
    ((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℚ) / (Fintype.card Ω : ℚ)
  have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by exact_mod_cast hΩ
  have hZ_empty : Z ∅ = 1 := by
    simp [Z, hΩpos.ne']
  have hmain : ∀ S : Finset α, ∀ A ⊆ S,
      Z A * Ipoly adj p S ≤ Z S * Ipoly adj p A := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h k ih =>
      intro A hAS
      by_cases hEq : A = S
      · subst hEq; exact le_rfl
      · have hne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun hSA => hEq (hAS.antisymm hSA))
        obtain ⟨i, hi⟩ := hne
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
        let S' := S.erase i
        have hS'card : S'.card < k := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hiS
        have hAS' : A ⊆ S' := Finset.subset_erase.mpr ⟨hAS, hiA⟩
        have hIH_A : Z A * Ipoly adj p S' ≤ Z S' * Ipoly adj p A :=
          ih S'.card hS'card S' rfl A hAS'
        have hIH_empty : Z ∅ * Ipoly adj p S' ≤ Z S' * Ipoly adj p ∅ :=
          ih S'.card hS'card S' rfl ∅ (Finset.empty_subset S')
        have hZS'_pos : 0 < Z S' := by
          rw [hZ_empty, Ipoly_empty, one_mul, mul_one] at hIH_empty
          exact (hIpos S').trans_le hIH_empty
        have hIH_N : Z (S' \ N adj i) * Ipoly adj p S' ≤ Z S' * Ipoly adj p (S' \ N adj i) :=
          ih S'.card hS'card S' rfl (S' \ N adj i) Finset.sdiff_subset
        have hZ_diff : Z S' - Z S ≤ p i * Z (S' \ N adj i) := by
          let U_S' := Finset.univ.filter (fun ω : Ω => ∀ j ∈ S', ω ∉ E j)
          let U_S := Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)
          let U_bad := Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S', ω ∉ E j)
          have hpart : U_S' = U_S ∪ U_bad := by
            ext ω
            simp only [U_S', U_S, U_bad, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union]
            constructor
            · intro h
              by_cases hiω : ω ∈ E i
              · exact Or.inr ⟨hiω, h⟩
              · left
                intro j hj
                by_cases hji : j = i
                · exact hji ▸ hiω
                · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
            · rintro (h | ⟨_, h⟩)
              · exact fun j hj => h j (Finset.mem_of_mem_erase hj)
              · exact h
          have hdisj_U : Disjoint U_S U_bad := by
            rw [Finset.disjoint_left]
            intro ω h1 h2
            exact (Finset.mem_filter.mp h1).2 i hiS (Finset.mem_filter.mp h2).2.1
          have hcard_eq : U_S'.card = U_S.card + U_bad.card := by
            rw [hpart, Finset.card_union_of_disjoint hdisj_U]
          have hsub_bad : U_bad ⊆ Finset.univ.filter
              (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S' \ N adj i, ω ∉ E j) := by
            intro ω hω
            simp only [U_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
            exact ⟨hω.1, fun j hj => hω.2 j (Finset.mem_sdiff.mp hj).1⟩
          have hdisj_N : Disjoint (S' \ N adj i) (Nplus adj i) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            rw [Finset.mem_sdiff] at hj1
            rw [Nplus, Finset.mem_insert] at hj2
            rcases hj2 with rfl | hjN
            · exact Finset.notMem_erase j S hj1.1
            · exact hj1.2 hjN
          have hbad_le : (U_bad.card : ℚ) / (Fintype.card Ω : ℚ) ≤ p i * Z (S' \ N adj i) := by
            have h1 : (U_bad.card : ℚ) / (Fintype.card Ω : ℚ) ≤
                ((Finset.univ.filter
                  (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S' \ N adj i, ω ∉ E j)).card : ℚ) /
                  (Fintype.card Ω : ℚ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_bad) hΩpos.le
            exact h1.trans (hdep i (S' \ N adj i) hdisj_N)
          have hdiff_eq : Z S' - Z S = (U_bad.card : ℚ) / (Fintype.card Ω : ℚ) := by
            dsimp [Z]
            change (U_S'.card : ℚ) / (Fintype.card Ω : ℚ) -
              (U_S.card : ℚ) / (Fintype.card Ω : ℚ) = _
            rw [hcard_eq]
            push_cast
            ring
          linarith
        have hI_split : Ipoly adj p S = Ipoly adj p S' - p i * Ipoly adj p (S' \ N adj i) := by
          have h := Ipoly_eq_erase hsymm hirr p hiS
          rwa [sdiff_Nplus_eq_erase_sdiff_N] at h
        have hp_nn : 0 ≤ p i := div_nonneg (Nat.cast_nonneg _) hΩpos.le
        have hI'_pos : 0 < Ipoly adj p S' := hIpos S'
        have hstep : Z S' * Ipoly adj p S ≤ Z S * Ipoly adj p S' := by
          have h1 : (Z S' - Z S) * Ipoly adj p S' ≤ p i * (Z (S' \ N adj i) * Ipoly adj p S') := by
            have := mul_le_mul_of_nonneg_right hZ_diff hI'_pos.le
            linarith
          have h2 : p i * (Z (S' \ N adj i) * Ipoly adj p S') ≤
              p i * (Z S' * Ipoly adj p (S' \ N adj i)) :=
            mul_le_mul_of_nonneg_left hIH_N hp_nn
          rw [hI_split]
          linarith
        have hIA_pos : 0 < Ipoly adj p A := hIpos A
        have hIS_pos : 0 < Ipoly adj p S := hIpos S
        have hprod : (Z A * Ipoly adj p S) * (Z S' * Ipoly adj p S') ≤
            (Z S * Ipoly adj p A) * (Z S' * Ipoly adj p S') := by
          have hZA_nn : 0 ≤ Z A := div_nonneg (Nat.cast_nonneg _) hΩpos.le
          have hLHS_nn : 0 ≤ Z A * Ipoly adj p S' := mul_nonneg hZA_nn hI'_pos.le
          have hRHS_nn : 0 ≤ Z S' * Ipoly adj p S := mul_nonneg hZS'_pos.le hIS_pos.le
          calc (Z A * Ipoly adj p S) * (Z S' * Ipoly adj p S')
              = (Z A * Ipoly adj p S') * (Z S' * Ipoly adj p S) := by ring
            _ ≤ (Z S' * Ipoly adj p A) * (Z S * Ipoly adj p S') :=
                mul_le_mul hIH_A hstep hRHS_nn (mul_nonneg hZS'_pos.le hIA_pos.le)
            _ = (Z S * Ipoly adj p A) * (Z S' * Ipoly adj p S') := by ring
        exact le_of_mul_le_mul_right hprod (mul_pos hZS'_pos hI'_pos)
  have huniv := hmain Finset.univ ∅ (Finset.empty_subset _)
  rw [hZ_empty, Ipoly_empty, one_mul, mul_one] at huniv
  have hZpos : 0 < Z Finset.univ := (hIpos Finset.univ).trans_le huniv
  have hcard_pos : 0 < (Finset.univ.filter (fun ω : Ω => ∀ j ∈ (Finset.univ : Finset α), ω ∉ E j)).card := by
    by_contra h
    have h0 : (Finset.univ.filter (fun ω : Ω => ∀ j ∈ (Finset.univ : Finset α), ω ∉ E j)).card = 0 := by omega
    dsimp [Z] at hZpos
    rw [h0] at hZpos
    norm_num at hZpos
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨ω, fun i => (Finset.mem_filter.mp hω).2 i (Finset.mem_univ i)⟩

/-- Clique-cover upper bound for `Wpoly` when `A` is covered by two cliques `C₁, C₂`. -/
private lemma Wpoly_le_of_two_cliques {adj : α → α → Prop} [DecidableRel adj]
    {μ : α → ℚ} (hμ : ∀ v, 0 ≤ μ v) {A C₁ C₂ : Finset α}
    (hcov : A ⊆ C₁ ∪ C₂)
    (hC₁ : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → adj x y)
    (hC₂ : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≠ y → adj x y) :
    Wpoly adj μ A ≤ (1 + ∑ x ∈ C₁, μ x) * (1 + ∑ y ∈ C₂, μ y) := by
  let D₁ := C₁
  let D₂ := C₂ \ C₁
  have hdisjD : Disjoint D₁ D₂ := Finset.disjoint_sdiff
  have hDcov : A ⊆ D₁ ∪ D₂ := by
    intro x hx
    have h := hcov hx
    rw [Finset.mem_union] at h ⊢
    by_cases hx1 : x ∈ C₁
    · exact Or.inl hx1
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h.resolve_left hx1, hx1⟩)
  let T₁ : Finset (Finset α) := insert ∅ (D₁.image (fun x => ({x} : Finset α)))
  let T₂ : Finset (Finset α) := insert ∅ (D₂.image (fun y => ({y} : Finset α)))
  have hsumT : ∀ D : Finset α,
      ∑ K ∈ insert (∅ : Finset α) (D.image (fun x => ({x} : Finset α))), ∏ j ∈ K, μ j =
        1 + ∑ x ∈ D, μ x := by
    intro D
    have hnot : (∅ : Finset α) ∉ D.image (fun x => ({x} : Finset α)) := by
      simp
    rw [Finset.sum_insert hnot, Finset.prod_empty]
    congr 1
    rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
    simp
  have hmaps : ∀ J ∈ indepSets adj A, (J ∩ D₁, J ∩ D₂) ∈ T₁ ×ˢ T₂ := by
    intro J hJ
    obtain ⟨hJA, hJind⟩ := mem_indepSets.mp hJ
    rw [Finset.mem_product]
    constructor
    · by_cases hne : (J ∩ D₁).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have huniq : J ∩ D₁ = {x} := by
          ext y
          simp only [Finset.mem_singleton]
          constructor
          · intro hy
            by_contra hyx
            exact hJind y (Finset.mem_inter.mp hy).1 x (Finset.mem_inter.mp hx).1
              (hC₁ y (Finset.mem_inter.mp hy).2 x (Finset.mem_inter.mp hx).2 hyx)
          · rintro rfl; exact hx
        rw [huniq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Finset.mem_insert_self _ _
    · by_cases hne : (J ∩ D₂).Nonempty
      · obtain ⟨y, hy⟩ := hne
        have huniq : J ∩ D₂ = {y} := by
          ext z
          simp only [Finset.mem_singleton]
          constructor
          · intro hz
            by_contra hzy
            exact hJind z (Finset.mem_inter.mp hz).1 y (Finset.mem_inter.mp hy).1
              (hC₂ z (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1
                y (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1 hzy)
          · rintro rfl; exact hy
        rw [huniq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hy).2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Finset.mem_insert_self _ _
  have hsplitJ : ∀ J ∈ indepSets adj A, J = (J ∩ D₁) ∪ (J ∩ D₂) := by
    intro J hJ
    have hJA := (mem_indepSets.mp hJ).1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hDcov (hJA hx)) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hinj : Set.InjOn (fun J : Finset α => (J ∩ D₁, J ∩ D₂)) (indepSets adj A : Set (Finset α)) := by
    intro J₁ hJ₁ J₂ hJ₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rw [hsplitJ J₁ hJ₁, hsplitJ J₂ hJ₂, h1, h2]
  have hprod_eq : ∀ J ∈ indepSets adj A,
      ∏ j ∈ J, μ j = (∏ j ∈ J ∩ D₁, μ j) * (∏ j ∈ J ∩ D₂, μ j) := by
    intro J hJ
    conv_lhs => rw [hsplitJ J hJ]
    exact Finset.prod_union (hdisjD.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hle1 : Wpoly adj μ A ≤ ∑ p ∈ T₁ ×ˢ T₂, (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j) := by
    unfold Wpoly
    calc ∑ J ∈ indepSets adj A, ∏ j ∈ J, μ j
        = ∑ J ∈ indepSets adj A, (∏ j ∈ J ∩ D₁, μ j) * (∏ j ∈ J ∩ D₂, μ j) :=
          Finset.sum_congr rfl hprod_eq
      _ = ∑ p ∈ (indepSets adj A).image (fun J => (J ∩ D₁, J ∩ D₂)),
            (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j) :=
          (Finset.sum_image (f := fun p : Finset α × Finset α =>
            (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j)) hinj).symm
      _ ≤ ∑ p ∈ T₁ ×ˢ T₂, (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hp
            exact hmaps J hJ
          · intro p _ _
            exact mul_nonneg (Finset.prod_nonneg fun j _ => hμ j) (Finset.prod_nonneg fun j _ => hμ j)
  have hprod_sum : ∑ p ∈ T₁ ×ˢ T₂, (∏ j ∈ p.1, μ j) * (∏ j ∈ p.2, μ j) =
      (1 + ∑ x ∈ D₁, μ x) * (1 + ∑ y ∈ D₂, μ y) := by
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, hsumT D₁, hsumT D₂]
  have hD₂_le : ∑ y ∈ D₂, μ y ≤ ∑ y ∈ C₂, μ y :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun y _ _ => hμ y)
  have hD₁_nn : 0 ≤ 1 + ∑ x ∈ D₁, μ x := by
    linarith [Finset.sum_nonneg (s := D₁) (fun x _ => hμ x)]
  calc Wpoly adj μ A
      ≤ (1 + ∑ x ∈ D₁, μ x) * (1 + ∑ y ∈ D₂, μ y) := hprod_sum ▸ hle1
    _ ≤ (1 + ∑ x ∈ C₁, μ x) * (1 + ∑ y ∈ C₂, μ y) :=
        mul_le_mul_of_nonneg_left (by linarith) hD₁_nn

/-- Combined Clique-Aware LLL: if `p(v) * (1 + μ(v)) * W(N(v)) ≤ μ(v)` for all `v`, then
some outcome `ω : Ω` avoids all bad events `E i`. -/
private lemma clique_aware_lll {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hΩ : 0 < Fintype.card Ω)
    {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (E : α → Finset Ω) (μ : α → ℚ) (hμ : ∀ v, 0 ≤ μ v)
    (hdep : ∀ (i : α) (S : Finset α), Disjoint S (Nplus adj i) →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
        (Fintype.card Ω : ℚ) ≤
        (((E i).card : ℚ) / (Fintype.card Ω : ℚ)) *
          (((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℚ) /
            (Fintype.card Ω : ℚ)))
    (hcond : ∀ v, (((E v).card : ℚ) / (Fintype.card Ω : ℚ)) * (1 + μ v) *
      Wpoly adj μ (N adj v) ≤ μ v) :
    ∃ ω : Ω, ∀ i : α, ω ∉ E i := by
  have hp : ∀ v, 0 ≤ ((E v).card : ℚ) / (Fintype.card Ω : ℚ) := fun v =>
    div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hΩ.le)
  exact shearer_lemma hΩ hsymm hirr E hdep
    (fun S => (Ipoly_pos_and_bounds hsymm hirr hp hμ hcond S).1)

end CliqueAwareLLL

section ProductSpace

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Splitting a function space `U → Fin m` along a finset `S` and its complement. -/
private def splitEquiv (S : Finset U) (m : ℕ) :
    (U → Fin m) ≃ (S → Fin m) × (↥(Sᶜ : Finset U) → Fin m) where
  toFun ω := (fun u => ω u.1, fun u => ω u.1)
  invFun p u := if h : u ∈ S then p.1 ⟨u, h⟩ else p.2 ⟨u, Finset.mem_compl.mpr h⟩
  left_inv ω := by
    funext u
    by_cases h : u ∈ S <;> simp [h]
  right_inv p := by
    ext ⟨u, hu⟩
    · simp [hu]
    · have hnot : u ∉ S := Finset.mem_compl.mp hu
      simp [hnot]

/-- Events supported on disjoint coordinate sets in `U → Fin m` are independent. -/
private lemma card_filter_and_of_disjoint_support {m : ℕ} {S₁ S₂ : Finset U}
    (hdisj : Disjoint S₁ S₂)
    (P Q : (U → Fin m) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ ω₁ ω₂, (∀ u ∈ S₁, ω₁ u = ω₂ u) → (P ω₁ ↔ P ω₂))
    (hQ : ∀ ω₁ ω₂, (∀ u ∈ S₂, ω₁ u = ω₂ u) → (Q ω₁ ↔ Q ω₂)) :
    (Finset.univ.filter (fun ω : U → Fin m => P ω ∧ Q ω)).card * Fintype.card (U → Fin m) =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  let e := splitEquiv S₁ m
  by_cases hm : 0 < m
  · let z₂ : ↥(S₁ᶜ : Finset U) → Fin m := fun _ => ⟨0, hm⟩
    let z₁ : S₁ → Fin m := fun _ => ⟨0, hm⟩
    let P₁ : (S₁ → Fin m) → Prop := fun x => P (e.symm (x, z₂))
    let Q₂ : (↥(S₁ᶜ : Finset U) → Fin m) → Prop := fun y => Q (e.symm (z₁, y))
    have hP_iff : ∀ ω : U → Fin m, P ω ↔ P₁ (e ω).1 := by
      intro ω
      apply hP
      intro u hu
      simp [e, splitEquiv, hu]
    have hQ_iff : ∀ ω : U → Fin m, Q ω ↔ Q₂ (e ω).2 := by
      intro ω
      apply hQ
      intro u hu
      have hnot : u ∉ S₁ := Finset.disjoint_right.mp hdisj hu
      simp [e, splitEquiv, hnot]
    have hcard_PQ : (Finset.univ.filter (fun ω => P ω ∧ Q ω)).card =
        (Finset.univ.filter P₁).card * (Finset.univ.filter Q₂).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (hP_iff ω).mp hω.2.1⟩,
          ⟨Finset.mem_univ _, (hQ_iff ω).mp hω.2.2⟩⟩
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
        · exact (hP_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp.1.2)
        · exact (hQ_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp.2.2)
    have hcard_P : (Finset.univ.filter P).card =
        (Finset.univ.filter P₁).card * Fintype.card (↥(S₁ᶜ : Finset U) → Fin m) := by
      rw [← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP_iff ω).mp hω.2⟩,
          Finset.mem_univ _⟩
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        exact (hP_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp.1.2)
    have hcard_Q : (Finset.univ.filter Q).card =
        Fintype.card (S₁ → Fin m) * (Finset.univ.filter Q₂).card := by
      rw [← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_iff ω).mp hω.2⟩⟩
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        exact (hQ_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp.2.2)
    have hcard_Ω : Fintype.card (U → Fin m) =
        Fintype.card (S₁ → Fin m) * Fintype.card (↥(S₁ᶜ : Finset U) → Fin m) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    rw [hcard_PQ, hcard_P, hcard_Q, hcard_Ω]
    ring
  · have hm0 : m = 0 := by omega
    subst hm0
    by_cases hU : IsEmpty U
    · have : Unique (U → Fin 0) := inferInstance
      have hcard1 : Fintype.card (U → Fin 0) = 1 := Fintype.card_unique
      rw [hcard1, mul_one, Finset.univ_unique]
      by_cases hP0 : P default <;> by_cases hQ0 : Q default <;>
        simp [Finset.filter_singleton, hP0, hQ0]
    · rw [not_isEmpty_iff] at hU
      obtain ⟨u₀⟩ := hU
      have : IsEmpty (U → Fin 0) := ⟨fun f => (f u₀).elim0⟩
      simp [Fintype.card_eq_zero]

/-- Counting a two-coordinate event on `U → Fin m`. -/
private lemma card_filter_two_coords {m : ℕ} {u₁ u₂ : U} (hne : u₁ ≠ u₂)
    (R : Fin m → Fin m → Prop) [∀ a b, Decidable (R a b)] :
    (Finset.univ.filter (fun ω : U → Fin m => R (ω u₁) (ω u₂))).card * (m * m) =
      (Finset.univ.filter (fun p : Fin m × Fin m => R p.1 p.2)).card * Fintype.card (U → Fin m) := by
  let S : Finset U := {u₁, u₂}
  let e := splitEquiv S m
  let e2 : (S → Fin m) ≃ Fin m × Fin m :=
    { toFun := fun f => (f ⟨u₁, by simp [S]⟩, f ⟨u₂, by simp [S]⟩)
      invFun := fun p u => if u.1 = u₁ then p.1 else p.2
      left_inv := fun f => by
        funext ⟨u, hu⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun p => by
        ext <;> simp [hne.symm] }
  let e' : (U → Fin m) ≃ (Fin m × Fin m) × (↥(Sᶜ : Finset U) → Fin m) :=
    e.trans (Equiv.prodCongr e2 (Equiv.refl _))
  have hcard_Ω : Fintype.card (U → Fin m) = (m * m) * Fintype.card (↥(Sᶜ : Finset U) → Fin m) := by
    rw [Fintype.card_congr e', Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have hcard_R : (Finset.univ.filter (fun ω : U → Fin m => R (ω u₁) (ω u₂))).card =
      (Finset.univ.filter (fun p : Fin m × Fin m => R p.1 p.2)).card *
        Fintype.card (↥(Sᶜ : Finset U) → Fin m) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => e' ω) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter] at hω
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω.2⟩,
        Finset.mem_univ _⟩
    · intro ω₁ _ ω₂ _ h; exact e'.injective h
    · intro q hq
      rw [Finset.mem_product, Finset.mem_filter] at hq
      refine ⟨e'.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e'.apply_symm_apply q⟩
      have h1 : e'.symm q u₁ = q.1.1 := by simp [e', e, e2, splitEquiv, S]
      have h2 : e'.symm q u₂ = q.1.2 := by simp [e', e, e2, splitEquiv, S, hne.symm]
      rw [h1, h2]
      exact hq.1.2
  rw [hcard_R, hcard_Ω]
  ring

end ProductSpace

section MainProof

private def edgeLabel {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (e : G.edgeSet → Fin (d + 1)) (z v : V) : Fin (d + 1) :=
  if h : G.Adj z v then e ⟨s(z, v), G.mem_edgeSet.mpr h⟩ else 0

private lemma edgeLabel_inj {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (z w₁ w₂ : V) (h1 : G.Adj z w₁) (h2 : G.Adj z w₂)
    (heq : edgeLabel G e z w₁ = edgeLabel G e z w₂) : w₁ = w₂ := by
  by_contra hne
  have hedge_ne : (⟨s(z, w₁), G.mem_edgeSet.mpr h1⟩ : G.edgeSet) ≠
      ⟨s(z, w₂), G.mem_edgeSet.mpr h2⟩ := by
    intro h
    have hs := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨_, hww⟩ | ⟨hzw, _⟩
    · exact hne hww
    · exact G.ne_of_adj h2 hzw
  have hmeet : ∃ v, v ∈ (⟨s(z, w₁), G.mem_edgeSet.mpr h1⟩ : G.edgeSet).val ∧
      v ∈ (⟨s(z, w₂), G.mem_edgeSet.mpr h2⟩ : G.edgeSet).val :=
    ⟨z, Sym2.mem_mk_left z w₁, Sym2.mem_mk_left z w₂⟩
  have hcol_ne := he _ _ hedge_ne hmeet
  simp only [edgeLabel, dif_pos h1, dif_pos h2] at heq
  exact hcol_ne heq

private lemma edgeLabel_symm {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (e : G.edgeSet → Fin (d + 1)) {z w : V} (h : G.Adj z w) :
    edgeLabel G e z w = edgeLabel G e w z := by
  simp only [edgeLabel, dif_pos h, dif_pos h.symm]
  congr 1
  exact Subtype.ext Sym2.eq_swap

private abbrev Uncol {V : Type} {d : ℕ} (old : V → Option (Fin (d + 1))) : Type :=
  {v : V // old v = none}

private abbrev Idx1 {V : Type} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    (old : V → Option (Fin (d + 1)))
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old))) : Type :=
  {p : Uncol old × Uncol old // G.Adj p.1.1 p.2.1 ∧ ord p.1 < ord p.2}

private abbrev Idx2 {V : Type} [Fintype V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet → Fin (d + 1)) (old : V → Option (Fin (d + 1))) (r : ℕ)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1)) : Type :=
  {t : V × Uncol old × Uncol old //
    G.Adj t.1 t.2.1.1 ∧ G.Adj t.1 t.2.2.1 ∧ ord t.2.1 < ord t.2.2 ∧
    (∃ i : Fin (8 * r), lists t.2.1 i = edgeLabel G e t.1 t.2.1.1) ∧
    (∃ j : Fin (8 * r), lists t.2.2 j = edgeLabel G e t.1 t.2.2.1)}

private def evSupp {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1)) :
    Idx1 G old ord ⊕ Idx2 G e old r ord lists → Finset (Uncol old)
  | Sum.inl p => {p.1.1, p.1.2}
  | Sum.inr t => {t.1.2.1, t.1.2.2}

private def evAdj {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (a b : Idx1 G old ord ⊕ Idx2 G e old r ord lists) : Prop :=
  a ≠ b ∧ (evSupp G e old r ord lists a ∩ evSupp G e old r ord lists b).Nonempty

private def evSet {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1)) :
    Idx1 G old ord ⊕ Idx2 G e old r ord lists → Finset (Uncol old → Fin (8 * r))
  | Sum.inl p => Finset.univ.filter (fun ω => lists p.1.1 (ω p.1.1) = lists p.1.2 (ω p.1.2))
  | Sum.inr t => Finset.univ.filter (fun ω =>
      lists t.1.2.1 (ω t.1.2.1) = edgeLabel G e t.1.1 t.1.2.1.1 ∧
      lists t.1.2.2 (ω t.1.2.2) = edgeLabel G e t.1.1 t.1.2.2.1)

private def evWeight {V : Type} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1)) :
    Idx1 G old ord ⊕ Idx2 G e old r ord lists → ℚ
  | Sum.inl _ => 1 / (2 * (r : ℚ))
  | Sum.inr _ => 1 / (16 * (r : ℚ) ^ 2)

private lemma evSet_dep_supp {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (x : Idx1 G old ord ⊕ Idx2 G e old r ord lists)
    (ω₁ ω₂ : Uncol old → Fin (8 * r))
    (hEq : ∀ u ∈ evSupp G e old r ord lists x, ω₁ u = ω₂ u) :
    ω₁ ∈ evSet G e old r ord lists x ↔ ω₂ ∈ evSet G e old r ord lists x := by
  cases x with
  | inl p =>
    have h1 : ω₁ p.1.1 = ω₂ p.1.1 := hEq p.1.1 (by simp [evSupp])
    have h2 : ω₁ p.1.2 = ω₂ p.1.2 := hEq p.1.2 (by simp [evSupp])
    simp [evSet, h1, h2]
  | inr t =>
    have h1 : ω₁ t.1.2.1 = ω₂ t.1.2.1 := hEq t.1.2.1 (by simp [evSupp])
    have h2 : ω₁ t.1.2.2 = ω₂ t.1.2.2 := hEq t.1.2.2 (by simp [evSupp])
    simp [evSet, h1, h2]

private lemma evSet_dep_cond {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ) (hr : 0 < r)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (i : Idx1 G old ord ⊕ Idx2 G e old r ord lists)
    (S : Finset (Idx1 G old ord ⊕ Idx2 G e old r ord lists))
    (hdisj : Disjoint S (Nplus (evAdj G e old r ord lists) i)) :
    ((Finset.univ.filter (fun ω : Uncol old → Fin (8 * r) =>
        ω ∈ evSet G e old r ord lists i ∧ ∀ j ∈ S, ω ∉ evSet G e old r ord lists j)).card : ℚ) /
      (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) ≤
    (((evSet G e old r ord lists i).card : ℚ) / (Fintype.card (Uncol old → Fin (8 * r)) : ℚ)) *
      (((Finset.univ.filter (fun ω : Uncol old → Fin (8 * r) =>
          ∀ j ∈ S, ω ∉ evSet G e old r ord lists j)).card : ℚ) /
        (Fintype.card (Uncol old → Fin (8 * r)) : ℚ)) := by
  have hΩpos : 0 < Fintype.card (Uncol old → Fin (8 * r)) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (by omega)
  have hΩQ : (0 : ℚ) < (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) := by exact_mod_cast hΩpos
  have hdisj_supp : Disjoint (evSupp G e old r ord lists i)
      (S.biUnion (evSupp G e old r ord lists)) := by
    rw [Finset.disjoint_left]
    intro u hui huS
    obtain ⟨j, hjS, huj⟩ := Finset.mem_biUnion.mp huS
    have hnot : j ∉ Nplus (evAdj G e old r ord lists) i := Finset.disjoint_left.mp hdisj hjS
    rw [Nplus, Finset.mem_insert, N, Finset.mem_filter] at hnot
    push Not at hnot
    have hne : i ≠ j := fun h => hnot.1 h.symm
    exact hnot.2 (Finset.mem_univ j) ⟨hne, ⟨u, Finset.mem_inter.mpr ⟨hui, huj⟩⟩⟩
  have hQ_supp : ∀ ω₁ ω₂ : Uncol old → Fin (8 * r),
      (∀ u ∈ S.biUnion (evSupp G e old r ord lists), ω₁ u = ω₂ u) →
      ((∀ j ∈ S, ω₁ ∉ evSet G e old r ord lists j) ↔ (∀ j ∈ S, ω₂ ∉ evSet G e old r ord lists j)) := by
    intro ω₁ ω₂ hEq
    constructor <;> intro h j hj hmem
    · exact h j hj ((evSet_dep_supp G e old r ord lists j ω₁ ω₂
        (fun u hu => hEq u (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩))).mpr hmem)
    · exact h j hj ((evSet_dep_supp G e old r ord lists j ω₁ ω₂
        (fun u hu => hEq u (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩))).mp hmem)
  have hind := card_filter_and_of_disjoint_support hdisj_supp
    (fun ω : Uncol old → Fin (8 * r) => ω ∈ evSet G e old r ord lists i)
    (fun ω : Uncol old → Fin (8 * r) => ∀ j ∈ S, ω ∉ evSet G e old r ord lists j)
    (evSet_dep_supp G e old r ord lists i) hQ_supp
  have hfiltE : Finset.univ.filter (fun ω : Uncol old → Fin (8 * r) =>
      ω ∈ evSet G e old r ord lists i) = evSet G e old r ord lists i := by
    ext ω; simp
  rw [hfiltE] at hind
  have hindQ : ((Finset.univ.filter (fun ω : Uncol old → Fin (8 * r) =>
      ω ∈ evSet G e old r ord lists i ∧ ∀ j ∈ S, ω ∉ evSet G e old r ord lists j)).card : ℚ) *
      (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) =
      ((evSet G e old r ord lists i).card : ℚ) *
        ((Finset.univ.filter (fun ω : Uncol old → Fin (8 * r) =>
          ∀ j ∈ S, ω ∉ evSet G e old r ord lists j)).card : ℚ) := by
    exact_mod_cast hind
  apply le_of_eq
  field_simp [hΩQ.ne']
  linarith

private lemma prob_type1 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ) (hr : 0 < r)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (q : Idx1 G old ord) :
    ((evSet G e old r ord lists (Sum.inl q)).card : ℚ) /
      (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) ≤ 1 / (8 * (r : ℚ)) := by
  have hΩpos : 0 < Fintype.card (Uncol old → Fin (8 * r)) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (by omega)
  have hΩQ : (0 : ℚ) < (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) := by exact_mod_cast hΩpos
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hne : q.1.1 ≠ q.1.2 := fun h => ne_of_lt q.2.2 (congrArg ord h)
  have hcnt := card_filter_two_coords hne
    (fun a b : Fin (8 * r) => lists q.1.1 a = lists q.1.2 b)
  have hpair_le : (Finset.univ.filter
      (fun x : Fin (8 * r) × Fin (8 * r) => lists q.1.1 x.1 = lists q.1.2 x.2)).card ≤ 8 * r := by
    have hinj : Set.InjOn Prod.fst
        ((Finset.univ.filter (fun x : Fin (8 * r) × Fin (8 * r) =>
          lists q.1.1 x.1 = lists q.1.2 x.2)) : Set (Fin (8 * r) × Fin (8 * r))) := by
      intro x hx y hy hfst
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have h2 : lists q.1.2 x.2 = lists q.1.2 y.2 := by rw [← hx.2, hfst, hy.2]
      exact Prod.ext hfst ((lists q.1.2).injective h2)
    calc (Finset.univ.filter (fun x : Fin (8 * r) × Fin (8 * r) =>
            lists q.1.1 x.1 = lists q.1.2 x.2)).card
        ≤ (Finset.univ : Finset (Fin (8 * r))).card :=
          Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
      _ = 8 * r := by simp
  have hle_nat : (evSet G e old r ord lists (Sum.inl q)).card * (8 * r * (8 * r)) ≤
      8 * r * Fintype.card (Uncol old → Fin (8 * r)) := by
    have hcard_eq : (evSet G e old r ord lists (Sum.inl q)).card =
        (Finset.univ.filter (fun ω : Uncol old → Fin (8 * r) =>
          lists q.1.1 (ω q.1.1) = lists q.1.2 (ω q.1.2))).card := by
      congr 1
    rw [hcard_eq, hcnt]
    exact Nat.mul_le_mul_right _ hpair_le
  have hleQ : ((evSet G e old r ord lists (Sum.inl q)).card : ℚ) *
      ((8 * (r : ℚ)) * (8 * (r : ℚ))) ≤
      (8 * (r : ℚ)) * (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) := by
    exact_mod_cast hle_nat
  rw [div_le_div_iff₀ hΩQ (by positivity : (0 : ℚ) < 8 * (r : ℚ))]
  nlinarith

private lemma prob_type2 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ) (hr : 0 < r)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (t : Idx2 G e old r ord lists) :
    ((evSet G e old r ord lists (Sum.inr t)).card : ℚ) /
      (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) ≤ 1 / (64 * (r : ℚ) ^ 2) := by
  have hΩpos : 0 < Fintype.card (Uncol old → Fin (8 * r)) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (by omega)
  have hΩQ : (0 : ℚ) < (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) := by exact_mod_cast hΩpos
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hne : t.1.2.1 ≠ t.1.2.2 := fun h => ne_of_lt t.2.2.2.1 (congrArg ord h)
  have hcnt := card_filter_two_coords hne
    (fun a b : Fin (8 * r) =>
      lists t.1.2.1 a = edgeLabel G e t.1.1 t.1.2.1.1 ∧
      lists t.1.2.2 b = edgeLabel G e t.1.1 t.1.2.2.1)
  have hpair_le : (Finset.univ.filter (fun x : Fin (8 * r) × Fin (8 * r) =>
      lists t.1.2.1 x.1 = edgeLabel G e t.1.1 t.1.2.1.1 ∧
      lists t.1.2.2 x.2 = edgeLabel G e t.1.1 t.1.2.2.1)).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    rw [Finset.mem_filter] at hx hy
    exact Prod.ext ((lists t.1.2.1).injective (hx.2.1.trans hy.2.1.symm))
      ((lists t.1.2.2).injective (hx.2.2.trans hy.2.2.symm))
  have hle_nat : (evSet G e old r ord lists (Sum.inr t)).card * (8 * r * (8 * r)) ≤
      1 * Fintype.card (Uncol old → Fin (8 * r)) := by
    have hcard_eq : (evSet G e old r ord lists (Sum.inr t)).card =
        (Finset.univ.filter (fun ω : Uncol old → Fin (8 * r) =>
          lists t.1.2.1 (ω t.1.2.1) = edgeLabel G e t.1.1 t.1.2.1.1 ∧
          lists t.1.2.2 (ω t.1.2.2) = edgeLabel G e t.1.1 t.1.2.2.1)).card := by
      congr 1
    rw [hcard_eq, hcnt]
    exact Nat.mul_le_mul_right _ hpair_le
  have hleQ : ((evSet G e old r ord lists (Sum.inr t)).card : ℚ) *
      ((8 * (r : ℚ)) * (8 * (r : ℚ))) ≤
      (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) := by
    simpa using (show ((evSet G e old r ord lists (Sum.inr t)).card : ℚ) *
        ((8 * (r : ℚ)) * (8 * (r : ℚ))) ≤
        1 * (Fintype.card (Uncol old → Fin (8 * r)) : ℚ) by exact_mod_cast hle_nat)
  rw [div_le_div_iff₀ hΩQ (by positivity : (0 : ℚ) < 64 * (r : ℚ) ^ 2)]
  nlinarith

private lemma count_type1 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (old : V → Option (Fin (d + 1))) (r : ℕ)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset (Uncol old)).filter (fun u => G.Adj z u.1)).card ≤ r)
    (u : Uncol old) :
    (Finset.univ.filter (fun q : Idx1 G old ord =>
      u ∈ evSupp G e old r ord lists (Sum.inl q))).card ≤ r := by
  let f : Idx1 G old ord → Uncol old := fun q => if q.1.1 = u then q.1.2 else q.1.1
  have hmaps : ∀ q ∈ Finset.univ.filter (fun q : Idx1 G old ord =>
      u ∈ evSupp G e old r ord lists (Sum.inl q)),
      f q ∈ (Finset.univ : Finset (Uncol old)).filter (fun w => G.Adj u.1 w.1) := by
    intro q hq
    have hu : u = q.1.1 ∨ u = q.1.2 := by simpa [evSupp] using (Finset.mem_filter.mp hq).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f]
    by_cases h1 : q.1.1 = u
    · rw [if_pos h1, ← h1]; exact q.2.1
    · rw [if_neg h1]
      have h2 : q.1.2 = u := (hu.resolve_left (Ne.symm h1)).symm
      rw [← h2]; exact q.2.1.symm
  have hinj : Set.InjOn f (Finset.univ.filter (fun q : Idx1 G old ord =>
      u ∈ evSupp G e old r ord lists (Sum.inl q)) : Set (Idx1 G old ord)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hu₁ : u = q₁.1.1 ∨ u = q₁.1.2 := by simpa [evSupp] using (Finset.mem_filter.mp hq₁).2
    have hu₂ : u = q₂.1.1 ∨ u = q₂.1.2 := by simpa [evSupp] using (Finset.mem_filter.mp hq₂).2
    dsimp only [f] at heq
    apply Subtype.ext
    by_cases h1 : q₁.1.1 = u <;> by_cases h2 : q₂.1.1 = u
    · rw [if_pos h1, if_pos h2] at heq
      exact Prod.ext (h1.trans h2.symm) heq
    · rw [if_pos h1, if_neg h2] at heq
      have hu2' : q₂.1.2 = u := (hu₂.resolve_left (Ne.symm h2)).symm
      have hlt1 := q₁.2.2
      have hlt2 := q₂.2.2
      rw [h1] at hlt1
      rw [hu2', ← heq] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · rw [if_neg h1, if_pos h2] at heq
      have hu1' : q₁.1.2 = u := (hu₁.resolve_left (Ne.symm h1)).symm
      have hlt1 := q₁.2.2
      have hlt2 := q₂.2.2
      rw [hu1'] at hlt1
      rw [h2, ← heq] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · rw [if_neg h1, if_neg h2] at heq
      have hu1' : q₁.1.2 = u := (hu₁.resolve_left (Ne.symm h1)).symm
      have hu2' : q₂.1.2 = u := (hu₂.resolve_left (Ne.symm h2)).symm
      exact Prod.ext heq (hu1'.trans hu2'.symm)
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (hsparse u.1)

private lemma count_type2 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (old : V → Option (Fin (d + 1))) (r : ℕ) (hr : 0 < r)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset (Uncol old)).filter (fun u => G.Adj z u.1)).card ≤ r)
    (u : Uncol old) :
    (Finset.univ.filter (fun t : Idx2 G e old r ord lists =>
      u ∈ evSupp G e old r ord lists (Sum.inr t))).card ≤ 8 * r * (r - 1) := by
  have hm : 0 < 8 * r := by omega
  let Z_u : Finset V := Finset.univ.filter (fun z : V =>
    G.Adj z u.1 ∧ ∃ i : Fin (8 * r), lists u i = edgeLabel G e z u.1)
  have hZu_le : Z_u.card ≤ 8 * r := by
    let g : V → Fin (8 * r) := fun z =>
      if h : ∃ i : Fin (8 * r), lists u i = edgeLabel G e z u.1 then Classical.choose h else ⟨0, hm⟩
    have hginj : Set.InjOn g (Z_u : Set V) := by
      intro z₁ hz₁ z₂ hz₂ hgeq
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      dsimp only [g] at hgeq
      rw [dif_pos hz₁.2.2, dif_pos hz₂.2.2] at hgeq
      have h1 : edgeLabel G e z₁ u.1 = edgeLabel G e z₂ u.1 :=
        (Classical.choose_spec hz₁.2.2).symm.trans
          ((congrArg (lists u) hgeq).trans (Classical.choose_spec hz₂.2.2))
      have he1 : G.Adj u.1 z₁ := hz₁.2.1.symm
      have he2 : G.Adj u.1 z₂ := hz₂.2.1.symm
      exact edgeLabel_inj G e he u.1 z₁ z₂ he1 he2
        ((edgeLabel_symm G e hz₁.2.1).symm.trans (h1.trans (edgeLabel_symm G e hz₂.2.1)))
    calc Z_u.card ≤ (Finset.univ : Finset (Fin (8 * r))).card :=
          Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
      _ = 8 * r := by simp
  let B_u : Finset (V × Uncol old) := Z_u.biUnion (fun z =>
    ((Finset.univ.filter (fun w : Uncol old => G.Adj z w.1)).erase u).image (fun w => (z, w)))
  have hBu_le : B_u.card ≤ 8 * r * (r - 1) := by
    calc B_u.card
        ≤ ∑ z ∈ Z_u, (((Finset.univ.filter (fun w : Uncol old => G.Adj z w.1)).erase u).image
            (fun w => (z, w))).card := Finset.card_biUnion_le
      _ ≤ ∑ z ∈ Z_u, ((Finset.univ.filter (fun w : Uncol old => G.Adj z w.1)).erase u).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _z ∈ Z_u, (r - 1) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzu : u ∈ Finset.univ.filter (fun w : Uncol old => G.Adj z w.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
          rw [Finset.card_erase_of_mem hzu]
          exact Nat.sub_le_sub_right (hsparse z) 1
      _ = Z_u.card * (r - 1) := by simp
      _ ≤ 8 * r * (r - 1) := Nat.mul_le_mul_right _ hZu_le
  let f : Idx2 G e old r ord lists → V × Uncol old :=
    fun t => (t.1.1, if t.1.2.1 = u then t.1.2.2 else t.1.2.1)
  have hmaps : ∀ t ∈ Finset.univ.filter (fun t : Idx2 G e old r ord lists =>
      u ∈ evSupp G e old r ord lists (Sum.inr t)), f t ∈ B_u := by
    intro t ht
    have hu : u = t.1.2.1 ∨ u = t.1.2.2 := by simpa [evSupp] using (Finset.mem_filter.mp ht).2
    have hne12 : t.1.2.1 ≠ t.1.2.2 := fun h => ne_of_lt t.2.2.2.1 (congrArg ord h)
    rw [Finset.mem_biUnion]
    refine ⟨t.1.1, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hu with rfl | rfl
      · exact ⟨t.2.1, t.2.2.2.2.1⟩
      · exact ⟨t.2.2.1, t.2.2.2.2.2⟩
    · rw [Finset.mem_image]
      by_cases h1 : t.1.2.1 = u
      · refine ⟨t.1.2.2, Finset.mem_erase.mpr ⟨by rw [← h1]; exact hne12.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2.2.1⟩⟩, ?_⟩
        simp [f, h1]
      · have h2 : t.1.2.2 = u := (hu.resolve_left (Ne.symm h1)).symm
        refine ⟨t.1.2.1, Finset.mem_erase.mpr ⟨h1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2.1⟩⟩, ?_⟩
        simp [f, h1]
  have hinj : Set.InjOn f (Finset.univ.filter (fun t : Idx2 G e old r ord lists =>
      u ∈ evSupp G e old r ord lists (Sum.inr t)) : Set (Idx2 G e old r ord lists)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hu₁ : u = t₁.1.2.1 ∨ u = t₁.1.2.2 := by simpa [evSupp] using (Finset.mem_filter.mp ht₁).2
    have hu₂ : u = t₂.1.2.1 ∨ u = t₂.1.2.2 := by simpa [evSupp] using (Finset.mem_filter.mp ht₂).2
    have hz : t₁.1.1 = t₂.1.1 := congrArg (Prod.fst : V × Uncol old → V) heq
    have hw : (if t₁.1.2.1 = u then t₁.1.2.2 else t₁.1.2.1) =
        (if t₂.1.2.1 = u then t₂.1.2.2 else t₂.1.2.1) :=
      congrArg (Prod.snd : V × Uncol old → Uncol old) heq
    apply Subtype.ext
    by_cases h1 : t₁.1.2.1 = u <;> by_cases h2 : t₂.1.2.1 = u
    · rw [if_pos h1, if_pos h2] at hw
      exact Prod.ext hz (Prod.ext (h1.trans h2.symm) hw)
    · rw [if_pos h1, if_neg h2] at hw
      have hu2' : t₂.1.2.2 = u := (hu₂.resolve_left (Ne.symm h2)).symm
      have hlt1 := t₁.2.2.2.1
      have hlt2 := t₂.2.2.2.1
      rw [h1] at hlt1
      rw [hu2', ← hw] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · rw [if_neg h1, if_pos h2] at hw
      have hu1' : t₁.1.2.2 = u := (hu₁.resolve_left (Ne.symm h1)).symm
      have hlt1 := t₁.2.2.2.1
      have hlt2 := t₂.2.2.2.1
      rw [hu1'] at hlt1
      rw [h2, ← hw] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · rw [if_neg h1, if_neg h2] at hw
      have hu1' : t₁.1.2.2 = u := (hu₁.resolve_left (Ne.symm h1)).symm
      have hu2' : t₂.1.2.2 = u := (hu₂.resolve_left (Ne.symm h2)).symm
      exact Prod.ext hz (Prod.ext hw (hu1'.trans hu2'.symm))
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hBu_le

private lemma sum_clique_full {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (old : V → Option (Fin (d + 1))) (r : ℕ) (hr : 0 < r)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset (Uncol old)).filter (fun u => G.Adj z u.1)).card ≤ r)
    (u : Uncol old) :
    ∑ x ∈ Finset.univ.filter (fun x : Idx1 G old ord ⊕ Idx2 G e old r ord lists =>
        u ∈ evSupp G e old r ord lists x),
      evWeight G e old r ord lists x ≤ 1 - 1 / (2 * (r : ℚ)) := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  let F1 := (Finset.univ.filter (fun q : Idx1 G old ord =>
    u ∈ evSupp G e old r ord lists (Sum.inl q))).image
      (Sum.inl : Idx1 G old ord → Idx1 G old ord ⊕ Idx2 G e old r ord lists)
  let F2 := (Finset.univ.filter (fun t : Idx2 G e old r ord lists =>
    u ∈ evSupp G e old r ord lists (Sum.inr t))).image
      (Sum.inr : Idx2 G e old r ord lists → Idx1 G old ord ⊕ Idx2 G e old r ord lists)
  have hunion : Finset.univ.filter (fun x : Idx1 G old ord ⊕ Idx2 G e old r ord lists =>
      u ∈ evSupp G e old r ord lists x) = F1 ∪ F2 := by
    ext x
    cases x with
    | inl q => simp [F1, F2]
    | inr t => simp [F1, F2]
  have hdisj12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hx2
    cases ht
  rw [hunion, Finset.sum_union hdisj12]
  have hS1 : ∑ x ∈ F1, evWeight G e old r ord lists x ≤ (r : ℚ) * (1 / (2 * (r : ℚ))) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    simp only [evWeight, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast count_type1 G e old r ord lists hsparse u) (by positivity)
  have hS2 : ∑ x ∈ F2, evWeight G e old r ord lists x ≤
      ((8 * r * (r - 1) : ℕ) : ℚ) * (1 / (16 * (r : ℚ) ^ 2)) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    simp only [evWeight, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast count_type2 G e he old r hr ord lists hsparse u) (by positivity)
  have hrm1 : ((8 * r * (r - 1) : ℕ) : ℚ) = 8 * (r : ℚ) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr]
    push_cast; ring
  rw [hrm1] at hS2
  have halg : (r : ℚ) * (1 / (2 * (r : ℚ))) +
      8 * (r : ℚ) * ((r : ℚ) - 1) * (1 / (16 * (r : ℚ) ^ 2)) = 1 - 1 / (2 * (r : ℚ)) := by
    field_simp [hrQ.ne']
    ring
  linarith

private lemma lll_cond_inl {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (old : V → Option (Fin (d + 1))) (r : ℕ) (hr : 0 < r)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset (Uncol old)).filter (fun u => G.Adj z u.1)).card ≤ r)
    (q : Idx1 G old ord) :
    (((evSet G e old r ord lists (Sum.inl q)).card : ℚ) /
      (Fintype.card (Uncol old → Fin (8 * r)) : ℚ)) *
      (1 + evWeight G e old r ord lists (Sum.inl q)) *
      Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
        (N (evAdj G e old r ord lists) (Sum.inl q)) ≤
      evWeight G e old r ord lists (Sum.inl q) := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hμ_nn : ∀ x, 0 ≤ evWeight G e old r ord lists x := by
    intro x; cases x <;> dsimp [evWeight] <;> positivity
  let C₁ := (Finset.univ.filter (fun y => q.1.1 ∈ evSupp G e old r ord lists y)).erase (Sum.inl q)
  let C₂ := (Finset.univ.filter (fun y => q.1.2 ∈ evSupp G e old r ord lists y)).erase (Sum.inl q)
  have hcov : N (evAdj G e old r ord lists) (Sum.inl q) ⊆ C₁ ∪ C₂ := by
    intro y hy
    obtain ⟨hne, ⟨u, hu⟩⟩ := (Finset.mem_filter.mp hy).2
    have huq : u = q.1.1 ∨ u = q.1.2 := by simpa [evSupp] using (Finset.mem_inter.mp hu).1
    have huy : u ∈ evSupp G e old r ord lists y := (Finset.mem_inter.mp hu).2
    rw [Finset.mem_union]
    rcases huq with rfl | rfl
    · exact Or.inl (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩)
    · exact Or.inr (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩)
  have hC₁_clq : ∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → evAdj G e old r ord lists a b :=
    fun a ha b hb hne => ⟨hne, ⟨q.1.1, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2,
       (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩⟩⟩
  have hC₂_clq : ∀ a ∈ C₂, ∀ b ∈ C₂, a ≠ b → evAdj G e old r ord lists a b :=
    fun a ha b hb hne => ⟨hne, ⟨q.1.2, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2,
       (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩⟩⟩
  have hW_le := Wpoly_le_of_two_cliques hμ_nn hcov hC₁_clq hC₂_clq
  have herase_le : ∀ u : Uncol old, u ∈ evSupp G e old r ord lists (Sum.inl q) →
      ∑ y ∈ (Finset.univ.filter (fun y => u ∈ evSupp G e old r ord lists y)).erase (Sum.inl q),
        evWeight G e old r ord lists y ≤ 1 - 1 / (r : ℚ) := by
    intro u hu
    have hmem : Sum.inl q ∈ Finset.univ.filter (fun y => u ∈ evSupp G e old r ord lists y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hsplit := Finset.add_sum_erase
      (Finset.univ.filter (fun y => u ∈ evSupp G e old r ord lists y))
      (evWeight G e old r ord lists) hmem
    have hfull := sum_clique_full G e he old r hr ord lists hsparse u
    have hμ0 : evWeight G e old r ord lists (Sum.inl q) = 1 / (2 * (r : ℚ)) := rfl
    have halg : (1 - 1 / (2 * (r : ℚ))) - 1 / (2 * (r : ℚ)) = 1 - 1 / (r : ℚ) := by
      field_simp [hrQ.ne']; ring
    linarith
  have hs1 : ∑ y ∈ C₁, evWeight G e old r ord lists y ≤ 1 - 1 / (r : ℚ) :=
    herase_le q.1.1 (by simp [evSupp])
  have hs2 : ∑ y ∈ C₂, evWeight G e old r ord lists y ≤ 1 - 1 / (r : ℚ) :=
    herase_le q.1.2 (by simp [evSupp])
  have hs2_nn : 0 ≤ 1 + ∑ y ∈ C₂, evWeight G e old r ord lists y := by
    linarith [Finset.sum_nonneg (s := C₂) (fun y _ => hμ_nn y)]
  have hW_num : Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
      (N (evAdj G e old r ord lists) (Sum.inl q)) ≤ (2 - 1 / (r : ℚ)) ^ 2 := by
    calc Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
          (N (evAdj G e old r ord lists) (Sum.inl q))
        ≤ (1 + ∑ y ∈ C₁, evWeight G e old r ord lists y) *
            (1 + ∑ y ∈ C₂, evWeight G e old r ord lists y) := hW_le
      _ ≤ (2 - 1 / (r : ℚ)) * (2 - 1 / (r : ℚ)) :=
          mul_le_mul (by linarith) (by linarith) hs2_nn
            (by linarith [show (1 : ℚ) / (r : ℚ) ≤ 1 from
              div_le_one_of_le₀ (by exact_mod_cast hr) hrQ.le])
      _ = (2 - 1 / (r : ℚ)) ^ 2 := by ring
  have hW_nn : 0 ≤ Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
      (N (evAdj G e old r ord lists) (Sum.inl q)) := (one_le_Wpoly hμ_nn _).trans' zero_le_one
  have h1μ_pos : 0 < 1 + evWeight G e old r ord lists (Sum.inl q) := by
    linarith [hμ_nn (Sum.inl q)]
  calc (((evSet G e old r ord lists (Sum.inl q)).card : ℚ) /
          (Fintype.card (Uncol old → Fin (8 * r)) : ℚ)) *
        (1 + evWeight G e old r ord lists (Sum.inl q)) *
        Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
          (N (evAdj G e old r ord lists) (Sum.inl q))
      ≤ (1 / (8 * (r : ℚ))) * (1 + 1 / (2 * (r : ℚ))) * (2 - 1 / (r : ℚ)) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (prob_type1 G e old r hr ord lists q) h1μ_pos.le
        exact mul_le_mul h1 hW_num hW_nn (by positivity)
    _ ≤ 1 / (2 * (r : ℚ)) := by
        have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
        have hrm1 : 0 ≤ (r : ℚ) - 1 := by linarith
        have hdiff : 1 / (2 * (r : ℚ)) -
            (1 / (8 * (r : ℚ))) * (1 + 1 / (2 * (r : ℚ))) * (2 - 1 / (r : ℚ)) ^ 2 =
            (4 * (r : ℚ) ^ 2 + (r : ℚ) + ((r : ℚ) - 1)) / (16 * (r : ℚ) ^ 4) := by
          field_simp [hrQ.ne']; ring
        have hdiv : 0 ≤ (4 * (r : ℚ) ^ 2 + (r : ℚ) + ((r : ℚ) - 1)) / (16 * (r : ℚ) ^ 4) := by
          positivity
        linarith

private lemma lll_cond_inr {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (old : V → Option (Fin (d + 1))) (r : ℕ) (hr : 0 < r)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset (Uncol old)).filter (fun u => G.Adj z u.1)).card ≤ r)
    (t : Idx2 G e old r ord lists) :
    (((evSet G e old r ord lists (Sum.inr t)).card : ℚ) /
      (Fintype.card (Uncol old → Fin (8 * r)) : ℚ)) *
      (1 + evWeight G e old r ord lists (Sum.inr t)) *
      Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
        (N (evAdj G e old r ord lists) (Sum.inr t)) ≤
      evWeight G e old r ord lists (Sum.inr t) := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hμ_nn : ∀ x, 0 ≤ evWeight G e old r ord lists x := by
    intro x; cases x <;> dsimp [evWeight] <;> positivity
  let C₁ := Finset.univ.filter (fun y => t.1.2.1 ∈ evSupp G e old r ord lists y)
  let C₂ := Finset.univ.filter (fun y => t.1.2.2 ∈ evSupp G e old r ord lists y)
  have hcov : N (evAdj G e old r ord lists) (Sum.inr t) ⊆ C₁ ∪ C₂ := by
    intro y hy
    obtain ⟨_, ⟨u, hu⟩⟩ := (Finset.mem_filter.mp hy).2
    have hut : u = t.1.2.1 ∨ u = t.1.2.2 := by simpa [evSupp] using (Finset.mem_inter.mp hu).1
    have huy : u ∈ evSupp G e old r ord lists y := (Finset.mem_inter.mp hu).2
    rw [Finset.mem_union]
    rcases hut with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩)
  have hC₁_clq : ∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → evAdj G e old r ord lists a b :=
    fun a ha b hb hne => ⟨hne, ⟨t.1.2.1, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩⟩
  have hC₂_clq : ∀ a ∈ C₂, ∀ b ∈ C₂, a ≠ b → evAdj G e old r ord lists a b :=
    fun a ha b hb hne => ⟨hne, ⟨t.1.2.2, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩⟩
  have hW_le := Wpoly_le_of_two_cliques hμ_nn hcov hC₁_clq hC₂_clq
  have hs1 := sum_clique_full G e he old r hr ord lists hsparse t.1.2.1
  have hs2 := sum_clique_full G e he old r hr ord lists hsparse t.1.2.2
  have hs2_nn : 0 ≤ 1 + ∑ y ∈ C₂, evWeight G e old r ord lists y := by
    linarith [Finset.sum_nonneg (s := C₂) (fun y _ => hμ_nn y)]
  have hW_num : Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
      (N (evAdj G e old r ord lists) (Sum.inr t)) ≤ (2 - 1 / (2 * (r : ℚ))) ^ 2 := by
    calc Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
          (N (evAdj G e old r ord lists) (Sum.inr t))
        ≤ (1 + ∑ y ∈ C₁, evWeight G e old r ord lists y) *
            (1 + ∑ y ∈ C₂, evWeight G e old r ord lists y) := hW_le
      _ ≤ (2 - 1 / (2 * (r : ℚ))) * (2 - 1 / (2 * (r : ℚ))) :=
          mul_le_mul (by linarith) (by linarith) hs2_nn
            (by have : 1 / (2 * (r : ℚ)) ≤ 1 := div_le_one_of_le₀
                  (by linarith [show (1 : ℚ) ≤ r by exact_mod_cast hr]) (by positivity)
                linarith)
      _ = (2 - 1 / (2 * (r : ℚ))) ^ 2 := by ring
  have hW_nn : 0 ≤ Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
      (N (evAdj G e old r ord lists) (Sum.inr t)) := (one_le_Wpoly hμ_nn _).trans' zero_le_one
  have h1μ_pos : 0 < 1 + evWeight G e old r ord lists (Sum.inr t) := by
    linarith [hμ_nn (Sum.inr t)]
  calc (((evSet G e old r ord lists (Sum.inr t)).card : ℚ) /
          (Fintype.card (Uncol old → Fin (8 * r)) : ℚ)) *
        (1 + evWeight G e old r ord lists (Sum.inr t)) *
        Wpoly (evAdj G e old r ord lists) (evWeight G e old r ord lists)
          (N (evAdj G e old r ord lists) (Sum.inr t))
      ≤ (1 / (64 * (r : ℚ) ^ 2)) * (1 + 1 / (16 * (r : ℚ) ^ 2)) *
          (2 - 1 / (2 * (r : ℚ))) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (prob_type2 G e old r hr ord lists t) h1μ_pos.le
        exact mul_le_mul h1 hW_num hW_nn (by positivity)
    _ ≤ 1 / (16 * (r : ℚ) ^ 2) := by
        have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
        have hrm1 : 0 ≤ (r : ℚ) - 1 := by linarith
        have hdiff : 1 / (16 * (r : ℚ) ^ 2) -
            (1 / (64 * (r : ℚ) ^ 2)) * (1 + 1 / (16 * (r : ℚ) ^ 2)) *
              (2 - 1 / (2 * (r : ℚ))) ^ 2 =
            (96 * (r : ℚ) ^ 3 + 32 * (r : ℚ) ^ 2 * ((r : ℚ) - 1) + 7 * (r : ℚ) + ((r : ℚ) - 1)) /
              (4096 * (r : ℚ) ^ 6) := by
          field_simp [hrQ.ne']; ring
        have hdiv : 0 ≤ (96 * (r : ℚ) ^ 3 + 32 * (r : ℚ) ^ 2 * ((r : ℚ) - 1) +
            7 * (r : ℚ) + ((r : ℚ) - 1)) / (4096 * (r : ℚ) ^ 6) := by
          positivity
        linarith

private lemma exists_good_omega {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (old : V → Option (Fin (d + 1))) (r : ℕ) (hr : 0 < r)
    (ord : Uncol old ≃ Fin (Fintype.card (Uncol old)))
    (lists : Uncol old → Fin (8 * r) ↪ Fin (d + 1))
    (hsparse : ∀ z : V, ((Finset.univ : Finset (Uncol old)).filter (fun u => G.Adj z u.1)).card ≤ r) :
    ∃ ω : Uncol old → Fin (8 * r),
      ∀ x : Idx1 G old ord ⊕ Idx2 G e old r ord lists, ω ∉ evSet G e old r ord lists x := by
  have hΩpos : 0 < Fintype.card (Uncol old → Fin (8 * r)) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (by omega)
  have hadj_symm : ∀ a b, evAdj G e old r ord lists a b → evAdj G e old r ord lists b a :=
    fun a b ⟨hne, hcap⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  have hadj_irrefl : ∀ a, ¬ evAdj G e old r ord lists a a := fun a ⟨hne, _⟩ => hne rfl
  have hμ_nn : ∀ x, 0 ≤ evWeight G e old r ord lists x := by
    intro x; cases x <;> dsimp [evWeight] <;> positivity
  refine clique_aware_lll hΩpos hadj_symm hadj_irrefl
    (evSet G e old r ord lists) (evWeight G e old r ord lists) hμ_nn ?_ ?_
  · intro i S hdisj
    have h := evSet_dep_cond G e old r hr ord lists i S (by convert hdisj)
    convert h
  · intro x
    cases x with
    | inl q => convert lll_cond_inl G e he old r hr ord lists hsparse q
    | inr t => convert lll_cond_inr G e he old r hr ord lists hsparse t

private theorem main_H2 :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3.H2 := by
  intro V _ _ G _ d e he label old r B lists hr hpainted hbounded hfresh hsparse
  let ord : Uncol old ≃ Fin (Fintype.card (Uncol old)) := Fintype.equivFin (Uncol old)
  obtain ⟨ω, hω⟩ := exists_good_omega G e he old r hr ord lists hsparse
  let full : V → Fin (d + 1) := fun v =>
    if h : old v = none then lists ⟨v, h⟩ (ω ⟨v, h⟩) else (old v).getD 0
  have hfull_some : ∀ v a, old v = some a → full v = a := by
    intro v a hv; simp [full, hv]
  have hfull_none : ∀ v (hv : old v = none), full v = lists ⟨v, hv⟩ (ω ⟨v, hv⟩) := by
    intro v hv; simp [full, hv]
  refine ⟨full, hfull_some, ?_, ?_⟩
  · intro u v huv
    cases hu : old u with
    | some a =>
      cases hv : old v with
      | some b =>
        rw [hfull_some u a hu, hfull_some v b hv]
        intro hab
        exact hpainted u v a huv hu (hab ▸ hv)
      | none =>
        rw [hfull_some u a hu, hfull_none v hv]
        intro hab
        exact hfresh ⟨v, hv⟩ (ω ⟨v, hv⟩) u huv.symm (by rw [hu, hab])
    | none =>
      cases hv : old v with
      | some b =>
        rw [hfull_none u hu, hfull_some v b hv]
        intro hab
        exact hfresh ⟨u, hu⟩ (ω ⟨u, hu⟩) v huv (by rw [hv, hab])
      | none =>
        rw [hfull_none u hu, hfull_none v hv]
        have hne : (⟨u, hu⟩ : Uncol old) ≠ ⟨v, hv⟩ :=
          fun h => G.ne_of_adj huv (congrArg Subtype.val h)
        rcases lt_or_gt_of_ne (ord.injective.ne hne) with hlt | hgt
        · have hnot := hω (Sum.inl ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv, hlt⟩)
          simpa [evSet] using hnot
        · have hnot := hω (Sum.inl ⟨(⟨v, hv⟩, ⟨u, hu⟩), huv.symm, hgt⟩)
          intro heq
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
  · intro z
    let S_rej : Set (Sym2 V) :=
      {a : Sym2 V | z ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, full v = e ⟨a, ha⟩}
    let T_all : Finset V :=
      (G.neighborFinset z).filter (fun w => full z = label z w ∨ full w = label z w)
    have hsub_img : S_rej ⊆ (T_all.image (fun w => s(z, w)) : Set (Sym2 V)) := by
      intro a ha
      obtain ⟨hza, haE, v, hva, hfv⟩ := ha
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hza
      have hzw : G.Adj z w := G.mem_edgeSet.mp haE
      have hv_cases : v = z ∨ v = w := Sym2.mem_iff.mp hva
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, ?_⟩, rfl⟩
      have hlab : label z w = e ⟨s(z, w), haE⟩ := by simp [label, dif_pos hzw]
      rcases hv_cases with rfl | rfl
      · exact Or.inl (hfv.trans hlab.symm)
      · exact Or.inr (hfv.trans hlab.symm)
    let T_self : Finset V := (G.neighborFinset z).filter (fun w => full z = label z w)
    let T_old : Finset V := (G.neighborFinset z).filter (fun w => old w = some (label z w))
    let T_new : Finset V := (G.neighborFinset z).filter (fun w =>
      ∃ hw : old w = none, lists ⟨w, hw⟩ (ω ⟨w, hw⟩) = label z w)
    have hT_sub : T_all ⊆ T_self ∪ (T_old ∪ T_new) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_union, Finset.mem_union]
      rcases hw.2 with hself | hother
      · exact Or.inl (Finset.mem_filter.mpr ⟨hw.1, hself⟩)
      · cases hwo : old w with
        | some a =>
          rw [hfull_some w a hwo] at hother
          exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hw.1, by rw [hwo, hother]⟩))
        | none =>
          rw [hfull_none w hwo] at hother
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hw.1, ⟨hwo, hother⟩⟩))
    have hself_le : T_self.card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro w₁ w₂ h1 h2
      rw [Finset.mem_filter, G.mem_neighborFinset] at h1 h2
      exact edgeLabel_inj G e he z w₁ w₂ h1.1 h2.1 (h1.2.symm.trans h2.2)
    have hold_le : T_old.card ≤ B := hbounded z
    have hnew_le : T_new.card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro w₁ w₂ h1 h2
      by_contra hne
      rw [Finset.mem_filter, G.mem_neighborFinset] at h1 h2
      obtain ⟨hw₁, hval₁⟩ := h1.2
      obtain ⟨hw₂, hval₂⟩ := h2.2
      have hneU : (⟨w₁, hw₁⟩ : Uncol old) ≠ ⟨w₂, hw₂⟩ :=
        fun h => hne (congrArg Subtype.val h)
      rcases lt_or_gt_of_ne (ord.injective.ne hneU) with hlt | hgt
      · let t : Idx2 G e old r ord lists := ⟨(z, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩), h1.1, h2.1, hlt,
          ⟨ω ⟨w₁, hw₁⟩, hval₁⟩, ⟨ω ⟨w₂, hw₂⟩, hval₂⟩⟩
        exact hω (Sum.inr t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval₁, hval₂⟩)
      · let t : Idx2 G e old r ord lists := ⟨(z, ⟨w₂, hw₂⟩, ⟨w₁, hw₁⟩), h2.1, h1.1, hgt,
          ⟨ω ⟨w₂, hw₂⟩, hval₂⟩, ⟨ω ⟨w₁, hw₁⟩, hval₁⟩⟩
        exact hω (Sum.inr t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval₂, hval₁⟩)
    have hT_card : T_all.card ≤ B + 2 := by
      have h1 := Finset.card_le_card hT_sub
      have h2 := Finset.card_union_le T_self (T_old ∪ T_new)
      have h3 := Finset.card_union_le T_old T_new
      omega
    calc S_rej.ncard
        ≤ (T_all.image (fun w => s(z, w)) : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard hsub_img (Finset.finite_toSet _)
      _ = (T_all.image (fun w => s(z, w))).card := Set.ncard_coe_finset _
      _ ≤ T_all.card := Finset.card_image_le
      _ ≤ B + 2 := hT_card

end MainProof

end TotalColoringR2H2R3H2Proof

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3.H2 :=
  TotalColoringR2H2R3H2Proof.main_H2
