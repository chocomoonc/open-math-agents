import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3
import Mathlib

/-!
# Step: one `k`-AP-free set containing a translated extremal set in every window `(4·4^j, 5·4^j]`

For `k ≥ 3` there are a `k`-AP-free `A ⊆ ℕ` and finite `B j ⊆ A ∩ (4·4^j, 5·4^j]` with `|B j| = r k (4^j)`.

Proof (`win`). Let `B j` be an extremal `k`-AP-free subset of `{1, …, 4^j}` translated by `4·4^j`
(`ext_Ioc`; a translate of a `k`-AP-free set is `k`-AP-free) and `A = ⋃ B j`. If `x < y < z` are three
consecutive terms of a progression, each in some window, then they are in the same window (`three'`: the
windows are separated by a factor `4`, while `z = 2 y - x < 2 y` and `y > z / 2`). By induction all `k` terms of
a progression in `A` lie in the window of the first term, hence in one `B j` (`scale_unique`), which has no
`k`-term progression.
-/

namespace E142Glue

/- Copied from this lane's accepted file for the step
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R1.H2` (our own bridge lemma there). -/
/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- Scales grow by a factor 4. -/
lemma mono4 {u v : ℕ} (huv : u < v) : 4 * 4 ^ u ≤ 4 ^ v := by
  have h : 4 ^ (u + 1) ≤ 4 ^ v := Nat.pow_le_pow_right (by norm_num) huv
  rw [pow_succ] at h
  omega

/-- A number lies in at most one window `(4 · 4^j, 5 · 4^j]`. -/
lemma scale_unique {j j' x : ℕ} (h1 : 4 * 4 ^ j < x) (h2 : x ≤ 5 * 4 ^ j)
    (h3 : 4 * 4 ^ j' < x) (h4 : x ≤ 5 * 4 ^ j') : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := mono4 h
    omega
  · have := mono4 h
    omega

/-- Three consecutive terms of a progression, each in some window, lie in the same window. -/
lemma three {j j' j'' x y z : ℕ} (hxy : x < y) (hz : x + z = 2 * y)
    (hx1 : 4 * 4 ^ j < x) (hx2 : x ≤ 5 * 4 ^ j)
    (hy1 : 4 * 4 ^ j' < y) (hy2 : y ≤ 5 * 4 ^ j')
    (hz1 : 4 * 4 ^ j'' < z) (hz2 : z ≤ 5 * 4 ^ j'') : j' = j ∧ j'' = j := by
  have h1 : j ≤ j' := by
    by_contra h
    have := mono4 (not_le.1 h)
    omega
  have h2 : j' ≤ j'' := by
    by_contra h
    have := mono4 (not_le.1 h)
    omega
  have h3 : j' = j := by
    by_contra h
    have hlt : j < j' := by omega
    have e1 := mono4 hlt
    rcases Nat.eq_or_lt_of_le h2 with e | e
    · rw [← e] at hz1 hz2
      omega
    · have e2 := mono4 e
      omega
  refine ⟨h3, ?_⟩
  by_contra h
  have hlt : j' < j'' := by omega
  have := mono4 hlt
  omega

lemma three' {j x y z : ℕ} (hxy : x < y) (hz : x + z = 2 * y)
    (hx : 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hy : ∃ j', 4 * 4 ^ j' < y ∧ y ≤ 5 * 4 ^ j')
    (hzw : ∃ j'', 4 * 4 ^ j'' < z ∧ z ≤ 5 * 4 ^ j'') :
    (4 * 4 ^ j < y ∧ y ≤ 5 * 4 ^ j) ∧ (4 * 4 ^ j < z ∧ z ≤ 5 * 4 ^ j) := by
  obtain ⟨j', hy1, hy2⟩ := hy
  obtain ⟨j'', hz1, hz2⟩ := hzw
  obtain ⟨e1, e2⟩ := three hxy hz hx.1 hx.2 hy1 hy2 hz1 hz2
  rw [e1] at hy1 hy2
  rw [e2] at hz1 hz2
  exact ⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩

end E142Glue

namespace E142Trans

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- The set of cardinalities whose supremum defines `Erdos142.r k N`. -/
lemma mem_cards {k N x : ℕ} :
    x ∈ {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = x := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩

lemma cards_bddAbove (k N : ℕ) : BddAbove
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨S, hS, -, rfl⟩ := mem_cards.1 hx
  simpa using Finset.card_le_card hS

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h := hAP.card
  rw [Set.subset_empty_iff.mp ht] at h
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) :
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
  ⟨0, mem_cards.2 ⟨∅, by simp, by simpa using empty_free k, by simp⟩⟩

/-- The supremum defining `r k N` is attained. -/
lemma exists_card_eq_r (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k N :=
  mem_cards.1 (Nat.sSup_mem (cards_nonempty k N) (cards_bddAbove k N))

end E142Trans


namespace E142Trans

/-- A set each of whose points is a fixed translate of a point of a `k`-AP-free set is `k`-AP-free. -/
lemma free_of_shift' {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} {T : Set ℕ} {u v : ℕ}
    (hS : (S : Set ℕ).IsAPOfLengthFree k) (hT : ∀ x ∈ T, ∃ s ∈ S, x + u = s + v) :
    T.IsAPOfLengthFree k := by
  rw [isAPOfLengthFree_iff hk] at hS ⊢
  intro a d hd hall
  obtain ⟨s0, hs0, e0⟩ := hT (a + 0 * d) (hall 0 (by omega))
  apply hS s0 d hd
  intro i hi
  obtain ⟨si, hsi, ei⟩ := hT (a + i * d) (hall i hi)
  have e : s0 + i * d = si := by omega
  rw [e]
  exact Finset.mem_coe.2 hsi

/-- A maximal `k`-AP-free set translated into `(t, t + N]`. -/
theorem ext_Ioc : ∀ k N t : ℕ, 3 ≤ k → ∃ A : Finset ℕ, A ⊆ Finset.Ioc t (t + N) ∧
    (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = Erdos142.r k N := by
  intro k N t hk
  obtain ⟨S, hS, hSf, hc⟩ := exists_card_eq_r k N
  refine ⟨S.image (fun x => x + t), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_Icc.1 (hS hx)
    exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  · refine free_of_shift' (by omega) hSf (u := 0) (v := t) (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact ⟨x, hx, by omega⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective t), hc]

end E142Trans

namespace E142Win

/-- Extremal `k`-AP-free sets translated into the windows `(4·4^j, 5·4^j]` and glued: a progression with three
terms in the union stays in one window (`E142Glue.three'`), so the union is `k`-AP-free. -/
theorem win : ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧
    ∃ B : ℕ → Finset ℕ, ∀ j, (B j : Set ℕ) ⊆ A ∧ B j ⊆ Finset.Ioc (4 * 4 ^ j) (5 * 4 ^ j) ∧
      (B j).card = Erdos142.r k (4 ^ j) := by
  intro k hk _
  have hex : ∀ j : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.Ioc (4 * 4 ^ j) (4 * 4 ^ j + 4 ^ j) ∧
      (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k (4 ^ j) :=
    fun j => E142Trans.ext_Ioc k (4 ^ j) (4 * 4 ^ j) hk
  choose B hBsub hBfree hBcard using hex
  have hwin : ∀ j x, x ∈ B j → 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
    intro j x hx
    have := Finset.mem_Ioc.1 (hBsub j hx)
    constructor <;> omega
  refine ⟨{x | ∃ j, x ∈ B j}, ?_, B,
    fun j => ⟨fun x hx => ⟨j, Finset.mem_coe.1 hx⟩, ?_, hBcard j⟩⟩
  · rw [E142Glue.isAPOfLengthFree_iff (by omega)]
    intro a d hd hall
    have hterm : ∀ t, t < k → ∃ j, a + t * d ∈ B j ∧
        4 * 4 ^ j < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j := by
      intro t ht
      obtain ⟨j, hj⟩ := hall t ht
      exact ⟨j, hj, hwin j _ hj⟩
    have hW : ∀ t, t < k → ∃ j, 4 * 4 ^ j < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j := by
      intro t ht
      obtain ⟨j, -, h⟩ := hterm t ht
      exact ⟨j, h⟩
    obtain ⟨j0, hj0, hw1, hw2⟩ := hterm 0 (by omega)
    have hall0 : ∀ t, t < k → 4 * 4 ^ j0 < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases Nat.lt_or_ge t 2 with h2 | h2
        · have h01 := E142Glue.three' (x := a + 0 * d) (y := a + 1 * d) (z := a + 2 * d)
            (by omega) (by ring) ⟨hw1, hw2⟩ (hW 1 (by omega)) (hW 2 (by omega))
          interval_cases t
          · exact ⟨hw1, hw2⟩
          · exact h01.1
        · obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
          have hprev := ih m (by omega) (by omega)
          have e1 : (m + 1) * d = m * d + d := by ring
          have h := E142Glue.three' (x := a + m * d) (y := a + (m + 1) * d)
            (z := a + (m + 2) * d) (by omega) (by ring) hprev (hW (m + 1) (by omega))
            (hW (m + 2) ht)
          exact h.2
    have hin : ∀ t, t < k → a + t * d ∈ B j0 := by
      intro t ht
      obtain ⟨j, hj, h1, h2⟩ := hterm t ht
      obtain ⟨g1, g2⟩ := hall0 t ht
      have e : j = j0 := E142Glue.scale_unique h1 h2 g1 g2
      rw [← e]
      exact hj
    exact (E142Glue.isAPOfLengthFree_iff (by omega) _).1 (hBfree j0) a d hd
      (fun t ht => Finset.mem_coe.2 (hin t ht))
  · intro x hx
    exact Finset.mem_Ioc.2 (hwin j x hx)

end E142Win

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3.H2 :=
  E142Win.win
