import OMAStatements.S_mo_442608

open OMA.S_mo_442608

theorem OMA.solution : type_of% @OMA.S_mo_442608.main := by
  classical
  intro F laws V
  constructor
  · intro h A hA a b hab
    let K : Set (Alg F) := {B | B ∈ V ∧ ¬ Detects A B a b}
    by_contra hn
    have hg : Generates K V := by
      refine ⟨fun _ hB => hB.1, ?_⟩
      intro e he C hC
      by_contra hc
      apply hn
      refine ⟨e, ⟨C, hC, hc⟩, ?_⟩
      intro B hB hb
      by_contra hd
      exact hb (he B ⟨hB, hd⟩)
    obtain ⟨I, B, Q, hB, q, hq, g, hg⟩ := h K hg A hA
    obtain ⟨i, hi⟩ : ∃ i : I, (g i).fn a ≠ (g i).fn b := by
      by_contra! hEq
      exact hab (hg (funext hEq))
    exact (hB i).2 ⟨Q i, q i, hq i, g i, hi⟩
  · intro h K hK A hA
    let I := {p : A.carrier × A.carrier // p.1 ≠ p.2}
    have hd (i : I) : ∃ B ∈ K, Detects A B i.val.1 i.val.2 := by
      obtain ⟨e, ⟨C, hC, hc⟩, he⟩ := h A hA i.val.1 i.val.2 i.property
      obtain ⟨B, hB, hb⟩ : ∃ B ∈ K, ¬ Holds B e := by
        by_contra! hall
        exact hc (hK.2 e hall C hC)
      exact ⟨B, hB, he B (hK.1 hB) hb⟩
    choose B hB hdetect using hd
    choose Q q hq g hg using hdetect
    refine ⟨I, B, Q, hB, q, hq, g, ?_⟩
    intro a b he
    by_contra hab
    exact hg ⟨(a, b), hab⟩ (congrFun he ⟨(a, b), hab⟩)
