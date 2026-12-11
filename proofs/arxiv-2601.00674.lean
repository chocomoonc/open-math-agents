import OMAStatements.S_arxiv_2601_00674

open OMA.S_arxiv_2601_00674

private lemma below_merge_one (a b c d : ℤ) (rest : Multisegment) (h : LinkedBefore a b c d) :
    Below (merged a b c d + rest) (seg a b + seg c d + rest) :=
  Relation.ReflTransGen.single (Step.merge a b c d rest h)

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f hcd hae hec hbf hfd
  rcases hcd with ⟨hac, hcb, hbd⟩
  constructor
  · intro habef
    rcases habef with ⟨hae', heb, hbf'⟩
    constructor
    · by_cases hfd' : f < d
      · have hafcd : LinkedBefore a f c d := ⟨hac, by omega, hfd'⟩
        have hstep1 : Below (merged a f c d + seg e b) (merged a b e f + seg c d) := by
          have heq : merged a b e f + seg c d = seg a f + seg c d + seg e b := by
            unfold merged; abel
          rw [heq]
          exact below_merge_one a f c d (seg e b) hafcd
        have hstep2 : Below (merged a b c d + seg e f) (merged a f c d + seg e b) := by
          by_cases hec' : e = c
          · subst hec'
            have heq : merged a f e d + seg e b = merged a b e d + seg e f := by
              unfold merged; abel
            rw [heq]
            exact Relation.ReflTransGen.refl
          · have hebcf : LinkedBefore e b c f := ⟨by omega, hcb, hbf'⟩
            have heq1 : merged a f c d + seg e b = seg e b + seg c f + seg a d := by
              unfold merged; abel
            have heq2 : merged a b c d + seg e f = merged e b c f + seg a d := by
              unfold merged; abel
            rw [heq1, heq2]
            exact below_merge_one e b c f (seg a d) hebcf
        exact Relation.ReflTransGen.trans hstep1 hstep2
      · have hfeqd : f = d := by omega
        subst hfeqd
        by_cases hec' : e = c
        · subst hec'
          have heq : merged a b e f + seg e f = merged a b e f + seg e f := rfl
          exact Relation.ReflTransGen.refl
        · have hebcf : LinkedBefore e b c f := ⟨by omega, hcb, hbd⟩
          have heq1 : merged a b e f + seg c f = seg e b + seg c f + seg a f := by
            unfold merged; abel
          have heq2 : merged a b c f + seg e f = merged e b c f + seg a f := by
            unfold merged; abel
          rw [heq1, heq2]
          exact below_merge_one e b c f (seg a f) hebcf
    · have heq : seg a b + seg c d + seg e f = seg a b + seg e f + seg c d := by abel
      rw [heq]
      exact below_merge_one a b e f (seg c d) ⟨hae', heb, hbf'⟩
  · intro hef
    rcases hef with ⟨hec', hcf, hfd'⟩
    constructor
    · by_cases hae' : a < e
      · have habed : LinkedBefore a b e d := ⟨hae', by omega, by omega⟩
        have hstep1 : Below (merged a b e d + seg c f) (merged e f c d + seg a b) := by
          have heq : merged e f c d + seg a b = seg a b + seg e d + seg c f := by
            unfold merged; abel
          rw [heq]
          exact below_merge_one a b e d (seg c f) habed
        have hstep2 : Below (merged a b c d + seg e f) (merged a b e d + seg c f) := by
          by_cases hbf' : b = f
          · subst hbf'
            have heq : merged a b e d + seg c b = merged a b c d + seg e b := by
              unfold merged; abel
            rw [heq]
            exact Relation.ReflTransGen.refl
          · have hebcf : LinkedBefore e b c f := ⟨hec', hcb, by omega⟩
            have heq1 : merged a b e d + seg c f = seg e b + seg c f + seg a d := by
              unfold merged; abel
            have heq2 : merged a b c d + seg e f = merged e b c f + seg a d := by
              unfold merged; abel
            rw [heq1, heq2]
            exact below_merge_one e b c f (seg a d) hebcf
        exact Relation.ReflTransGen.trans hstep1 hstep2
      · have haeqe : a = e := by omega
        subst haeqe
        by_cases hbf' : b = f
        · subst hbf'
          exact Relation.ReflTransGen.refl
        · have habcf : LinkedBefore a b c f := ⟨hac, hcb, by omega⟩
          have heq1 : merged a f c d + seg a b = seg a b + seg c f + seg a d := by
            unfold merged; abel
          have heq2 : merged a b c d + seg a f = merged a b c f + seg a d := by
            unfold merged; abel
          rw [heq1, heq2]
          exact below_merge_one a b c f (seg a d) habcf
    · have heq : seg a b + seg c d + seg e f = seg e f + seg c d + seg a b := by abel
      rw [heq]
      exact below_merge_one e f c d (seg a b) ⟨hec', hcf, hfd'⟩
