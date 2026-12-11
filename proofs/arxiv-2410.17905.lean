import OMAStatements.S_arxiv_2410_17905
import Mathlib

section OMA_Helpers

open OMA.S_arxiv_2410_17905

private lemma circOfLt_cyc {X : Type*} {lt : X → X → Prop} {a b c : X}
    (h : circOfLt lt a b c) : circOfLt lt b c a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

private lemma circOfLt_isCircularOrder {X : Type*} {lt : X → X → Prop}
    (hirr : ∀ a, ¬ lt a a)
    (htr : ∀ a b c, lt a b → lt b c → lt a c)
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a) :
    IsCircularOrder (circOfLt lt) := by
  have asym : ∀ {a b}, lt a b → lt b a → False :=
    fun h1 h2 => hirr _ (htr _ _ _ h1 h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h
    exact circOfLt_cyc h
  · intro a b c h1 h2
    rcases h1 with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩ <;>
      rcases h2 with ⟨hba, hac⟩ | ⟨hac, hcb⟩ | ⟨hcb, hba⟩
    · exact asym hab hba
    · exact asym hbc hcb
    · exact asym hbc hcb
    · exact asym hca hac
    · exact asym hca hac
    · exact asym hbc hcb
    · exact asym hab hba
    · exact asym hca hac
    · exact asym hab hba
  · intro a b c d h1 h2
    rcases h1 with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩ <;>
      rcases h2 with ⟨hac, hcd⟩ | ⟨hcd, hda⟩ | ⟨hda, hac⟩
    · exact Or.inl ⟨hab, htr b c d hbc hcd⟩
    · exact absurd (htr a b c hab hbc) (fun hac => asym hac (htr c d a hcd hda))
    · exact Or.inr (Or.inr ⟨hda, hab⟩)
    · exact absurd hca (fun h => asym h hac)
    · exact Or.inr (Or.inl ⟨htr b c d hbc hcd, hda⟩)
    · exact absurd hca (fun h => asym h hac)
    · exact absurd hca (fun h => asym h hac)
    · exact Or.inr (Or.inr ⟨hda, hab⟩)
    · exact absurd hca (fun h => asym h hac)
  · intro a b c hab hbc hac
    rcases htri a b with h1 | rfl | h1
    · rcases htri b c with h2 | rfl | h2
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact absurd rfl hbc
      · rcases htri a c with h3 | rfl | h3
        · exact Or.inr (Or.inl ⟨h3, h2⟩)
        · exact absurd rfl hac
        · exact Or.inl (Or.inr (Or.inr ⟨h3, h1⟩))
    · exact absurd rfl hab
    · rcases htri b c with h2 | rfl | h2
      · rcases htri a c with h3 | rfl | h3
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h3⟩))
        · exact absurd rfl hac
        · exact Or.inl (Or.inr (Or.inl ⟨h2, h3⟩))
      · exact absurd rfl hbc
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))

private lemma circ_cyc2 {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    {a b c : X} (h : R a b c) : R c a b :=
  hR.1 b c a (hR.1 a b c h)

private lemma circ_ne_of {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    {a b c : X} (h : R a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact hR.2.1 a a c h h
  · rintro rfl
    have h' := hR.1 a b b h
    exact hR.2.1 b b a h' h'
  · rintro rfl
    have h' := circ_cyc2 hR h
    exact hR.2.1 a a b h' h'

private lemma cutLt_irrefl {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    (z a : X) : ¬ cutLt R z a a := by
  rintro (⟨rfl, ha⟩ | ⟨_, _, h⟩)
  · exact ha rfl
  · exact (circ_ne_of hR h).2.1 rfl

private lemma cutLt_trans {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    (z a b c : X) (hab : cutLt R z a b) (hbc : cutLt R z b c) : cutLt R z a c := by
  rcases hab with ⟨rfl, hb⟩ | ⟨ha, hb, h1⟩
  · rcases hbc with ⟨hbz, _⟩ | ⟨_, hc, _⟩
    · exact absurd hbz hb
    · exact Or.inl ⟨rfl, hc⟩
  · rcases hbc with ⟨rfl, _⟩ | ⟨_, hc, h2⟩
    · exact absurd rfl hb
    · exact Or.inr ⟨ha, hc, hR.2.2.1 z a b c h1 h2⟩

private lemma cutLt_trich {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    (z a b : X) : cutLt R z a b ∨ a = b ∨ cutLt R z b a := by
  by_cases ha : a = z
  · by_cases hb : b = z
    · exact Or.inr (Or.inl (ha.trans hb.symm))
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
  · by_cases hb : b = z
    · exact Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))
    · by_cases hab : a = b
      · exact Or.inr (Or.inl hab)
      · rcases hR.2.2.2 z a b (Ne.symm ha) hab (Ne.symm hb) with h | h
        · exact Or.inl (Or.inr ⟨ha, hb, h⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, h⟩))

private lemma circOfLt_cutLt_to_R {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    (z x y w : X) (h : circOfLt (cutLt R z) x y w) : R x y w := by
  have step : ∀ a b c, cutLt R z a b → cutLt R z b c → R a b c := by
    intro a b c hab hbc
    rcases hab with ⟨rfl, hb⟩ | ⟨ha, hb, h1⟩
    · rcases hbc with ⟨hbz, _⟩ | ⟨_, _, h2⟩
      · exact absurd hbz hb
      · exact h2
    · rcases hbc with ⟨rfl, _⟩ | ⟨_, _, h2⟩
      · exact absurd rfl hb
      · exact circ_cyc2 hR (hR.2.2.1 b c z a (hR.1 z b c h2) (circ_cyc2 hR h1))
  rcases h with ⟨hxy, hyw⟩ | ⟨hyw, hwx⟩ | ⟨hwx, hxy⟩
  · exact step x y w hxy hyw
  · exact circ_cyc2 hR (step y w x hyw hwx)
  · exact hR.1 w x y (step w x y hwx hxy)

private lemma circOfLt_cutLt_iff {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    (z x y w : X) : circOfLt (cutLt R z) x y w ↔ R x y w := by
  constructor
  · exact circOfLt_cutLt_to_R hR z x y w
  · intro h
    have ⟨hxy, hyw, hxw⟩ := circ_ne_of hR h
    have hcirc := circOfLt_isCircularOrder (cutLt_irrefl hR z) (cutLt_trans hR z) (cutLt_trich hR z)
    rcases hcirc.2.2.2 x y w hxy hyw hxw with h1 | h2
    · exact h1
    · have hR' := circ_cyc2 hR (circOfLt_cutLt_to_R hR z x w y h2)
      exact absurd hR' (hR.2.1 x y w h)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  refine ⟨fun X _ => circOfLt_isCircularOrder lt_irrefl (fun _ _ _ => lt_trans) lt_trichotomy, ?_⟩
  intro X R hR z
  refine ⟨⟨cutLt_irrefl hR z, cutLt_trans hR z, cutLt_trich hR z⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact Or.inl ⟨rfl, hx⟩
  · exact circOfLt_cutLt_iff hR z
  · intro c d hd hczd x
    constructor
    · intro ⟨hcx, hxd⟩
      exact (circOfLt_cutLt_iff hR z c x d).1 (Or.inl ⟨hcx, hxd⟩)
    · intro hRcd
      rcases (circOfLt_cutLt_iff hR z c x d).2 hRcd with h1 | ⟨_, hdc⟩ | ⟨hdc, _⟩
      · exact h1
      · rcases hdc with ⟨rfl, _⟩ | ⟨_, _, hRdc⟩
        · exact absurd rfl hd
        · exact absurd (circ_cyc2 hR hRdc) hczd
      · rcases hdc with ⟨rfl, _⟩ | ⟨_, _, hRdc⟩
        · exact absurd rfl hd
        · exact absurd (circ_cyc2 hR hRdc) hczd
